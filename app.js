import { initializeApp } from "https://www.gstatic.com/firebasejs/11.6.0/firebase-app.js";
import {
  GoogleAuthProvider,
  onAuthStateChanged,
  signInWithPopup,
  signOut
} from "https://www.gstatic.com/firebasejs/11.6.0/firebase-auth.js";
import { getAuth } from "https://www.gstatic.com/firebasejs/11.6.0/firebase-auth.js";
import {
  collection,
  deleteDoc,
  doc,
  getDoc,
  initializeFirestore,
  onSnapshot,
  persistentLocalCache,
  persistentMultipleTabManager,
  query,
  serverTimestamp,
  updateDoc,
  where,
  writeBatch
} from "https://www.gstatic.com/firebasejs/11.6.0/firebase-firestore.js";
import {
  deleteObject,
  getDownloadURL,
  getStorage,
  ref,
  uploadBytes
} from "https://www.gstatic.com/firebasejs/11.6.0/firebase-storage.js";
import { getMessaging, getToken, isSupported, onMessage } from "https://www.gstatic.com/firebasejs/11.6.0/firebase-messaging.js";

// --- RUNTIME FIREBASE CONFIG (supports private localStorage or gitignored firebase-config.js) ---
const LS_DEVICE_ID = "relaylink_pc_device_id";
const LS_DEVICE_NAME = "relaylink_pc_device_name";
const LS_PAIR_CODE = "relaylink_saved_pair_code";
const LS_FIREBASE_CONFIG = "relaylink_firebase_config";

let activeFirebaseConfig = null;
let app = null;
let auth = null;
let db = null;
let storage = null;

function ensureDeviceId() {
  let id = localStorage.getItem(LS_DEVICE_ID);
  if (!id) {
    id = "pc_" + crypto.randomUUID().replace(/-/g, "").slice(0, 16);
    localStorage.setItem(LS_DEVICE_ID, id);
  }
  return id;
}

function getDeviceName() {
  return localStorage.getItem(LS_DEVICE_NAME) || "PC Host";
}

const myDeviceId = ensureDeviceId();

// --- STATE ---
let currentUser = null;
let activePair = null;
let unsubPairs = null;
let unsubMessages = null;
let heartbeatTimer = null;
let fcmToken = null;
let mediaRecorder = null;
let audioChunks = [];
let recordStartMs = 0;
let recordTimerHandle = null;
let isRecording = false;
let isHandsFreeRecording = false;
let maxDurationSec = 60;
let directInterruptEnabled = true;
let pendingInterruptSend = true;
let currentAudio = new Audio();
let playingMessageId = null;
let lastObservedPairId = null;
let initialVoiceSnapshotLoaded = false;
const seenVoiceIds = new Set();
const notifiedMessageIds = new Set();

// --- DOM REFS ---
const el = (id) => document.getElementById(id);
const viewConfig = el("view-config");
const viewAuth = el("view-auth");
const viewPairing = el("view-pairing");
const viewWorkspace = el("view-workspace");

function showToast(msg) {
  el("toast-text").textContent = msg;
  el("toast-banner").classList.remove("hidden");
}
el("toast-dismiss").addEventListener("click", () => el("toast-banner").classList.add("hidden"));

function switchView(name) {
  viewConfig.classList.toggle("hidden", name !== "config");
  viewAuth.classList.toggle("hidden", name !== "auth");
  viewPairing.classList.toggle("hidden", name !== "pairing");
  viewWorkspace.classList.toggle("hidden", name !== "workspace");
}

function isValidFirebaseConfig(cfg) {
  if (!cfg || typeof cfg !== "object") return false;
  const required = [cfg.apiKey, cfg.authDomain, cfg.projectId, cfg.databaseId];
  return required.every((v) => typeof v === "string" && v.trim().length > 0 && !v.includes("REPLACE_"));
}

function parseConfigText(raw) {
  const trimmed = String(raw || "").trim();
  if (!trimmed) return null;
  try {
    return JSON.parse(trimmed);
  } catch (_) {
    // Support pasting JS object literal from Firebase Console / firebase-config.js
    const out = {};
    const keys = ["apiKey", "authDomain", "projectId", "storageBucket", "messagingSenderId", "appId", "databaseId", "vapidKey"];
    keys.forEach((k) => {
      const m = trimmed.match(new RegExp(`${k}\\s*:\\s*["']([^"']*)["']`));
      if (m) out[k] = m[1].trim();
    });
    return Object.keys(out).length ? out : null;
  }
}

async function loadFirebaseConfig() {
  try {
    const saved = localStorage.getItem(LS_FIREBASE_CONFIG);
    if (saved) {
      const parsed = JSON.parse(saved);
      if (isValidFirebaseConfig(parsed)) return parsed;
    }
  } catch (_) {}

  try {
    const mod = await import("./firebase-config.js");
    if (isValidFirebaseConfig(mod?.firebaseConfig)) {
      return mod.firebaseConfig;
    }
  } catch (_) {
    // firebase-config.js intentionally omitted from public GitHub repo
  }
  return null;
}

// --- SOUND CHIRP (WEB AUDIO API) ---
function playChirp(freq = 880, duration = 0.08) {
  try {
    const ctx = new (window.AudioContext || window.webkitAudioContext)();
    const osc = ctx.createOscillator();
    const gain = ctx.createGain();
    osc.type = "sine";
    osc.frequency.value = freq;
    gain.gain.setValueAtTime(0.08, ctx.currentTime);
    gain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + duration);
    osc.connect(gain);
    gain.connect(ctx.destination);
    osc.start();
    osc.stop(ctx.currentTime + duration);
  } catch (_) {}
}

// --- WEB NOTIFICATIONS + OPTIONAL FCM ---
async function setupWebNotifications() {
  if (!("Notification" in window)) {
    showToast("Desktop notifications are not supported in this browser.");
    return;
  }
  const perm = await Notification.requestPermission();
  if (perm === "granted") {
    showToast("Desktop notifications enabled.");
    el("btn-enable-notifications").textContent = "Alerts On";
    await initWebFcm();
  } else {
    showToast("Notification permission denied.");
  }
}

async function initWebFcm() {
  try {
    if (!activeFirebaseConfig?.appId || !activeFirebaseConfig?.vapidKey || !(await isSupported())) return;
    const messaging = getMessaging(app);
    const reg = await navigator.serviceWorker.register("./firebase-messaging-sw.js");
    fcmToken = await getToken(messaging, {
      vapidKey: activeFirebaseConfig.vapidKey,
      serviceWorkerRegistration: reg
    });
    if (fcmToken && activePair) {
      await updatePresence(true);
    }
    onMessage(messaging, (payload) => {
      const title = payload.notification?.title || "RelayLink";
      const body = payload.notification?.body || "New incoming transmission";
      fireDesktopNotification(title, body);
    });
  } catch (err) {
    console.warn("Optional Web FCM setup skipped:", err.message);
  }
}

function fireDesktopNotification(title, body) {
  playChirp(1040, 0.11);
  if ("Notification" in window && Notification.permission === "granted" && document.hidden) {
    new Notification(title, { body });
  }
}

el("btn-enable-notifications").addEventListener("click", setupWebNotifications);
if ("Notification" in window && Notification.permission === "granted") {
  el("btn-enable-notifications").textContent = "Alerts On";
}

// --- AUTH & FIREBASE BOOT ---
el("btn-google-signin").addEventListener("click", async () => {
  if (!auth) return;
  try {
    const provider = new GoogleAuthProvider();
    await signInWithPopup(auth, provider);
  } catch (err) {
    if (err.code === "auth/unauthorized-domain") {
      showToast(`Add "${location.hostname}" in Firebase Console -> Authentication -> Settings -> Authorized domains.`);
    } else {
      showToast("Google Sign-In failed: " + err.message);
    }
  }
});

async function handleSignOut() {
  await updatePresence(false);
  teardownListeners();
  if (auth) await signOut(auth);
}
el("btn-pairing-signout").addEventListener("click", handleSignOut);
el("btn-settings-signout").addEventListener("click", () => {
  el("settings-modal").classList.add("hidden");
  handleSignOut();
});

function initFirebase(config) {
  activeFirebaseConfig = config;
  const cleanConfig = { ...config };
  if (!cleanConfig.appId) delete cleanConfig.appId;
  if (!cleanConfig.vapidKey) delete cleanConfig.vapidKey;

  app = initializeApp(cleanConfig);
  auth = getAuth(app);
  db = initializeFirestore(
    app,
    { localCache: persistentLocalCache({ tabManager: persistentMultipleTabManager() }) },
    config.databaseId
  );
  storage = getStorage(app);

  onAuthStateChanged(auth, (user) => {
    currentUser = user;
    teardownListeners();
    if (!user) {
      activePair = null;
      switchView("auth");
      return;
    }
    el("pairing-device-label").textContent = `ID: ${getDeviceName()} (${myDeviceId})`;
    const savedCode = localStorage.getItem(LS_PAIR_CODE);
    if (savedCode) el("input-join-code").value = savedCode;
    observeUserPairs(user.uid);
  });
}

el("cfg-json").addEventListener("input", () => {
  const parsed = parseConfigText(el("cfg-json").value);
  if (!parsed) return;
  if (parsed.apiKey) el("cfg-api-key").value = parsed.apiKey;
  if (parsed.authDomain) el("cfg-auth-domain").value = parsed.authDomain;
  if (parsed.projectId) el("cfg-project-id").value = parsed.projectId;
  if (parsed.databaseId) el("cfg-database-id").value = parsed.databaseId;
});

el("config-form").addEventListener("submit", (e) => {
  e.preventDefault();
  const fromJson = parseConfigText(el("cfg-json").value) || {};
  const projectId = el("cfg-project-id").value.trim() || fromJson.projectId || "";
  const cfg = {
    ...fromJson,
    apiKey: el("cfg-api-key").value.trim(),
    authDomain: el("cfg-auth-domain").value.trim(),
    projectId,
    storageBucket: fromJson.storageBucket || (projectId ? `${projectId}.firebasestorage.app` : ""),
    databaseId: el("cfg-database-id").value.trim() || "(default)"
  };
  if (!isValidFirebaseConfig(cfg)) {
    showToast("Please enter a valid API Key, Auth Domain, Project ID, and Database ID.");
    return;
  }
  localStorage.setItem(LS_FIREBASE_CONFIG, JSON.stringify(cfg));
  showToast("Config saved privately in this browser.");
  initFirebase(cfg);
});

el("btn-reset-browser-config").addEventListener("click", () => {
  localStorage.removeItem(LS_FIREBASE_CONFIG);
  location.reload();
});

function teardownListeners() {
  if (unsubPairs) { unsubPairs(); unsubPairs = null; }
  if (unsubMessages) { unsubMessages(); unsubMessages = null; }
  if (heartbeatTimer) { clearInterval(heartbeatTimer); heartbeatTimer = null; }
  lastObservedPairId = null;
  initialVoiceSnapshotLoaded = false;
  seenVoiceIds.clear();
}

(async function bootApp() {
  const cfg = await loadFirebaseConfig();
  if (cfg) {
    initFirebase(cfg);
  } else {
    switchView("config");
  }
})();

// --- PAIRING OBSERVATION & ACTIONS ---
function observeUserPairs(uid) {
  const q = query(collection(db, "pairs"), where("memberUids", "array-contains", uid));
  unsubPairs = onSnapshot(
    q,
    (snap) => {
      const candidates = snap.docs
        .map((d) => ({ id: d.id, ...d.data() }))
        .filter((p) => p.status !== "unpaired")
        .sort((a, b) => (b.updatedAt?.seconds || 0) - (a.updatedAt?.seconds || 0));

      const latest = candidates[0] || null;
      const prevId = activePair?.id;
      const prevStatus = activePair?.status;
      activePair = latest;

      if (!latest || latest.status === "waiting") {
        if (unsubMessages) { unsubMessages(); unsubMessages = null; }
        switchView("pairing");
        renderWaitingBox(latest);
      } else {
        localStorage.setItem(LS_PAIR_CODE, latest.pairCode);
        switchView("workspace");
        renderHeader(latest);
        if (prevId !== latest.id || prevStatus !== "paired") {
          observePairMessages(latest.id, uid);
          startPresenceLoop();
        }
      }
    },
    (err) => {
      console.error("Pairs snapshot error:", err);
      showToast("Sync error: " + err.message);
    }
  );
}

function renderWaitingBox(waitingPair) {
  const box = el("waiting-code-box");
  const createBtn = el("btn-create-code");
  if (waitingPair && waitingPair.status === "waiting") {
    box.classList.remove("hidden");
    createBtn.classList.add("hidden");
    el("generated-code").textContent = waitingPair.pairCode;
  } else {
    box.classList.add("hidden");
    createBtn.classList.remove("hidden");
  }
}

function generateCode() {
  const chars = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
  let out = "";
  const arr = new Uint8Array(6);
  crypto.getRandomValues(arr);
  for (let i = 0; i < 6; i++) out += chars[arr[i] % chars.length];
  return out;
}

el("btn-create-code").addEventListener("click", async () => {
  if (!currentUser) return;
  try {
    const code = generateCode();
    const pairId = "pair_" + crypto.randomUUID().replace(/-/g, "").slice(0, 16);
    const batch = writeBatch(db);
    const pairPayload = {
      pairCode: code,
      deviceA_id: currentUser.uid,
      deviceA_deviceId: myDeviceId,
      deviceA_name: getDeviceName(),
      deviceA_online: true,
      deviceA_lastSeen: serverTimestamp(),
      memberUids: [currentUser.uid],
      status: "waiting",
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    if (fcmToken) pairPayload.deviceA_fcmToken = fcmToken;

    batch.set(doc(db, "pairs", pairId), pairPayload);
    batch.set(doc(db, "pairing_codes", code), {
      pairId,
      creatorUid: currentUser.uid,
      status: "waiting",
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    });
    await batch.commit();
    showToast(`Channel ${code} created. Enter this code on your Android companion.`);
  } catch (err) {
    showToast("Failed to create code: " + err.message);
  }
});

el("btn-copy-code").addEventListener("click", async () => {
  const code = el("generated-code").textContent;
  await navigator.clipboard.writeText(code);
  el("btn-copy-code").textContent = "Copied!";
  setTimeout(() => (el("btn-copy-code").textContent = "Copy Code"), 1500);
});

el("btn-reset-code").addEventListener("click", async () => {
  if (!activePair) return;
  await updateDoc(doc(db, "pairs", activePair.id), {
    status: "unpaired",
    deviceA_online: false,
    deviceB_online: false,
    updatedAt: serverTimestamp()
  });
});

el("btn-join-code").addEventListener("click", async () => {
  if (!currentUser) return;
  const code = el("input-join-code").value.trim().toUpperCase().replace(/[^A-Z0-9]/g, "");
  if (code.length < 6) {
    showToast("Enter a valid 6-character pairing code.");
    return;
  }
  try {
    const codeSnap = await getDoc(doc(db, "pairing_codes", code));
    if (!codeSnap.exists()) {
      showToast(`Code ${code} not found.`);
      return;
    }
    const { pairId, status: codeStatus } = codeSnap.data();
    const pairRef = doc(db, "pairs", pairId);
    const pairSnap = await getDoc(pairRef);
    if (!pairSnap.exists()) {
      showToast("Target pair record missing.");
      return;
    }
    const pair = pairSnap.data();
    if (pair.status === "unpaired") {
      showToast("This channel was previously unpaired. Create a new code.");
      return;
    }

    // Reinstall / Restore path
    if (pair.status === "paired" && pair.memberUids.includes(currentUser.uid)) {
      const isA = pair.deviceA_deviceId === myDeviceId || (pair.deviceA_id === currentUser.uid && pair.deviceB_id !== currentUser.uid);
      const restore = { updatedAt: serverTimestamp() };
      if (isA) {
        restore.deviceA_deviceId = myDeviceId;
        restore.deviceA_name = getDeviceName();
        restore.deviceA_online = true;
        restore.deviceA_lastSeen = serverTimestamp();
      } else {
        restore.deviceB_deviceId = myDeviceId;
        restore.deviceB_name = getDeviceName();
        restore.deviceB_online = true;
        restore.deviceB_lastSeen = serverTimestamp();
      }
      await updateDoc(pairRef, restore);
      showToast(`Restored permanent link ${code}.`);
      return;
    }

    if (codeStatus !== "waiting" || pair.status !== "waiting") {
      showToast("This pairing code is already claimed.");
      return;
    }

    const updatedMembers = pair.memberUids.includes(currentUser.uid)
      ? pair.memberUids
      : [...pair.memberUids, currentUser.uid];

    const joinUpdates = {
      deviceB_id: currentUser.uid,
      deviceB_deviceId: myDeviceId,
      deviceB_name: getDeviceName(),
      deviceB_online: true,
      deviceB_lastSeen: serverTimestamp(),
      memberUids: updatedMembers,
      status: "paired",
      updatedAt: serverTimestamp()
    };
    if (fcmToken) joinUpdates.deviceB_fcmToken = fcmToken;

    const batch = writeBatch(db);
    batch.update(pairRef, joinUpdates);
    batch.update(doc(db, "pairing_codes", code), {
      status: "claimed",
      claimedBy: currentUser.uid,
      updatedAt: serverTimestamp()
    });
    await batch.commit();
    showToast(`Paired permanently on channel ${code}!`);
  } catch (err) {
    showToast("Join failed: " + err.message);
  }
});

// --- PRESENCE ---
function isDeviceA(pair) {
  return pair.deviceA_deviceId === myDeviceId;
}

function renderHeader(pair) {
  const amA = isDeviceA(pair);
  const partnerName = amA ? (pair.deviceB_name || "Android Companion") : (pair.deviceA_name || "Host");
  const partnerOnline = amA ? !!pair.deviceB_online : !!pair.deviceA_online;
  const lastSeen = amA ? pair.deviceB_lastSeen : pair.deviceA_lastSeen;

  el("partner-name").textContent = partnerName;
  el("channel-chip").textContent = `CH ${pair.pairCode}`;
  el("partner-dot").className = "dot " + (partnerOnline ? "dot-emerald" : "dot-muted");
  el("partner-status-text").textContent = partnerOnline
    ? "ONLINE"
    : lastSeen
      ? `LAST SEEN ${formatTs(lastSeen)}`
      : "OFFLINE";
}

async function updatePresence(online) {
  if (!currentUser || !activePair || activePair.status === "unpaired") return;
  try {
    const amA = isDeviceA(activePair);
    const updates = { updatedAt: serverTimestamp() };
    if (amA) {
      updates.deviceA_name = getDeviceName();
      updates.deviceA_online = online;
      updates.deviceA_lastSeen = serverTimestamp();
      if (fcmToken) updates.deviceA_fcmToken = fcmToken;
    } else {
      updates.deviceB_name = getDeviceName();
      updates.deviceB_online = online;
      updates.deviceB_lastSeen = serverTimestamp();
      if (fcmToken) updates.deviceB_fcmToken = fcmToken;
    }
    await updateDoc(doc(db, "pairs", activePair.id), updates);
  } catch (_) {}
}

function startPresenceLoop() {
  if (heartbeatTimer) clearInterval(heartbeatTimer);
  updatePresence(!document.hidden);
  heartbeatTimer = setInterval(() => updatePresence(!document.hidden), 25000);
}

document.addEventListener("visibilitychange", () => updatePresence(!document.hidden));
window.addEventListener("beforeunload", () => updatePresence(false));

// --- MESSAGES & OFFLINE SYNC ---
function observePairMessages(pairId, uid) {
  if (unsubMessages) unsubMessages();
  if (lastObservedPairId !== pairId) {
    lastObservedPairId = pairId;
    initialVoiceSnapshotLoaded = false;
    seenVoiceIds.clear();
  }
  const q = query(
    collection(db, "pairs", pairId, "messages"),
    where("memberUids", "array-contains", uid)
  );
  unsubMessages = onSnapshot(
    q,
    async (snap) => {
      const items = snap.docs
        .map((d) => ({ id: d.id, ...d.data() }))
        .sort((a, b) => (a.timestamp?.seconds || 0) - (b.timestamp?.seconds || 0));

      // Offline sync: mark incoming delivered: false items in chronological order
      const undelivered = items.filter((m) => !m.delivered && m.senderDeviceId !== myDeviceId);
      if (undelivered.length > 0) {
        const batch = writeBatch(db);
        undelivered.forEach((m) => {
          batch.update(doc(db, "pairs", pairId, "messages", m.id), {
            delivered: true,
            updatedAt: serverTimestamp()
          });
          if (!notifiedMessageIds.has(m.id)) {
            notifiedMessageIds.add(m.id);
            const title = m.type === "voice" ? `New voice note from ${m.senderName}` : `New message from ${m.senderName}`;
            const body = m.type === "voice" ? `Voice memo (${formatDuration(m.durationMs)})` : m.text;
            fireDesktopNotification(title, body);
          }
        });
        batch.commit().catch(() => {});
      }

      // Direct Interrupt: auto-play newly arrived incoming voice notes immediately
      const voices = items.filter((m) => m.type === "voice");
      if (!initialVoiceSnapshotLoaded) {
        voices.forEach((v) => seenVoiceIds.add(v.id));
        initialVoiceSnapshotLoaded = true;
      } else {
        const freshIncoming = [];
        voices.forEach((v) => {
          if (!seenVoiceIds.has(v.id)) {
            seenVoiceIds.add(v.id);
            if (v.senderDeviceId !== myDeviceId && !v.read && (v.audioData || v.audioUrl)) {
              freshIncoming.push(v);
            }
          }
        });
        const latest = freshIncoming[freshIncoming.length - 1];
        if (latest && (directInterruptEnabled || latest.interrupt)) {
          playDirectInterrupt(latest);
        }
      }

      // Mark visible incoming texts as read when tab is visible
      if (!document.hidden) {
        items
          .filter((m) => m.type === "text" && !m.read && m.senderDeviceId !== myDeviceId)
          .forEach((m) => {
            updateDoc(doc(db, "pairs", pairId, "messages", m.id), {
              read: true,
              delivered: true,
              updatedAt: serverTimestamp()
            }).catch(() => {});
          });
      }

      renderTextChat(items.filter((m) => m.type === "text"));
      renderVoicemailInbox(items.filter((m) => m.type === "voice").reverse());
    },
    (err) => {
      console.error("Messages snapshot error:", err);
      showToast("Message sync error: " + err.message);
    }
  );
}

function renderTextChat(texts) {
  const container = el("chat-list");
  container.innerHTML = "";
  if (texts.length === 0) {
    container.innerHTML = `<p class="muted small" style="text-align:center;margin:auto;">No text messages yet. Send a message or hold the amber PTT deck below.</p>`;
    return;
  }
  texts.forEach((msg) => {
    const isMine = msg.senderDeviceId === myDeviceId;
    const row = document.createElement("div");
    row.className = "bubble-row" + (isMine ? " mine" : "");

    const bubble = document.createElement("div");
    bubble.className = "bubble";
    if (!isMine) {
      const sender = document.createElement("span");
      sender.className = "mono small amber";
      sender.textContent = msg.senderName;
      bubble.appendChild(sender);
    }
    const body = document.createElement("div");
    body.textContent = msg.text || "";
    bubble.appendChild(body);

    const meta = document.createElement("div");
    meta.className = "bubble-meta";
    const status = isMine ? (msg.read ? " · READ" : msg.delivered ? " · DELIVERED" : " · QUEUED") : "";
    meta.textContent = (msg.timestamp ? formatTs(msg.timestamp) : "Sending...") + status;
    bubble.appendChild(meta);

    row.appendChild(bubble);
    container.appendChild(row);
  });
  container.scrollTop = container.scrollHeight;
}

function renderVoicemailInbox(voicemails) {
  const container = el("voicemail-list");
  const badge = el("unread-voicemail-badge");
  const unreadCount = voicemails.filter((m) => !m.read && m.senderDeviceId !== myDeviceId).length;
  badge.textContent = unreadCount;
  badge.classList.toggle("hidden", unreadCount === 0);

  container.innerHTML = "";
  if (voicemails.length === 0) {
    container.innerHTML = `<p class="muted small" style="text-align:center;margin:auto;">Voicemail inbox is empty. Voice memos sent from either device appear here.</p>`;
    return;
  }

  voicemails.forEach((msg) => {
    const isMine = msg.senderDeviceId === myDeviceId;
    const isUnread = !msg.read && !isMine;
    const isPlayingThis = playingMessageId === msg.id && !currentAudio.paused;

    const card = document.createElement("div");
    card.className = "vm-card" + (isUnread ? " unread" : "");

    // Header row
    const top = document.createElement("div");
    top.className = "row space-between align-center";
    const left = document.createElement("div");
    left.className = "row gap-sm align-center";
    if (isUnread) {
      const dot = document.createElement("span");
      dot.className = "dot dot-amber";
      left.appendChild(dot);
    }
    const title = document.createElement("strong");
    title.textContent = isMine ? `You (${msg.senderName})` : msg.senderName;
    left.appendChild(title);
    if (msg.saved) {
      const savedTag = document.createElement("span");
      savedTag.className = "saved-tag";
      savedTag.textContent = "SAVED";
      left.appendChild(savedTag);
    }
    if (msg.interrupt) {
      const directTag = document.createElement("span");
      directTag.className = "direct-tag";
      directTag.textContent = "DIRECT";
      left.appendChild(directTag);
    }
    const ts = document.createElement("span");
    ts.className = "mono small muted";
    ts.textContent = msg.timestamp ? formatTs(msg.timestamp) : "Syncing...";
    top.appendChild(left);
    top.appendChild(ts);
    card.appendChild(top);

    // Player row
    const playerRow = document.createElement("div");
    playerRow.className = "vm-player-row";
    const playBtn = document.createElement("button");
    playBtn.className = "vm-play-btn";
    playBtn.type = "button";
    playBtn.dataset.msgId = msg.id;
    playBtn.textContent = isPlayingThis ? "❚❚" : "▶";
    playBtn.addEventListener("click", () => togglePlayVoicemail(msg));

    const scrubber = document.createElement("input");
    scrubber.type = "range";
    scrubber.className = "vm-scrubber";
    scrubber.min = "0";
    scrubber.max = String(Math.max(1000, msg.durationMs || 1000));
    scrubber.value = playingMessageId === msg.id ? String(Math.floor(currentAudio.currentTime * 1000)) : "0";
    scrubber.dataset.msgId = msg.id;
    scrubber.addEventListener("input", () => {
      if (playingMessageId === msg.id && currentAudio.duration) {
        currentAudio.currentTime = Number(scrubber.value) / 1000;
      }
    });

    const durLabel = document.createElement("span");
    durLabel.className = "mono small muted";
    durLabel.textContent = formatDuration(msg.durationMs || 0);

    playerRow.appendChild(playBtn);
    playerRow.appendChild(scrubber);
    playerRow.appendChild(durLabel);
    card.appendChild(playerRow);

    // Action row
    const actions = document.createElement("div");
    actions.className = "row space-between align-center";
    const stateLabel = document.createElement("span");
    stateLabel.className = "mono small " + (isUnread ? "amber" : "muted");
    stateLabel.textContent = isUnread ? "UNREAD" : msg.delivered ? "DELIVERED" : "QUEUED";

    const btns = document.createElement("div");
    btns.className = "row gap-sm";

    const saveBtn = document.createElement("button");
    saveBtn.className = "btn-outline btn-sm";
    saveBtn.type = "button";
    saveBtn.textContent = msg.saved ? "Saved ✓" : "Save";
    saveBtn.addEventListener("click", async () => {
      await updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
        saved: !msg.saved,
        updatedAt: serverTimestamp()
      });
    });

    const delBtn = document.createElement("button");
    delBtn.className = "btn-danger btn-sm";
    delBtn.type = "button";
    delBtn.textContent = "Delete";
    delBtn.addEventListener("click", async () => {
      if (!confirm("Delete this voice note permanently from both devices?")) return;
      if (playingMessageId === msg.id) {
        currentAudio.pause();
        playingMessageId = null;
      }
      if (msg.storagePath) {
        await deleteObject(ref(storage, msg.storagePath)).catch(() => {});
      }
      await deleteDoc(doc(db, "pairs", activePair.id, "messages", msg.id));
      showToast("Voice note deleted.");
    });

    btns.appendChild(saveBtn);
    btns.appendChild(delBtn);
    actions.appendChild(stateLabel);
    actions.appendChild(btns);
    card.appendChild(actions);

    container.appendChild(card);
  });
}

function resolveAudioSrc(msg) {
  if (msg.audioData) {
    const mime = msg.mimeType || "audio/mp4";
    return `data:${mime};base64,${msg.audioData}`;
  }
  return msg.audioUrl || null;
}

function updatePlayButtonsUi() {
  document.querySelectorAll(".vm-play-btn").forEach((btn) => {
    const isActive = btn.dataset.msgId === playingMessageId && !currentAudio.paused;
    btn.textContent = isActive ? "❚❚" : "▶";
  });
}

function stopCurrentPlayback() {
  currentAudio.pause();
  playingMessageId = null;
  updatePlayButtonsUi();
}

function playDirectInterrupt(msg) {
  const src = resolveAudioSrc(msg);
  if (!src) return;
  stopCurrentPlayback();
  startFreshAudioPlayback(msg, src);
}

function togglePlayVoicemail(msg) {
  const src = resolveAudioSrc(msg);
  if (!src) return;
  if (playingMessageId === msg.id) {
    if (currentAudio.paused) {
      currentAudio.play().then(updatePlayButtonsUi).catch(() => {});
    } else {
      currentAudio.pause();
      updatePlayButtonsUi();
    }
    return;
  }
  stopCurrentPlayback();
  startFreshAudioPlayback(msg, src);
}

function startFreshAudioPlayback(msg, src) {
  playingMessageId = msg.id;
  currentAudio = new Audio(src);
  currentAudio.addEventListener("timeupdate", () => {
    const slider = document.querySelector(`.vm-scrubber[data-msg-id="${msg.id}"]`);
    if (slider) {
      if (currentAudio.duration && isFinite(currentAudio.duration)) {
        slider.max = String(Math.floor(currentAudio.duration * 1000));
      }
      slider.value = String(Math.floor(currentAudio.currentTime * 1000));
    }
  });
  currentAudio.addEventListener("ended", () => {
    playingMessageId = null;
    updatePlayButtonsUi();
  });
  updatePlayButtonsUi();
  currentAudio.play()
    .then(updatePlayButtonsUi)
    .catch((err) => {
      updatePlayButtonsUi();
      showToast("Tap anywhere to allow speaker playback (" + err.message + ")");
    });

  if (!msg.read && msg.senderDeviceId !== myDeviceId) {
    updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
      read: true,
      delivered: true,
      updatedAt: serverTimestamp()
    }).catch(() => {});
  }
}

// --- SEND TEXT ---
el("chat-form").addEventListener("submit", async (e) => {
  e.preventDefault();
  if (!currentUser || !activePair) return;
  const text = el("chat-input").value.trim();
  if (!text) return;
  el("chat-input").value = "";
  try {
    const msgRef = doc(collection(db, "pairs", activePair.id, "messages"));
    const batch = writeBatch(db);
    batch.set(msgRef, {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: activePair.memberUids,
      type: "text",
      text,
      delivered: false,
      read: false,
      saved: false,
      timestamp: serverTimestamp(),
      updatedAt: serverTimestamp()
    });
    await batch.commit();
  } catch (err) {
    showToast("Send failed: " + err.message);
  }
});

// --- WALKIE-TALKIE PTT RECORDING & REVERSE COUNTDOWN ---
el("btn-dur-30").addEventListener("click", () => {
  if (isRecording) return;
  maxDurationSec = 30;
  el("btn-dur-30").classList.add("active");
  el("btn-dur-60").classList.remove("active");
  updatePttUi(false);
});

el("btn-dur-60").addEventListener("click", () => {
  if (isRecording) return;
  maxDurationSec = 60;
  el("btn-dur-60").classList.add("active");
  el("btn-dur-30").classList.remove("active");
  updatePttUi(false);
});

el("btn-direct-toggle").addEventListener("click", () => {
  directInterruptEnabled = !directInterruptEnabled;
  const toggleBtn = el("btn-direct-toggle");
  toggleBtn.classList.toggle("active", directInterruptEnabled);
  toggleBtn.textContent = directInterruptEnabled ? "DIRECT INTERRUPT: ON" : "INBOX ONLY";
});

function blobToBase64(blob) {
  return new Promise((resolve, reject) => {
    const reader = new FileReader();
    reader.onloadend = () => {
      const result = String(reader.result || "");
      const idx = result.indexOf(",");
      resolve(idx >= 0 ? result.slice(idx + 1) : result);
    };
    reader.onerror = () => reject(new Error("Failed to encode audio."));
    reader.readAsDataURL(blob);
  });
}

async function startPtt(handsFree = false) {
  if (isRecording || !currentUser || !activePair) return;
  stopCurrentPlayback();
  try {
    const stream = await navigator.mediaDevices.getUserMedia({ audio: true });
    const preferredMimeTypes = [
      "audio/webm;codecs=opus",
      "audio/mp4;codecs=mp4a.40.2",
      "audio/ogg;codecs=opus",
      "audio/webm",
      "audio/mp4"
    ];
    const mimeType = preferredMimeTypes.find((t) => MediaRecorder.isTypeSupported(t)) || "";
    try {
      mediaRecorder = mimeType
        ? new MediaRecorder(stream, { mimeType, audioBitsPerSecond: 24000 })
        : new MediaRecorder(stream, { audioBitsPerSecond: 24000 });
    } catch (_) {
      mediaRecorder = mimeType ? new MediaRecorder(stream, { mimeType }) : new MediaRecorder(stream);
    }
    const actualMimeType = mimeType || mediaRecorder.mimeType || "audio/webm";
    audioChunks = [];
    pendingInterruptSend = directInterruptEnabled;
    mediaRecorder.ondataavailable = (ev) => {
      if (ev.data.size > 0) audioChunks.push(ev.data);
    };
    mediaRecorder.onstop = async () => {
      stream.getTracks().forEach((t) => t.stop());
      const durationMs = Date.now() - recordStartMs;
      if (durationMs < 350 || audioChunks.length === 0) return;
      const blob = new Blob(audioChunks, { type: actualMimeType });
      await uploadVoiceNote(blob, actualMimeType, durationMs, pendingInterruptSend);
    };
    mediaRecorder.start();
    isRecording = true;
    isHandsFreeRecording = handsFree;
    recordStartMs = Date.now();
    playChirp(740, 0.06);
    updatePttUi(true);
    const maxMs = maxDurationSec * 1000;
    recordTimerHandle = setInterval(() => {
      const elapsed = Date.now() - recordStartMs;
      const remaining = Math.max(0, maxMs - elapsed);
      el("ptt-timer").textContent = formatCountdown(remaining);
      el("ptt-countdown-fill").style.width = `${Math.max(0, (remaining / maxMs) * 100)}%`;
      if (elapsed >= maxMs) {
        stopPtt(directInterruptEnabled);
      }
    }, 80);
  } catch (err) {
    showToast("Microphone error: " + err.message);
  }
}

function stopPtt(interruptOverride = directInterruptEnabled) {
  if (!isRecording) return;
  pendingInterruptSend = interruptOverride;
  isRecording = false;
  isHandsFreeRecording = false;
  clearInterval(recordTimerHandle);
  updatePttUi(false);
  playChirp(980, 0.06);
  if (mediaRecorder && mediaRecorder.state !== "inactive") {
    mediaRecorder.stop();
  }
}

function updatePttUi(recording) {
  const btn = el("btn-ptt");
  const tapBtn = el("btn-ptt-tap");
  btn.classList.toggle("recording", recording);
  tapBtn.classList.toggle("recording", recording);
  tapBtn.textContent = recording ? "SEND NOW" : "TAP REC";
  el("ptt-indicator").classList.toggle("hidden", !recording);
  el("ptt-timer").classList.toggle("hidden", !recording);
  el("ptt-countdown-track").classList.toggle("hidden", !recording);
  if (recording) {
    el("ptt-label").textContent = "TRANSMITTING...";
    el("ptt-timer").textContent = formatCountdown(maxDurationSec * 1000);
    el("ptt-countdown-fill").style.width = "100%";
  } else {
    el("ptt-label").textContent = `HOLD TO TALK (OR SPACEBAR) · ${maxDurationSec}s`;
  }
}

async function uploadVoiceNote(blob, mimeType, durationMs, interrupt = true) {
  if (!currentUser || !activePair) return;
  try {
    const msgRef = doc(collection(db, "pairs", activePair.id, "messages"));
    const base64Audio = await blobToBase64(blob);
    const payload = {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: activePair.memberUids,
      type: "voice",
      durationMs: Math.min(600000, Math.max(0, Math.round(durationMs))),
      mimeType,
      interrupt: !!interrupt,
      delivered: false,
      read: false,
      saved: false,
      timestamp: serverTimestamp(),
      updatedAt: serverTimestamp()
    };

    if (base64Audio.length <= 900000) {
      payload.audioData = base64Audio;
    } else {
      const ext = mimeType.includes("mp4") ? "m4a" : "webm";
      const storagePath = `pairs/${activePair.id}/voice/${msgRef.id}.${ext}`;
      const storageRef = ref(storage, storagePath);
      await uploadBytes(storageRef, blob, { contentType: mimeType });
      payload.audioUrl = await getDownloadURL(storageRef);
      payload.storagePath = storagePath;
    }

    const batch = writeBatch(db);
    batch.set(msgRef, payload);
    await batch.commit();
    showToast(interrupt ? "Direct interrupt voice note transmitted." : "Voice note transmitted.");
  } catch (err) {
    showToast("Voice upload failed: " + err.message);
  }
}

const pttBtn = el("btn-ptt");
pttBtn.addEventListener("pointerdown", (e) => {
  e.preventDefault();
  if (isHandsFreeRecording && isRecording) {
    stopPtt(true);
    return;
  }
  startPtt(false);
});
window.addEventListener("pointerup", () => {
  if (isRecording && !isHandsFreeRecording) stopPtt(directInterruptEnabled);
});
window.addEventListener("pointercancel", () => {
  if (isRecording && !isHandsFreeRecording) stopPtt(directInterruptEnabled);
});

el("btn-ptt-tap").addEventListener("click", () => {
  if (isRecording) {
    stopPtt(true);
  } else {
    startPtt(true);
  }
});

window.addEventListener("keydown", (e) => {
  const tag = document.activeElement?.tagName;
  if (e.code === "Space" && !e.repeat && tag !== "INPUT" && tag !== "TEXTAREA" && !viewWorkspace.classList.contains("hidden")) {
    e.preventDefault();
    startPtt(false);
  }
});
window.addEventListener("keyup", (e) => {
  if (e.code === "Space" && isRecording && !isHandsFreeRecording) {
    e.preventDefault();
    stopPtt(directInterruptEnabled);
  }
});

// --- SETTINGS MODAL ---
el("btn-open-settings").addEventListener("click", () => {
  if (!activePair) return;
  el("settings-pair-code").textContent = activePair.pairCode;
  el("settings-device-id").textContent = `Device ID: ${myDeviceId}`;
  el("input-device-name").value = getDeviceName();
  el("settings-modal").classList.remove("hidden");
});

el("btn-close-settings").addEventListener("click", () => {
  el("settings-modal").classList.add("hidden");
});

el("btn-settings-copy").addEventListener("click", async () => {
  if (!activePair) return;
  await navigator.clipboard.writeText(activePair.pairCode);
  el("btn-settings-copy").textContent = "Copied!";
  setTimeout(() => (el("btn-settings-copy").textContent = "Copy"), 1500);
});

el("btn-save-device-name").addEventListener("click", async () => {
  const clean = el("input-device-name").value.trim().slice(0, 60);
  if (!clean) return;
  localStorage.setItem(LS_DEVICE_NAME, clean);
  await updatePresence(true);
  showToast("Host label saved.");
});

el("btn-unpair").addEventListener("click", async () => {
  if (!activePair) return;
  if (!confirm(`Unpair permanent channel ${activePair.pairCode}?`)) return;
  await updateDoc(doc(db, "pairs", activePair.id), {
    status: "unpaired",
    deviceA_online: false,
    deviceB_online: false,
    updatedAt: serverTimestamp()
  });
  localStorage.removeItem(LS_PAIR_CODE);
  el("settings-modal").classList.add("hidden");
  showToast("Device unpaired.");
});

// --- FORMATTERS ---
function formatDuration(ms) {
  const totalSec = Math.max(0, Math.floor(ms / 1000));
  const m = String(Math.floor(totalSec / 60)).padStart(2, "0");
  const s = String(totalSec % 60).padStart(2, "0");
  return `${m}:${s}`;
}

function formatCountdown(ms) {
  const totalSec = Math.max(0, Math.ceil(ms / 1000));
  const m = String(Math.floor(totalSec / 60)).padStart(2, "0");
  const s = String(totalSec % 60).padStart(2, "0");
  return `${m}:${s}`;
}

function formatTs(ts) {
  if (!ts || !ts.seconds) return "";
  return new Date(ts.seconds * 1000).toLocaleTimeString([], {
    hour: "2-digit",
    minute: "2-digit"
  });
}

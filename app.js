import { initializeApp } from "https://www.gstatic.com/firebasejs/11.6.0/firebase-app.js";
import {
  GoogleAuthProvider,
  getAuth,
  onAuthStateChanged,
  signInWithPopup,
  signOut
} from "https://www.gstatic.com/firebasejs/11.6.0/firebase-auth.js";
import {
  collection,
  deleteDoc,
  deleteField,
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
const LS_SELECTED_GROUP_ID = "relaylink_selected_group_id";
const LS_FIREBASE_CONFIG = "relaylink_firebase_config";

let activeFirebaseConfig = null;
let app = null;
let auth = null;
let db = null;
let storage = null;

function ensureDeviceId() {
  let id = localStorage.getItem(LS_DEVICE_ID);
  if (!id) {
    id = "web_" + crypto.randomUUID().replace(/-/g, "").slice(0, 16);
    localStorage.setItem(LS_DEVICE_ID, id);
  }
  return id;
}

function getDeviceName() {
  return localStorage.getItem(LS_DEVICE_NAME) || currentUser?.displayName || "Web User";
}

const myDeviceId = ensureDeviceId();

// --- STATE ---
let currentUser = null;
let userGroups = [];
let activePair = null;
let selectedGroupId = localStorage.getItem(LS_SELECTED_GROUP_ID) || null;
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
    showToast("Notifications enabled.");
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
      userGroups = [];
      activePair = null;
      switchView("auth");
      return;
    }
    if (!localStorage.getItem(LS_DEVICE_NAME) && user.displayName) {
      localStorage.setItem(LS_DEVICE_NAME, user.displayName.slice(0, 60));
    }
    el("pairing-device-label").textContent = `Signed in as ${getDeviceName()}`;
    observeUserGroups(user.uid);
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

// --- GROUP HELPERS ---
function getGroupDisplayTitle(group) {
  if (!group) return "Group";
  if (group.groupName && group.groupName.trim()) return group.groupName.trim();
  if (group.isGroup) return `Group ${group.pairCode}`;
  return group.deviceA_deviceId === myDeviceId
    ? (group.deviceB_name || `Channel ${group.pairCode}`)
    : (group.deviceA_name || `Channel ${group.pairCode}`);
}

function buildMemberEntry(online) {
  const entry = {
    name: getDeviceName().slice(0, 60),
    deviceId: myDeviceId,
    online: !!online,
    lastSeen: serverTimestamp()
  };
  if (fcmToken) entry.fcmToken = fcmToken;
  return entry;
}

// --- GROUPS OBSERVATION & SWITCHER ---
function observeUserGroups(uid) {
  const q = query(collection(db, "pairs"), where("memberUids", "array-contains", uid));
  unsubPairs = onSnapshot(
    q,
    (snap) => {
      userGroups = snap.docs
        .map((d) => ({ id: d.id, ...d.data() }))
        .filter((p) => p.status !== "unpaired")
        .sort((a, b) => (b.updatedAt?.seconds || 0) - (a.updatedAt?.seconds || 0));

      if (userGroups.length === 0) {
        activePair = null;
        if (unsubMessages) { unsubMessages(); unsubMessages = null; }
        switchView("pairing");
        return;
      }

      const chosen = userGroups.find((g) => g.id === selectedGroupId)
        || userGroups.find((g) => g.status === "paired")
        || userGroups[0];

      activateGroup(chosen);
    },
    (err) => {
      console.error("Groups snapshot error:", err);
      showToast("Sync error: " + err.message);
    }
  );
}

function activateGroup(group) {
  if (!group || !currentUser) return;
  const changedGroup = activePair?.id !== group.id;
  activePair = group;
  selectedGroupId = group.id;
  localStorage.setItem(LS_SELECTED_GROUP_ID, group.id);

  switchView("workspace");
  renderHeader(group);
  renderGroupTaskbar();

  if (changedGroup || !unsubMessages) {
    stopCurrentPlayback();
    el("chat-list").innerHTML = "";
    el("voicemail-list").innerHTML = "";
    observePairMessages(group.id);
    startPresenceLoop();
  }
}

function selectGroup(groupId) {
  const target = userGroups.find((g) => g.id === groupId);
  if (!target) return;
  activateGroup(target);
}

function renderGroupTaskbar() {
  const list = el("group-taskbar-list");
  list.innerHTML = "";
  userGroups.forEach((group) => {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "group-pill" + (activePair && group.id === activePair.id ? " active" : "");

    const nameSpan = document.createElement("span");
    nameSpan.textContent = getGroupDisplayTitle(group);

    const codeSpan = document.createElement("span");
    codeSpan.className = "group-pill-code";
    codeSpan.textContent = group.pairCode;

    btn.appendChild(nameSpan);
    btn.appendChild(codeSpan);
    btn.addEventListener("click", () => selectGroup(group.id));
    list.appendChild(btn);
  });
}

// --- CREATE UNIQUE 4-DIGIT GROUP & JOIN BY 4-DIGIT CODE ---
async function allocateUnique4DigitCode() {
  const buf = new Uint32Array(1);
  for (let i = 0; i < 12; i++) {
    crypto.getRandomValues(buf);
    const candidate = String(1000 + (buf[0] % 9000));
    const snap = await getDoc(doc(db, "pairing_codes", candidate));
    if (!snap.exists()) return candidate;
  }
  throw new Error("Could not allocate a unique 4-digit code. Please try again.");
}

async function createGroup(rawGroupName) {
  if (!currentUser) return;
  try {
    const code = await allocateUnique4DigitCode();
    const cleanGroupName = String(rawGroupName || "").trim().slice(0, 60) || `Group ${code}`;
    const groupId = "group_" + crypto.randomUUID().replace(/-/g, "").slice(0, 16);
    const batch = writeBatch(db);

    const pairPayload = {
      pairCode: code,
      groupName: cleanGroupName,
      isGroup: true,
      members: {
        [currentUser.uid]: buildMemberEntry(true)
      },
      deviceA_id: currentUser.uid,
      deviceA_deviceId: myDeviceId,
      deviceA_name: getDeviceName(),
      deviceA_online: true,
      deviceA_lastSeen: serverTimestamp(),
      memberUids: [currentUser.uid],
      status: "paired",
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    if (fcmToken) pairPayload.deviceA_fcmToken = fcmToken;

    batch.set(doc(db, "pairs", groupId), pairPayload);
    batch.set(doc(db, "pairing_codes", code), {
      pairId: groupId,
      creatorUid: currentUser.uid,
      status: "active",
      createdAt: serverTimestamp(),
      updatedAt: serverTimestamp()
    });

    selectedGroupId = groupId;
    localStorage.setItem(LS_SELECTED_GROUP_ID, groupId);
    await batch.commit();
    el("new-group-modal").classList.add("hidden");
    showToast(`Group "${cleanGroupName}" created! Share 4-digit code ${code} so others can join.`);
  } catch (err) {
    showToast("Failed to create group: " + err.message);
  }
}

async function joinGroupByCode(rawCode) {
  if (!currentUser) return;
  const code = String(rawCode || "").trim().toUpperCase().replace(/[^A-Z0-9]/g, "");
  if (code.length < 4) {
    showToast("Enter a valid 4-digit group code.");
    return;
  }
  try {
    const codeSnap = await getDoc(doc(db, "pairing_codes", code));
    if (!codeSnap.exists()) {
      showToast(`Group code ${code} was not found.`);
      return;
    }
    const { pairId, status: codeStatus } = codeSnap.data();
    const pairRef = doc(db, "pairs", pairId);
    const pairSnap = await getDoc(pairRef);
    if (!pairSnap.exists()) {
      showToast("Target group record missing.");
      return;
    }
    const group = pairSnap.data();
    if (group.status === "unpaired") {
      showToast("This group was closed. Create a new group.");
      return;
    }
    if (!group.memberUids.includes(currentUser.uid) && group.memberUids.length >= 50) {
      showToast("This group has reached its 50-member limit.");
      return;
    }

    const updatedMembers = group.memberUids.includes(currentUser.uid)
      ? group.memberUids
      : [...group.memberUids, currentUser.uid];

    const joinUpdates = {
      memberUids: updatedMembers,
      [`members.${currentUser.uid}`]: buildMemberEntry(true),
      status: "paired",
      updatedAt: serverTimestamp()
    };

    selectedGroupId = pairId;
    localStorage.setItem(LS_SELECTED_GROUP_ID, pairId);

    if (codeStatus === "waiting" && group.status === "waiting" && !group.isGroup) {
      joinUpdates.deviceB_id = currentUser.uid;
      joinUpdates.deviceB_deviceId = myDeviceId;
      joinUpdates.deviceB_name = getDeviceName();
      joinUpdates.deviceB_online = true;
      joinUpdates.deviceB_lastSeen = serverTimestamp();
      if (fcmToken) joinUpdates.deviceB_fcmToken = fcmToken;

      const batch = writeBatch(db);
      batch.update(pairRef, joinUpdates);
      batch.update(doc(db, "pairing_codes", code), {
        status: "claimed",
        claimedBy: currentUser.uid,
        updatedAt: serverTimestamp()
      });
      await batch.commit();
    } else {
      await updateDoc(pairRef, joinUpdates);
    }

    el("new-group-modal").classList.add("hidden");
    showToast(`Joined "${getGroupDisplayTitle({ ...group, pairCode: code })}" (Code ${code}).`);
  } catch (err) {
    showToast("Join group failed: " + err.message);
  }
}

async function leaveCurrentGroup() {
  if (!currentUser || !activePair) return;
  const leavingName = getGroupDisplayTitle(activePair);
  if (!confirm(`Leave "${leavingName}"? You will stop seeing this group's messages until you re-join with code ${activePair.pairCode}.`)) {
    return;
  }
  try {
    stopCurrentPlayback();
    const remaining = (activePair.memberUids || []).filter((uid) => uid !== currentUser.uid);
    const updates = {
      memberUids: remaining,
      [`members.${currentUser.uid}`]: deleteField(),
      updatedAt: serverTimestamp()
    };
    if (activePair.deviceA_id === currentUser.uid) updates.deviceA_online = false;
    if (activePair.deviceB_id === currentUser.uid) updates.deviceB_online = false;
    if (remaining.length === 0) updates.status = "unpaired";

    const targetId = activePair.id;
    selectedGroupId = null;
    localStorage.removeItem(LS_SELECTED_GROUP_ID);
    await updateDoc(doc(db, "pairs", targetId), updates);
    el("settings-modal").classList.add("hidden");
    showToast(`Left "${leavingName}".`);
  } catch (err) {
    showToast("Leave group failed: " + err.message);
  }
}

// Pairing View Buttons
el("btn-create-code").addEventListener("click", () => {
  const name = el("input-group-name").value;
  el("input-group-name").value = "";
  createGroup(name);
});
el("btn-join-code").addEventListener("click", () => {
  const code = el("input-join-code").value;
  el("input-join-code").value = "";
  joinGroupByCode(code);
});

// Workspace New Group Modal Buttons
el("btn-taskbar-new-group").addEventListener("click", () => {
  el("modal-group-name").value = "";
  el("modal-join-code").value = "";
  el("new-group-modal").classList.remove("hidden");
});
el("btn-settings-new-group").addEventListener("click", () => {
  el("settings-modal").classList.add("hidden");
  el("modal-group-name").value = "";
  el("modal-join-code").value = "";
  el("new-group-modal").classList.remove("hidden");
});
el("btn-close-new-group").addEventListener("click", () => {
  el("new-group-modal").classList.add("hidden");
});
el("btn-modal-create-group").addEventListener("click", () => {
  createGroup(el("modal-group-name").value);
});
el("btn-modal-join-group").addEventListener("click", () => {
  joinGroupByCode(el("modal-join-code").value);
});

el("channel-chip").addEventListener("click", async () => {
  if (!activePair) return;
  await navigator.clipboard.writeText(activePair.pairCode);
  showToast(`Copied 4-digit group code ${activePair.pairCode}!`);
});
el("btn-header-leave").addEventListener("click", leaveCurrentGroup);

// --- PRESENCE ---
function renderHeader(group) {
  const title = getGroupDisplayTitle(group);
  const memberCount = Math.max(1, (group.memberUids || []).length);
  const membersMap = group.members || {};
  const onlineOthers = Object.entries(membersMap).filter(
    ([uid, info]) => uid !== currentUser?.uid && info?.online === true
  ).length;

  el("partner-name").textContent = title;
  el("channel-chip").textContent = `CODE ${group.pairCode}`;
  el("partner-dot").className = "dot " + (onlineOthers > 0 ? "dot-emerald" : "dot-amber");
  el("partner-status-text").textContent =
    `${memberCount} MEMBER${memberCount === 1 ? "" : "S"} · ${onlineOthers} ONLINE`;
}

async function updatePresence(online) {
  if (!currentUser || !activePair || activePair.status === "unpaired") return;
  try {
    const updates = {
      [`members.${currentUser.uid}`]: buildMemberEntry(online),
      updatedAt: serverTimestamp()
    };
    if (activePair.deviceA_id === currentUser.uid) {
      updates.deviceA_name = getDeviceName();
      updates.deviceA_online = online;
      updates.deviceA_lastSeen = serverTimestamp();
      if (fcmToken) updates.deviceA_fcmToken = fcmToken;
    } else if (activePair.deviceB_id === currentUser.uid) {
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

// --- MESSAGES & OFFLINE SYNC (STRICT PER-GROUP ISOLATION) ---
function observePairMessages(pairId) {
  if (unsubMessages) unsubMessages();
  if (lastObservedPairId !== pairId) {
    lastObservedPairId = pairId;
    initialVoiceSnapshotLoaded = false;
    seenVoiceIds.clear();
  }
  const q = query(collection(db, "pairs", pairId, "messages"));
  unsubMessages = onSnapshot(
    q,
    async (snap) => {
      const items = snap.docs
        .map((d) => ({ id: d.id, ...d.data() }))
        .sort((a, b) => (a.timestamp?.seconds || 0) - (b.timestamp?.seconds || 0));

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
            const title = m.type === "voice" ? `Voice note from ${m.senderName}` : `${m.senderName}`;
            const body = m.type === "voice" ? `Voice memo (${formatDuration(m.durationMs)})` : m.text;
            fireDesktopNotification(title, body);
          }
        });
        batch.commit().catch(() => {});
      }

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
    container.innerHTML = `<p class="muted small" style="text-align:center;margin:auto;">No messages in this group yet. Share code ${activePair?.pairCode || "----"} or send a message below.</p>`;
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
    container.innerHTML = `<p class="muted small" style="text-align:center;margin:auto;">Voicemail inbox is empty for this group.</p>`;
    return;
  }

  voicemails.forEach((msg) => {
    const isMine = msg.senderDeviceId === myDeviceId;
    const isUnread = !msg.read && !isMine;
    const isPlayingThis = playingMessageId === msg.id && !currentAudio.paused;

    const card = document.createElement("div");
    card.className = "vm-card" + (isUnread ? " unread" : "");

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
      if (!confirm("Delete this voice note permanently for this group?")) return;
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
    const membersSnapshot = activePair.memberUids.includes(currentUser.uid)
      ? activePair.memberUids
      : [...activePair.memberUids, currentUser.uid];
    const batch = writeBatch(db);
    batch.set(msgRef, {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: membersSnapshot,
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
    const membersSnapshot = activePair.memberUids.includes(currentUser.uid)
      ? activePair.memberUids
      : [...activePair.memberUids, currentUser.uid];
    const payload = {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: membersSnapshot,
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

  const membersBox = el("settings-members-list");
  membersBox.innerHTML = "";
  const entries = Object.entries(activePair.members || {});
  if (entries.length > 0) {
    entries.forEach(([uid, info]) => {
      const row = document.createElement("div");
      const you = uid === currentUser?.uid ? " (You)" : "";
      const online = info?.online ? " · Online" : "";
      row.textContent = `• ${info?.name || "Member"}${you}${online}`;
      membersBox.appendChild(row);
    });
  } else {
    const row = document.createElement("div");
    row.textContent = `• ${(activePair.memberUids || []).length} member(s)`;
    membersBox.appendChild(row);
  }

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
  showToast("Display name saved.");
});

el("btn-unpair").addEventListener("click", leaveCurrentGroup);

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

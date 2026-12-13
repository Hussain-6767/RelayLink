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
const maxDurationSec = 60;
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

function setDrawerOpen(open) {
  const drawer = el("group-drawer");
  const backdrop = el("group-drawer-backdrop");
  const toggleBtn = el("btn-toggle-groups");
  drawer.classList.toggle("open", open);
  drawer.setAttribute("aria-hidden", String(!open));
  backdrop.classList.toggle("hidden", !open);
  toggleBtn.classList.toggle("open", open);
  toggleBtn.setAttribute("aria-expanded", String(open));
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
    showToast("Notifications are not supported in this browser.");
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
      const body = payload.notification?.body || "New incoming message";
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
      setDrawerOpen(false);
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

function getInitials(title) {
  const words = String(title || "G").trim().split(/\s+/);
  if (words.length >= 2) return (words[0][0] + words[1][0]).toUpperCase();
  return title.slice(0, 2).toUpperCase();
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

// --- GROUPS OBSERVATION & LEFT DRAWER ---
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
        setDrawerOpen(false);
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
  renderGroupDrawerList();

  if (changedGroup || !unsubMessages) {
    stopCurrentPlayback();
    el("chat-list").innerHTML = "";
    observePairMessages(group.id);
    startPresenceLoop();
  }
}

function selectGroup(groupId) {
  const target = userGroups.find((g) => g.id === groupId);
  if (!target) return;
  activateGroup(target);
  setDrawerOpen(false);
}

function renderGroupDrawerList() {
  const list = el("group-taskbar-list");
  el("drawer-group-count").textContent = String(userGroups.length);
  list.innerHTML = "";

  userGroups.forEach((group) => {
    const title = getGroupDisplayTitle(group);
    const memberCount = Math.max(1, (group.memberUids || []).length);
    const onlineCount = Object.entries(group.members || {}).filter(
      ([uid, info]) => uid !== currentUser?.uid && info?.online === true
    ).length;

    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "drawer-group-item" + (activePair && group.id === activePair.id ? " active" : "");

    const avatar = document.createElement("div");
    avatar.className = "group-avatar";
    avatar.textContent = getInitials(title);

    const meta = document.createElement("div");
    meta.className = "drawer-group-meta";

    const topRow = document.createElement("div");
    topRow.className = "row space-between align-center gap-sm";

    const nameEl = document.createElement("span");
    nameEl.className = "drawer-group-title";
    nameEl.textContent = title;

    const codeEl = document.createElement("span");
    codeEl.className = "chip mono";
    codeEl.textContent = group.pairCode;

    topRow.appendChild(nameEl);
    topRow.appendChild(codeEl);

    const subEl = document.createElement("span");
    subEl.className = "drawer-group-sub";
    subEl.textContent = `${memberCount} member${memberCount === 1 ? "" : "s"} · ${onlineCount} online`;

    meta.appendChild(topRow);
    meta.appendChild(subEl);

    btn.appendChild(avatar);
    btn.appendChild(meta);
    btn.addEventListener("click", () => selectGroup(group.id));
    list.appendChild(btn);
  });
}

el("btn-toggle-groups").addEventListener("click", () => {
  const isOpen = el("group-drawer").classList.contains("open");
  setDrawerOpen(!isOpen);
});
el("btn-close-drawer").addEventListener("click", () => setDrawerOpen(false));
el("group-drawer-backdrop").addEventListener("click", () => setDrawerOpen(false));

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
    setDrawerOpen(false);
    showToast(`Group created! Share 4-digit code ${code} so others can join.`);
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
    setDrawerOpen(false);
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

el("btn-taskbar-new-group").addEventListener("click", () => {
  setDrawerOpen(false);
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

// --- PRESENCE ---
function renderHeader(group) {
  const onlineOthers = Object.entries(group.members || {}).filter(
    ([uid, info]) => uid !== currentUser?.uid && info?.online === true
  ).length;

  el("channel-chip").textContent = `CODE ${group.pairCode}`;
  el("partner-dot").className = "dot " + (onlineOthers > 0 ? "dot-emerald" : "dot-amber");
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

// --- UNIFIED GROUP CHAT (TEXT + VOICE IN ONE TIMELINE) ---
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
            const title = m.type === "voice" ? `Voice message from ${m.senderName}` : `${m.senderName}`;
            const body = m.type === "voice" ? `Voice message (${formatDuration(m.durationMs)})` : m.text;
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
        voices.forEach((v) => seenVoiceIds.add(v.id));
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

      renderUnifiedChat(items);
    },
    (err) => {
      console.error("Messages snapshot error:", err);
      showToast("Message sync error: " + err.message);
    }
  );
}

async function deleteMessageFromGroup(msg) {
  if (!activePair) return;
  const label = msg.type === "voice" ? "voice message" : "message";
  if (!confirm(`Delete this ${label} for everyone in the group?`)) return;
  try {
    if (playingMessageId === msg.id) {
      stopCurrentPlayback();
    }
    if (msg.storagePath) {
      await deleteObject(ref(storage, msg.storagePath)).catch(() => {});
    }
    await deleteDoc(doc(db, "pairs", activePair.id, "messages", msg.id));
    showToast("Message deleted.");
  } catch (err) {
    showToast("Delete failed: " + err.message);
  }
}

function createDeleteIconBtn(msg) {
  const btn = document.createElement("button");
  btn.type = "button";
  btn.className = "msg-delete-btn";
  btn.title = "Delete message";
  btn.setAttribute("aria-label", "Delete message");
  btn.innerHTML = `<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><polyline points="3 6 5 6 21 6"/><path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/><path d="M10 11v6M14 11v6"/><path d="M9 6V4a1 1 0 0 1 1-1h4a1 1 0 0 1 1 1v2"/></svg>`;
  btn.addEventListener("click", () => deleteMessageFromGroup(msg));
  return btn;
}

function renderUnifiedChat(items) {
  const container = el("chat-list");
  container.innerHTML = "";
  if (items.length === 0) {
    container.innerHTML = `<p class="muted small" style="text-align:center;margin:auto;">No messages yet. Share code ${activePair?.pairCode || "----"}, write a message, or tap TAP REC to send a voice note.</p>`;
    return;
  }

  items.forEach((msg) => {
    const isMine = msg.senderDeviceId === myDeviceId;
    const isVoice = msg.type === "voice";
    const row = document.createElement("div");
    row.className = "bubble-row" + (isMine ? " mine" : "");

    const bubble = document.createElement("div");
    bubble.className = "bubble" + (isVoice ? " voice-bubble" : "");

    if (!isMine) {
      const sender = document.createElement("span");
      sender.className = "mono small amber";
      sender.textContent = msg.senderName;
      bubble.appendChild(sender);
    }

    if (isVoice) {
      const isPlayingThis = playingMessageId === msg.id && !currentAudio.paused;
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
      bubble.appendChild(playerRow);
    } else {
      const body = document.createElement("div");
      body.textContent = msg.text || "";
      bubble.appendChild(body);
    }

    const footer = document.createElement("div");
    footer.className = "bubble-footer";

    const meta = document.createElement("span");
    meta.className = "bubble-meta";
    const status = isMine ? (msg.read ? " · READ" : msg.delivered ? " · DELIVERED" : " · QUEUED") : "";
    meta.textContent = (msg.timestamp ? formatTs(msg.timestamp) : "Sending...") + status;

    footer.appendChild(meta);
    footer.appendChild(createDeleteIconBtn(msg));
    bubble.appendChild(footer);

    row.appendChild(bubble);
    container.appendChild(row);
  });

  container.scrollTop = container.scrollHeight;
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

// --- TAP TO RECORD VOICE MESSAGE ---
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

async function startTapRecording() {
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
    mediaRecorder.ondataavailable = (ev) => {
      if (ev.data.size > 0) audioChunks.push(ev.data);
    };
    mediaRecorder.onstop = async () => {
      stream.getTracks().forEach((t) => t.stop());
      const durationMs = Date.now() - recordStartMs;
      if (durationMs < 350 || audioChunks.length === 0) return;
      const blob = new Blob(audioChunks, { type: actualMimeType });
      await uploadVoiceNote(blob, actualMimeType, durationMs);
    };
    mediaRecorder.start();
    isRecording = true;
    recordStartMs = Date.now();
    playChirp(740, 0.06);
    updateTapRecUi(true);
    const maxMs = maxDurationSec * 1000;
    recordTimerHandle = setInterval(() => {
      const elapsed = Date.now() - recordStartMs;
      el("rec-elapsed-timer").textContent = formatDuration(elapsed);
      if (elapsed >= maxMs) {
        stopTapRecording();
      }
    }, 100);
  } catch (err) {
    showToast("Microphone error: " + err.message);
  }
}

function stopTapRecording() {
  if (!isRecording) return;
  isRecording = false;
  clearInterval(recordTimerHandle);
  updateTapRecUi(false);
  playChirp(980, 0.06);
  if (mediaRecorder && mediaRecorder.state !== "inactive") {
    mediaRecorder.stop();
  }
}

function updateTapRecUi(recording) {
  const tapBtn = el("btn-ptt-tap");
  tapBtn.classList.toggle("recording", recording);
  tapBtn.textContent = recording ? "SEND VOICE" : "TAP REC";
  el("rec-status-pill").classList.toggle("hidden", !recording);
  if (recording) {
    el("rec-elapsed-timer").textContent = "00:00";
  }
}

async function uploadVoiceNote(blob, mimeType, durationMs) {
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
      interrupt: false,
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
  } catch (err) {
    showToast("Voice upload failed: " + err.message);
  }
}

el("btn-ptt-tap").addEventListener("click", () => {
  if (isRecording) {
    stopTapRecording();
  } else {
    startTapRecording();
  }
});

// --- SETTINGS MODAL ---
el("btn-open-settings").addEventListener("click", () => {
  if (!activePair) return;
  el("settings-group-title").textContent = getGroupDisplayTitle(activePair);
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

function formatTs(ts) {
  if (!ts || !ts.seconds) return "";
  return new Date(ts.seconds * 1000).toLocaleTimeString([], {
    hour: "2-digit",
    minute: "2-digit"
  });
}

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

// --- STORAGE KEYS ---
const LS_DEVICE_ID = "relaylink_pc_device_id";
const LS_DEVICE_NAME = "relaylink_pc_device_name";
const LS_SELECTED_GROUP_ID = "relaylink_selected_group_id";
const LS_FIREBASE_CONFIG = "relaylink_firebase_config";
const LS_THEME = "relaylink_theme";

const MEMBER_COLORS = ["#0284c7", "#059669", "#d97706", "#7c3aed", "#db2777", "#0d9488", "#ea580c"];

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
const bgGroupUnsubs = new Map();
const bgGroupInitialized = new Set();
const seenNotificationMsgIds = new Set();
let activityNotifications = [];
let heartbeatTimer = null;
let fcmToken = null;
let mediaRecorder = null;
let activeMicStream = null;
let audioChunks = [];
let recordStartMs = 0;
let recordTimerHandle = null;
let isRecording = false;
let activePointerId = null;
let holdHintTimeout = null;
const maxDurationSec = 60;
let currentAudio = new Audio();
let playingMessageId = null;
let playbackSpeed = 1;
const groupSearchQuery = { value: "" };

// --- DOM REFS ---
const el = (id) => document.getElementById(id);
const viewConfig = el("view-config");
const viewAuth = el("view-auth");
const viewPairing = el("view-pairing");
const viewWorkspace = el("view-workspace");

// --- THEME (WHITE WHATSAPP DEFAULT / BLACK DARK THEME) ---
function applyTheme(theme) {
  const normalized = theme === "dark" ? "dark" : "light";
  document.documentElement.setAttribute("data-theme", normalized);
  localStorage.setItem(LS_THEME, normalized);
  const metaTheme = document.querySelector('meta[name="theme-color"]');
  if (metaTheme) {
    metaTheme.setAttribute("content", normalized === "dark" ? "#202c33" : "#ffffff");
  }
}

function toggleTheme() {
  const current = document.documentElement.getAttribute("data-theme") || "light";
  applyTheme(current === "dark" ? "light" : "dark");
}

applyTheme(localStorage.getItem(LS_THEME) || "light");
el("btn-toggle-theme").addEventListener("click", toggleTheme);
el("btn-pairing-theme").addEventListener("click", toggleTheme);

// --- TOAST (Errors & Pairing Info Only — Never for Delete) ---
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
  } catch (_) {}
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
    gain.gain.setValueAtTime(0.07, ctx.currentTime);
    gain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + duration);
    osc.connect(gain);
    gain.connect(ctx.destination);
    osc.start();
    osc.stop(ctx.currentTime + duration);
  } catch (_) {}
}

// --- IN-APP NOTIFICATION CENTER + OPTIONAL BROWSER NOTIFICATIONS ---
function addNotificationItem({ id, groupId, groupTitle, senderName, preview, tsSec }) {
  if (!id || seenNotificationMsgIds.has(id)) return;
  seenNotificationMsgIds.add(id);
  activityNotifications.unshift({
    id,
    groupId,
    groupTitle,
    senderName,
    preview,
    tsSec: tsSec || Math.floor(Date.now() / 1000),
    unread: true
  });
  if (activityNotifications.length > 50) {
    activityNotifications = activityNotifications.slice(0, 50);
  }
  renderNotificationsUi();
  renderGroupDrawerList();
}

function renderNotificationsUi() {
  const unreadCount = activityNotifications.filter((n) => n.unread).length;
  const badge = el("notif-badge");
  badge.textContent = unreadCount > 99 ? "99+" : String(unreadCount);
  badge.classList.toggle("hidden", unreadCount === 0);
  el("modal-notif-count").textContent = String(activityNotifications.length);

  const list = el("notifications-list");
  list.innerHTML = "";
  if (activityNotifications.length === 0) {
    list.innerHTML = `<p class="muted small" style="text-align:center;padding:1.25rem 0;">No incoming message notifications yet.</p>`;
    return;
  }

  activityNotifications.forEach((n) => {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "notif-item" + (n.unread ? " unread" : "");

    const top = document.createElement("div");
    top.className = "notif-item-top";
    const who = document.createElement("span");
    who.textContent = `${n.senderName} · ${n.groupTitle}`;
    const time = document.createElement("span");
    time.className = "mono small muted";
    time.textContent = formatTs({ seconds: n.tsSec });
    top.appendChild(who);
    top.appendChild(time);

    const body = document.createElement("div");
    body.className = "notif-item-body";
    body.textContent = n.preview;

    btn.appendChild(top);
    btn.appendChild(body);
    btn.addEventListener("click", () => {
      n.unread = false;
      renderNotificationsUi();
      el("notifications-modal").classList.add("hidden");
      if (n.groupId) selectGroup(n.groupId);
    });
    list.appendChild(btn);
  });
}

el("btn-open-notifications").addEventListener("click", () => {
  renderNotificationsUi();
  el("notifications-modal").classList.remove("hidden");
  activityNotifications.forEach((n) => { n.unread = false; });
  renderNotificationsUi();
  renderGroupDrawerList();
});

el("btn-close-notifications").addEventListener("click", () => {
  el("notifications-modal").classList.add("hidden");
});

el("btn-clear-notifications").addEventListener("click", () => {
  activityNotifications = [];
  renderNotificationsUi();
  renderGroupDrawerList();
});

async function setupWebNotifications() {
  if (!("Notification" in window)) {
    showToast("Desktop notifications are not supported in this browser.");
    return;
  }
  const perm = await Notification.requestPermission();
  if (perm === "granted") {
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
  playChirp(1040, 0.09);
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
      activityNotifications = [];
      seenNotificationMsgIds.clear();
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
  initFirebase(cfg);
});

el("btn-reset-browser-config").addEventListener("click", () => {
  localStorage.removeItem(LS_FIREBASE_CONFIG);
  location.reload();
});

function teardownListeners() {
  if (unsubPairs) { unsubPairs(); unsubPairs = null; }
  if (unsubMessages) { unsubMessages(); unsubMessages = null; }
  bgGroupUnsubs.forEach((u) => u());
  bgGroupUnsubs.clear();
  bgGroupInitialized.clear();
  if (heartbeatTimer) { clearInterval(heartbeatTimer); heartbeatTimer = null; }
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

function getSenderColor(name) {
  let hash = 0;
  const s = String(name || "");
  for (let i = 0; i < s.length; i++) {
    hash = ((hash << 5) - hash) + s.charCodeAt(i);
    hash |= 0;
  }
  return MEMBER_COLORS[Math.abs(hash) % MEMBER_COLORS.length];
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

      syncBackgroundGroupListeners(userGroups);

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

function syncBackgroundGroupListeners(groups) {
  const validIds = new Set(groups.map((g) => g.id));
  for (const [gid, unsub] of bgGroupUnsubs.entries()) {
    if (!validIds.has(gid)) {
      unsub();
      bgGroupUnsubs.delete(gid);
      bgGroupInitialized.delete(gid);
    }
  }

  groups.slice(0, 12).forEach((group) => {
    if (bgGroupUnsubs.has(group.id)) return;
    const msgQ = query(collection(db, "pairs", group.id, "messages"));
    const unsub = onSnapshot(
      msgQ,
      (snap) => {
        const groupTitle = getGroupDisplayTitle(group);
        if (!bgGroupInitialized.has(group.id)) {
          bgGroupInitialized.add(group.id);
          snap.docs.forEach((d) => {
            const m = d.data();
            if (m.senderDeviceId !== myDeviceId && !m.read) {
              seenNotificationMsgIds.add(d.id);
              activityNotifications.unshift({
                id: d.id,
                groupId: group.id,
                groupTitle,
                senderName: m.senderName || "Member",
                preview: m.type === "voice"
                  ? `Sent a voice message (${formatDuration(m.durationMs || 0)})`
                  : `Sent: ${m.text || ""}`,
                tsSec: m.timestamp?.seconds || Math.floor(Date.now() / 1000),
                unread: true
              });
            }
          });
          activityNotifications.sort((a, b) => b.tsSec - a.tsSec);
          activityNotifications = activityNotifications.slice(0, 50);
          renderNotificationsUi();
          renderGroupDrawerList();
          return;
        }

        snap.docChanges().forEach((change) => {
          if (change.type !== "added") return;
          const m = change.doc.data();
          if (m.senderDeviceId === myDeviceId) return;
          const preview = m.type === "voice"
            ? `Sent a voice message (${formatDuration(m.durationMs || 0)})`
            : `Sent: ${m.text || ""}`;
          addNotificationItem({
            id: change.doc.id,
            groupId: group.id,
            groupTitle,
            senderName: m.senderName || "Member",
            preview,
            tsSec: m.timestamp?.seconds || Math.floor(Date.now() / 1000)
          });
          fireDesktopNotification(`${m.senderName || "Member"} (${groupTitle})`, preview);
        });
      },
      () => {}
    );
    bgGroupUnsubs.set(group.id, unsub);
  });
}

function activateGroup(group) {
  if (!group || !currentUser) return;
  const changedGroup = activePair?.id !== group.id;
  activePair = group;
  selectedGroupId = group.id;
  localStorage.setItem(LS_SELECTED_GROUP_ID, group.id);

  switchView("workspace");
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

  const filter = groupSearchQuery.value.trim().toLowerCase();
  const visible = filter
    ? userGroups.filter((g) => {
        const title = getGroupDisplayTitle(g).toLowerCase();
        return title.includes(filter) || String(g.pairCode || "").toLowerCase().includes(filter);
      })
    : userGroups;

  if (visible.length === 0) {
    list.innerHTML = `<p class="muted small" style="text-align:center;padding:1rem;">No matching groups.</p>`;
    return;
  }

  visible.forEach((group) => {
    const title = getGroupDisplayTitle(group);
    const memberCount = Math.max(1, (group.memberUids || []).length);
    const onlineCount = Object.entries(group.members || {}).filter(
      ([uid, info]) => uid !== currentUser?.uid && info?.online === true
    ).length;
    const unreadInGroup = activityNotifications.filter((n) => n.groupId === group.id && n.unread).length;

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
    codeEl.textContent = unreadInGroup > 0 ? `${unreadInGroup} new` : group.pairCode;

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

el("drawer-search-input").addEventListener("input", (e) => {
  groupSearchQuery.value = e.target.value;
  renderGroupDrawerList();
});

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
    showToast(`Group created! Invite code: ${code}`);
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

// --- PRESENCE ---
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

// --- UNIFIED GROUP CHAT (WHATSAPP BUBBLES + DATE PILLS + COPY + SILENT DELETE) ---
function observePairMessages(pairId) {
  if (unsubMessages) unsubMessages();
  const q = query(collection(db, "pairs", pairId, "messages"));
  unsubMessages = onSnapshot(
    q,
    async (snap) => {
      const items = snap.docs
        .map((d) => ({ id: d.id, ...d.data() }))
        .sort((a, b) => (a.timestamp?.seconds || Number.MAX_SAFE_INTEGER) - (b.timestamp?.seconds || Number.MAX_SAFE_INTEGER));

      const undelivered = items.filter((m) => !m.delivered && m.senderDeviceId !== myDeviceId);
      if (undelivered.length > 0) {
        const batch = writeBatch(db);
        undelivered.forEach((m) => {
          batch.update(doc(db, "pairs", pairId, "messages", m.id), {
            delivered: true,
            updatedAt: serverTimestamp()
          });
        });
        batch.commit().catch(() => {});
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
  if (!confirm(`Delete this ${label}?`)) return;
  try {
    if (playingMessageId === msg.id) {
      stopCurrentPlayback();
    }
    if (msg.storagePath) {
      await deleteObject(ref(storage, msg.storagePath)).catch(() => {});
    }
    await deleteDoc(doc(db, "pairs", activePair.id, "messages", msg.id));
    // Intentionally silent on delete (no notification/toast banner)
  } catch (err) {
    showToast("Delete failed: " + err.message);
  }
}

function createCopyBtn(text) {
  const btn = document.createElement("button");
  btn.type = "button";
  btn.className = "msg-action-btn";
  btn.title = "Copy message";
  btn.setAttribute("aria-label", "Copy message");
  btn.innerHTML = `<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="9" y="9" width="13" height="13" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/></svg>`;
  btn.addEventListener("click", async () => {
    await navigator.clipboard.writeText(text || "");
    btn.style.color = "var(--accent-strong)";
    setTimeout(() => { btn.style.color = ""; }, 1000);
  });
  return btn;
}

function createDeleteIconBtn(msg) {
  const btn = document.createElement("button");
  btn.type = "button";
  btn.className = "msg-action-btn msg-delete-btn";
  btn.title = "Delete message";
  btn.setAttribute("aria-label", "Delete message");
  btn.innerHTML = `<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><polyline points="3 6 5 6 21 6"/><path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/><path d="M10 11v6M14 11v6"/><path d="M9 6V4a1 1 0 0 1 1-1h4a1 1 0 0 1 1 1v2"/></svg>`;
  btn.addEventListener("click", () => deleteMessageFromGroup(msg));
  return btn;
}

function getDateLabel(ts) {
  if (!ts || !ts.seconds) return "Today";
  const d = new Date(ts.seconds * 1000);
  const now = new Date();
  const todayStr = now.toDateString();
  const yest = new Date(now);
  yest.setDate(now.getDate() - 1);
  if (d.toDateString() === todayStr) return "Today";
  if (d.toDateString() === yest.toDateString()) return "Yesterday";
  return d.toLocaleDateString([], { month: "short", day: "numeric", year: "numeric" });
}

function renderUnifiedChat(items) {
  const container = el("chat-list");
  const wasNearBottom = container.scrollHeight - container.scrollTop - container.clientHeight < 90;
  container.innerHTML = "";
  if (items.length === 0) {
    container.innerHTML = `<div class="date-pill">Hold the mic button to send a voice message or write below</div>`;
    return;
  }

  let lastDateLabel = null;

  items.forEach((msg) => {
    const dateLabel = getDateLabel(msg.timestamp);
    if (dateLabel !== lastDateLabel) {
      lastDateLabel = dateLabel;
      const pill = document.createElement("div");
      pill.className = "date-pill";
      pill.textContent = dateLabel;
      container.appendChild(pill);
    }

    const isMine = msg.senderDeviceId === myDeviceId;
    const isVoice = msg.type === "voice";
    const row = document.createElement("div");
    row.className = "bubble-row" + (isMine ? " mine" : "");

    const bubble = document.createElement("div");
    bubble.className = "bubble" + (isVoice ? " voice-bubble" : "");

    if (!isMine) {
      const sender = document.createElement("span");
      sender.className = "sender-name";
      sender.style.color = getSenderColor(msg.senderName);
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

      const speedBtn = document.createElement("button");
      speedBtn.type = "button";
      speedBtn.className = "vm-speed-btn mono";
      speedBtn.textContent = `${playbackSpeed}x`;
      speedBtn.title = "Change playback speed";
      speedBtn.addEventListener("click", () => {
        playbackSpeed = playbackSpeed === 1 ? 1.5 : playbackSpeed === 1.5 ? 2 : 1;
        currentAudio.playbackRate = playbackSpeed;
        document.querySelectorAll(".vm-speed-btn").forEach((b) => {
          b.textContent = `${playbackSpeed}x`;
        });
      });

      playerRow.appendChild(playBtn);
      playerRow.appendChild(scrubber);
      playerRow.appendChild(durLabel);
      playerRow.appendChild(speedBtn);
      bubble.appendChild(playerRow);
    } else {
      const body = document.createElement("div");
      body.className = "bubble-text";
      body.textContent = msg.text || "";
      bubble.appendChild(body);
    }

    const footer = document.createElement("div");
    footer.className = "bubble-footer";

    const meta = document.createElement("span");
    meta.className = "bubble-meta";
    const timeStr = msg.timestamp ? formatTs(msg.timestamp) : "Sending...";
    meta.textContent = timeStr + " ";
    if (isMine) {
      const tick = document.createElement("span");
      tick.className = msg.read ? "tick-read" : "tick-sent";
      tick.textContent = msg.read ? "✓✓" : msg.delivered ? "✓✓" : "✓";
      meta.appendChild(tick);
    }

    const actions = document.createElement("div");
    actions.className = "bubble-actions";
    if (!isVoice && msg.text) {
      actions.appendChild(createCopyBtn(msg.text));
    }
    actions.appendChild(createDeleteIconBtn(msg));

    footer.appendChild(meta);
    footer.appendChild(actions);
    bubble.appendChild(footer);

    row.appendChild(bubble);
    container.appendChild(row);
  });

  if (wasNearBottom || items.length <= 20) {
    container.scrollTop = container.scrollHeight;
  }
  updateScrollBottomButton();
}

function updateScrollBottomButton() {
  const container = el("chat-list");
  const distFromBottom = container.scrollHeight - container.scrollTop - container.clientHeight;
  el("btn-scroll-bottom").classList.toggle("hidden", distFromBottom < 140);
}
el("chat-list").addEventListener("scroll", updateScrollBottomButton);
el("btn-scroll-bottom").addEventListener("click", () => {
  const c = el("chat-list");
  c.scrollTo({ top: c.scrollHeight, behavior: "smooth" });
});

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
      currentAudio.playbackRate = playbackSpeed;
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
  currentAudio.playbackRate = playbackSpeed;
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
function updateSendButtonVisibility() {
  const hasText = el("chat-input").value.trim().length > 0;
  el("btn-send-text").classList.toggle("hidden", !hasText);
}
el("chat-input").addEventListener("input", updateSendButtonVisibility);

el("chat-form").addEventListener("submit", async (e) => {
  e.preventDefault();
  if (!currentUser || !activePair) return;
  const text = el("chat-input").value.trim();
  if (!text) return;
  el("chat-input").value = "";
  updateSendButtonVisibility();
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

// --- HOLD-TO-RECORD VOICE MESSAGE (MIC ICON) ---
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

function showHoldHintBriefly() {
  el("hold-hint-pill").classList.remove("hidden");
  clearTimeout(holdHintTimeout);
  holdHintTimeout = setTimeout(() => {
    el("hold-hint-pill").classList.add("hidden");
  }, 2200);
}

async function startHoldRecording() {
  if (isRecording || !currentUser || !activePair) return;
  stopCurrentPlayback();
  isRecording = true;
  recordStartMs = Date.now();
  try {
    const stream = await navigator.mediaDevices.getUserMedia({ audio: true });
    if (!isRecording) {
      // User already released while permission prompt was resolving
      stream.getTracks().forEach((t) => t.stop());
      return;
    }
    activeMicStream = stream;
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
      activeMicStream = null;
      const durationMs = Date.now() - recordStartMs;
      if (durationMs < 350 || audioChunks.length === 0) {
        showHoldHintBriefly();
        return;
      }
      const blob = new Blob(audioChunks, { type: actualMimeType });
      await uploadVoiceNote(blob, actualMimeType, durationMs);
    };
    mediaRecorder.start();
    recordStartMs = Date.now();
    playChirp(740, 0.05);
    updateHoldRecUi(true);

    const maxMs = maxDurationSec * 1000;
    recordTimerHandle = setInterval(() => {
      const elapsed = Date.now() - recordStartMs;
      el("rec-elapsed-timer").textContent = formatDuration(elapsed);
      if (elapsed >= maxMs) {
        stopHoldRecording();
      }
    }, 100);
  } catch (err) {
    isRecording = false;
    updateHoldRecUi(false);
    showToast("Microphone error: " + err.message);
  }
}

function stopHoldRecording() {
  if (!isRecording) return;
  isRecording = false;
  clearInterval(recordTimerHandle);
  updateHoldRecUi(false);
  if (mediaRecorder && mediaRecorder.state !== "inactive") {
    playChirp(980, 0.05);
    mediaRecorder.stop();
  } else if (activeMicStream) {
    activeMicStream.getTracks().forEach((t) => t.stop());
    activeMicStream = null;
  }
}

function updateHoldRecUi(recording) {
  const micBtn = el("btn-ptt-hold");
  micBtn.classList.toggle("recording", recording);
  el("rec-inline-bar").classList.toggle("hidden", !recording);
  el("chat-input").classList.toggle("hidden", recording);
  if (recording) {
    el("btn-send-text").classList.add("hidden");
    el("rec-elapsed-timer").textContent = "00:00";
  } else {
    updateSendButtonVisibility();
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

const micBtn = el("btn-ptt-hold");
micBtn.addEventListener("pointerdown", (e) => {
  if (e.button !== 0 && e.pointerType === "mouse") return;
  e.preventDefault();
  activePointerId = e.pointerId;
  try { micBtn.setPointerCapture(e.pointerId); } catch (_) {}
  startHoldRecording();
});
micBtn.addEventListener("pointerup", (e) => {
  if (activePointerId === e.pointerId) activePointerId = null;
  stopHoldRecording();
});
micBtn.addEventListener("pointercancel", () => {
  activePointerId = null;
  stopHoldRecording();
});
micBtn.addEventListener("contextmenu", (e) => e.preventDefault());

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

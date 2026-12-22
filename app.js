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
const QUICK_EMOJIS = [
  "😀", "😂", "🥹", "😍", "🥰", "😎", "🤩", "🤔",
  "👍", "👎", "❤️", "🔥", "🎉", "👏", "🙏", "🤝",
  "😢", "😮", "😡", "💯", "✅", "⭐", "🎤", "📷"
];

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
const groupLastMessages = new Map();
const seenNotificationMsgIds = new Set();
let activityNotifications = [];
let heartbeatTimer = null;
let fcmToken = null;

// Chat & WhatsApp Interactive State
let currentMessages = [];
let chatSearchQuery = "";
let chatFilterMode = "all"; // all | starred | image | voice
let replyTarget = null; // { id, senderName, type, preview }
let editingMessage = null; // { id, text }
let pendingPhoto = null; // { base64, dataUrl, mimeType }
let forwardSourceMsg = null;
let activeReactionMsgId = null;
let lastTypingSentMs = 0;
let typingStopTimer = null;

// Voice State
let mediaRecorder = null;
let activeMicStream = null;
let audioChunks = [];
let recordStartMs = 0;
let recordTimerHandle = null;
let isRecording = false;
let cancelRequested = false;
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

// --- SOUND CHIRP ---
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

// --- MESSAGE PREVIEW HELPER ---
function getMessageSummaryText(msg) {
  if (!msg) return "";
  if (msg.type === "voice") return `🎤 Voice (${formatDuration(msg.durationMs || 0)})`;
  if (msg.type === "image") return msg.text ? `📷 ${msg.text}` : "📷 Photo";
  return msg.text || "";
}

// --- IN-APP NOTIFICATION CENTER ---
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
  await setTypingState(false);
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
      currentMessages = [];
      activityNotifications = [];
      seenNotificationMsgIds.clear();
      groupLastMessages.clear();
      clearComposerContexts();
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

function getActiveTypers(group) {
  if (!group?.typing || !currentUser) return [];
  const now = Date.now();
  return Object.entries(group.typing)
    .filter(([uid, info]) => uid !== currentUser.uid && info && Number(info.untilMs || 0) > now)
    .map(([, info]) => String(info.name || "Someone"));
}

function renderTypingIndicatorBar() {
  const bar = el("typing-indicator-bar");
  const textEl = el("typing-indicator-text");
  if (!activePair) {
    bar.classList.add("hidden");
    return;
  }
  const typers = getActiveTypers(activePair);
  if (typers.length === 0) {
    bar.classList.add("hidden");
    return;
  }
  textEl.textContent = typers.length === 1
    ? `${typers[0]} is typing...`
    : `${typers.slice(0, 2).join(", ")} are typing...`;
  bar.classList.remove("hidden");
}

setInterval(() => {
  if (activePair) renderTypingIndicatorBar();
}, 1500);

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
        currentMessages = [];
        setDrawerOpen(false);
        if (unsubMessages) { unsubMessages(); unsubMessages = null; }
        switchView("pairing");
        return;
      }

      const chosen = userGroups.find((g) => g.id === selectedGroupId)
        || userGroups.find((g) => g.status === "paired")
        || userGroups[0];

      activateGroup(chosen);
      renderTypingIndicatorBar();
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
      groupLastMessages.delete(gid);
    }
  }

  groups.slice(0, 12).forEach((group) => {
    if (bgGroupUnsubs.has(group.id)) return;
    const msgQ = query(collection(db, "pairs", group.id, "messages"));
    const unsub = onSnapshot(
      msgQ,
      (snap) => {
        const groupTitle = getGroupDisplayTitle(group);
        const sortedDocs = snap.docs
          .map((d) => ({ id: d.id, ...d.data() }))
          .sort((a, b) => (a.timestamp?.seconds || 0) - (b.timestamp?.seconds || 0));

        if (sortedDocs.length > 0) {
          groupLastMessages.set(group.id, sortedDocs[sortedDocs.length - 1]);
        } else {
          groupLastMessages.delete(group.id);
        }

        if (!bgGroupInitialized.has(group.id)) {
          bgGroupInitialized.add(group.id);
          sortedDocs.forEach((m) => {
            if (m.senderDeviceId !== myDeviceId && !m.read) {
              seenNotificationMsgIds.add(m.id);
              activityNotifications.unshift({
                id: m.id,
                groupId: group.id,
                groupTitle,
                senderName: m.senderName || "Member",
                preview: getMessageSummaryText(m),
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
          const m = { id: change.doc.id, ...change.doc.data() };
          if (m.senderDeviceId === myDeviceId) return;
          const preview = getMessageSummaryText(m);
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
        renderGroupDrawerList();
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
  renderTypingIndicatorBar();

  if (changedGroup || !unsubMessages) {
    stopCurrentPlayback();
    clearComposerContexts();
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
    const onlineCount = Object.entries(group.members || {}).filter(
      ([uid, info]) => uid !== currentUser?.uid && info?.online === true
    ).length;
    const unreadInGroup = activityNotifications.filter((n) => n.groupId === group.id && n.unread).length;
    const lastMsg = groupLastMessages.get(group.id);
    const typers = getActiveTypers(group);

    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "drawer-group-item" + (activePair && group.id === activePair.id ? " active" : "");

    const avatarWrap = document.createElement("div");
    avatarWrap.className = "drawer-avatar-wrap";
    const avatar = document.createElement("div");
    avatar.className = "group-avatar";
    avatar.textContent = getInitials(title);
    avatarWrap.appendChild(avatar);
    if (onlineCount > 0) {
      const dot = document.createElement("span");
      dot.className = "avatar-online-dot";
      avatarWrap.appendChild(dot);
    }

    const meta = document.createElement("div");
    meta.className = "drawer-group-meta";

    const topRow = document.createElement("div");
    topRow.className = "row space-between align-center gap-sm";

    const nameEl = document.createElement("span");
    nameEl.className = "drawer-group-title";
    nameEl.textContent = title;

    const timeEl = document.createElement("span");
    timeEl.className = "drawer-time" + (unreadInGroup > 0 ? " unread" : "");
    timeEl.textContent = lastMsg?.timestamp ? formatTs(lastMsg.timestamp) : group.pairCode;

    topRow.appendChild(nameEl);
    topRow.appendChild(timeEl);

    const previewRow = document.createElement("div");
    previewRow.className = "drawer-preview-row";

    const subEl = document.createElement("span");
    subEl.className = "drawer-group-sub" + (typers.length > 0 ? " drawer-typing" : "");
    if (typers.length > 0) {
      subEl.textContent = `${typers[0]} is typing...`;
    } else if (lastMsg) {
      const prefix = lastMsg.senderDeviceId === myDeviceId ? "You: " : `${lastMsg.senderName}: `;
      subEl.textContent = prefix + getMessageSummaryText(lastMsg);
    } else {
      const memberCount = Math.max(1, (group.memberUids || []).length);
      subEl.textContent = `${memberCount} member${memberCount === 1 ? "" : "s"} · ${onlineCount} online`;
    }

    previewRow.appendChild(subEl);
    if (unreadInGroup > 0) {
      const pill = document.createElement("span");
      pill.className = "drawer-unread-pill";
      pill.textContent = unreadInGroup > 99 ? "99+" : String(unreadInGroup);
      previewRow.appendChild(pill);
    }

    meta.appendChild(topRow);
    meta.appendChild(previewRow);

    btn.appendChild(avatarWrap);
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
      [`typing.${currentUser.uid}`]: deleteField(),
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

// --- PRESENCE & REAL-TIME TYPING ---
async function setTypingState(isTyping) {
  if (!currentUser || !activePair || activePair.status !== "paired") return;
  clearTimeout(typingStopTimer);
  const now = Date.now();
  if (isTyping) {
    if (now - lastTypingSentMs < 2200) {
      typingStopTimer = setTimeout(() => setTypingState(false), 3200);
      return;
    }
    lastTypingSentMs = now;
    typingStopTimer = setTimeout(() => setTypingState(false), 3200);
    try {
      await updateDoc(doc(db, "pairs", activePair.id), {
        [`typing.${currentUser.uid}`]: {
          name: getDeviceName().slice(0, 40),
          untilMs: now + 4500
        },
        updatedAt: serverTimestamp()
      });
    } catch (_) {}
  } else if (lastTypingSentMs > 0) {
    lastTypingSentMs = 0;
    try {
      await updateDoc(doc(db, "pairs", activePair.id), {
        [`typing.${currentUser.uid}`]: deleteField(),
        updatedAt: serverTimestamp()
      });
    } catch (_) {}
  }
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

// --- SEARCH & FILTER ---
el("btn-toggle-search").addEventListener("click", () => {
  const bar = el("chat-search-bar");
  const opening = bar.classList.contains("hidden");
  bar.classList.toggle("hidden", !opening);
  el("btn-toggle-search").classList.toggle("active", opening);
  if (opening) {
    el("chat-search-input").focus();
  } else {
    chatSearchQuery = "";
    chatFilterMode = "all";
    el("chat-search-input").value = "";
    document.querySelectorAll(".filter-chip").forEach((c) => {
      c.classList.toggle("active", c.dataset.filter === "all");
    });
    renderUnifiedChat(currentMessages);
  }
});

el("btn-close-search").addEventListener("click", () => {
  el("chat-search-bar").classList.add("hidden");
  el("btn-toggle-search").classList.remove("active");
  chatSearchQuery = "";
  chatFilterMode = "all";
  el("chat-search-input").value = "";
  document.querySelectorAll(".filter-chip").forEach((c) => {
    c.classList.toggle("active", c.dataset.filter === "all");
  });
  renderUnifiedChat(currentMessages);
});

el("chat-search-input").addEventListener("input", (e) => {
  chatSearchQuery = e.target.value;
  renderUnifiedChat(currentMessages);
});

document.querySelectorAll(".filter-chip").forEach((chip) => {
  chip.addEventListener("click", () => {
    chatFilterMode = chip.dataset.filter || "all";
    document.querySelectorAll(".filter-chip").forEach((c) => {
      c.classList.toggle("active", c === chip);
    });
    renderUnifiedChat(currentMessages);
  });
});

// --- UNIFIED WHATSAPP CHAT STREAM ---
function observePairMessages(pairId) {
  if (unsubMessages) unsubMessages();
  const q = query(collection(db, "pairs", pairId, "messages"));
  unsubMessages = onSnapshot(
    q,
    async (snap) => {
      const items = snap.docs
        .map((d) => ({ id: d.id, ...d.data() }))
        .sort((a, b) => (a.timestamp?.seconds || Number.MAX_SAFE_INTEGER) - (b.timestamp?.seconds || Number.MAX_SAFE_INTEGER));

      currentMessages = items;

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
          .filter((m) => (m.type === "text" || m.type === "image") && !m.read && m.senderDeviceId !== myDeviceId)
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

// --- REACTIONS, STAR, REPLY, EDIT, FORWARD, DELETE ---
function closeReactionPicker() {
  activeReactionMsgId = null;
  el("reaction-picker").classList.add("hidden");
}

document.addEventListener("click", (e) => {
  const picker = el("reaction-picker");
  if (!picker.classList.contains("hidden") && !picker.contains(e.target) && !e.target.closest(".msg-react-trigger")) {
    closeReactionPicker();
  }
  const emojiPopup = el("emoji-picker-popup");
  if (!emojiPopup.classList.contains("hidden") && !emojiPopup.contains(e.target) && !e.target.closest("#btn-open-emoji")) {
    emojiPopup.classList.add("hidden");
  }
});

function openReactionPicker(msgId, anchorBtn) {
  const picker = el("reaction-picker");
  if (activeReactionMsgId === msgId && !picker.classList.contains("hidden")) {
    closeReactionPicker();
    return;
  }
  activeReactionMsgId = msgId;
  const rect = anchorBtn.getBoundingClientRect();
  picker.classList.remove("hidden");
  const left = Math.min(window.innerWidth - 260, Math.max(10, rect.left - 110));
  const top = Math.max(12, rect.top - 48);
  picker.style.left = `${left}px`;
  picker.style.top = `${top}px`;
}

document.querySelectorAll("#reaction-picker button").forEach((btn) => {
  btn.addEventListener("click", async () => {
    const emoji = btn.dataset.emoji;
    const msg = currentMessages.find((m) => m.id === activeReactionMsgId);
    closeReactionPicker();
    if (msg && emoji) {
      await toggleReaction(msg, emoji);
    }
  });
});

async function toggleReaction(msg, emoji) {
  if (!currentUser || !activePair) return;
  const currentMine = msg.reactions?.[currentUser.uid] || null;
  const nextVal = currentMine === emoji ? deleteField() : emoji;
  try {
    await updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
      [`reactions.${currentUser.uid}`]: nextVal,
      updatedAt: serverTimestamp()
    });
  } catch (err) {
    showToast("Reaction failed: " + err.message);
  }
}

async function toggleStarMessage(msg) {
  if (!activePair) return;
  try {
    await updateDoc(doc(db, "pairs", activePair.id, "messages", msg.id), {
      saved: !msg.saved,
      updatedAt: serverTimestamp()
    });
  } catch (err) {
    showToast("Star update failed: " + err.message);
  }
}

function startReplyTo(msg) {
  editingMessage = null;
  const preview = msg.type === "voice"
    ? `Voice message (${formatDuration(msg.durationMs || 0)})`
    : msg.type === "image"
      ? (msg.text ? `Photo: ${msg.text}` : "Photo")
      : (msg.text || "");
  replyTarget = {
    id: msg.id,
    senderName: (msg.senderName || "Member").slice(0, 60),
    type: msg.type || "text",
    preview: preview.slice(0, 180)
  };
  el("context-title").textContent = `Replying to ${replyTarget.senderName}`;
  el("context-preview").textContent = replyTarget.preview;
  el("composer-context-bar").classList.remove("hidden");
  el("chat-input").focus();
}

function startEditMessage(msg) {
  if (msg.type !== "text" || msg.senderId !== currentUser?.uid) return;
  replyTarget = null;
  pendingPhoto = null;
  el("photo-preview-bar").classList.add("hidden");
  editingMessage = { id: msg.id, text: msg.text || "" };
  el("context-title").textContent = "Editing message";
  el("context-preview").textContent = editingMessage.text;
  el("composer-context-bar").classList.remove("hidden");
  el("chat-input").value = editingMessage.text;
  updateSendButtonVisibility();
  el("chat-input").focus();
}

function clearComposerContexts() {
  replyTarget = null;
  editingMessage = null;
  pendingPhoto = null;
  el("composer-context-bar").classList.add("hidden");
  el("photo-preview-bar").classList.add("hidden");
  el("emoji-picker-popup").classList.add("hidden");
}

el("btn-cancel-context").addEventListener("click", () => {
  if (editingMessage) {
    el("chat-input").value = "";
    updateSendButtonVisibility();
  }
  replyTarget = null;
  editingMessage = null;
  el("composer-context-bar").classList.add("hidden");
});

function openForwardModal(msg) {
  forwardSourceMsg = msg;
  const list = el("forward-group-list");
  list.innerHTML = "";
  const targets = userGroups.filter((g) => g.status === "paired");
  if (targets.length === 0) {
    list.innerHTML = `<p class="muted small">No groups available.</p>`;
  } else {
    targets.forEach((grp) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "notif-item";
      const top = document.createElement("div");
      top.className = "notif-item-top";
      top.textContent = getGroupDisplayTitle(grp);
      const sub = document.createElement("div");
      sub.className = "notif-item-body";
      sub.textContent = `${Math.max(1, (grp.memberUids || []).length)} members · Code ${grp.pairCode}`;
      btn.appendChild(top);
      btn.appendChild(sub);
      btn.addEventListener("click", async () => {
        el("forward-modal").classList.add("hidden");
        await forwardMessageToGroup(forwardSourceMsg, grp);
        forwardSourceMsg = null;
      });
      list.appendChild(btn);
    });
  }
  el("forward-modal").classList.remove("hidden");
}

el("btn-close-forward").addEventListener("click", () => {
  forwardSourceMsg = null;
  el("forward-modal").classList.add("hidden");
});

async function forwardMessageToGroup(msg, targetGroup) {
  if (!currentUser || !msg || !targetGroup) return;
  try {
    const msgRef = doc(collection(db, "pairs", targetGroup.id, "messages"));
    const membersSnapshot = targetGroup.memberUids.includes(currentUser.uid)
      ? targetGroup.memberUids
      : [...targetGroup.memberUids, currentUser.uid];
    const payload = {
      senderId: currentUser.uid,
      senderDeviceId: myDeviceId,
      senderName: getDeviceName(),
      memberUids: membersSnapshot,
      type: msg.type || "text",
      forwarded: true,
      delivered: false,
      read: false,
      saved: false,
      timestamp: serverTimestamp(),
      updatedAt: serverTimestamp()
    };
    if (msg.type === "text") {
      payload.text = msg.text || "";
    } else if (msg.type === "image") {
      if (msg.imageData) payload.imageData = msg.imageData;
      if (msg.imageUrl && msg.storagePath) {
        payload.imageUrl = msg.imageUrl;
        payload.storagePath = msg.storagePath;
      }
      if (msg.text) payload.text = msg.text;
      if (msg.mimeType) payload.mimeType = msg.mimeType;
    } else if (msg.type === "voice") {
      payload.durationMs = msg.durationMs || 0;
      payload.mimeType = msg.mimeType || "audio/mp4";
      payload.interrupt = false;
      if (msg.audioData) payload.audioData = msg.audioData;
      if (msg.audioUrl && msg.storagePath) {
        payload.audioUrl = msg.audioUrl;
        payload.storagePath = msg.storagePath;
      }
    }
    const batch = writeBatch(db);
    batch.set(msgRef, payload);
    await batch.commit();
    showToast(`Forwarded to ${getGroupDisplayTitle(targetGroup)}`);
  } catch (err) {
    showToast("Forward failed: " + err.message);
  }
}

async function deleteMessageFromGroup(msg) {
  if (!activePair) return;
  const label = msg.type === "voice" ? "voice message" : msg.type === "image" ? "photo" : "message";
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

// --- PHOTO LIGHTBOX ---
function openLightbox(msg) {
  const src = resolveImageSrc(msg);
  if (!src) return;
  el("lightbox-sender").textContent = msg.senderName || "Member";
  el("lightbox-time").textContent = msg.timestamp ? formatTs(msg.timestamp) : "";
  el("lightbox-image").src = src;
  el("lightbox-download").href = src;
  const cap = el("lightbox-caption");
  if (msg.text) {
    cap.textContent = msg.text;
    cap.classList.remove("hidden");
  } else {
    cap.classList.add("hidden");
  }
  el("lightbox-modal").classList.remove("hidden");
}

el("btn-close-lightbox").addEventListener("click", () => {
  el("lightbox-modal").classList.add("hidden");
});

function resolveImageSrc(msg) {
  if (msg.imageData) {
    const mime = msg.mimeType || "image/jpeg";
    return `data:${mime};base64,${msg.imageData}`;
  }
  return msg.imageUrl || null;
}

// --- BUBBLE ACTION BUTTON FACTORIES ---
function makeIconBtn(title, svgInner, extraClass = "") {
  const btn = document.createElement("button");
  btn.type = "button";
  btn.className = `msg-action-btn ${extraClass}`.trim();
  btn.title = title;
  btn.setAttribute("aria-label", title);
  btn.innerHTML = svgInner;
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

function computeWaveformBars(seedStr, count = 24) {
  let h = 2166136261;
  for (let i = 0; i < seedStr.length; i++) {
    h ^= seedStr.charCodeAt(i);
    h = Math.imul(h, 16777619);
  }
  const bars = [];
  for (let i = 0; i < count; i++) {
    h ^= (i + 1) * 2654435761;
    h = Math.imul(h, 1597334677);
    const norm = (Math.abs(h) % 100) / 100;
    bars.push(Math.round(25 + norm * 75)); // 25%..100% height
  }
  return bars;
}

function renderUnifiedChat(items) {
  const container = el("chat-list");
  const wasNearBottom = container.scrollHeight - container.scrollTop - container.clientHeight < 95;
  container.innerHTML = "";

  const q = chatSearchQuery.trim().toLowerCase();
  const filtered = items.filter((msg) => {
    if (chatFilterMode === "starred" && !msg.saved) return false;
    if (chatFilterMode === "image" && msg.type !== "image") return false;
    if (chatFilterMode === "voice" && msg.type !== "voice") return false;
    if (q) {
      const hay = `${msg.senderName || ""} ${msg.text || ""}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  if (q || chatFilterMode !== "all") {
    el("chat-search-count").textContent = `${filtered.length} found`;
  } else {
    el("chat-search-count").textContent = "";
  }

  if (filtered.length === 0) {
    container.innerHTML = items.length === 0
      ? `<div class="date-pill">Write a message, attach a photo, or hold the mic icon to record</div>`
      : `<div class="date-pill">No matching messages in this filter</div>`;
    return;
  }

  let lastDateLabel = null;
  let prevSenderKey = null;

  filtered.forEach((msg) => {
    const dateLabel = getDateLabel(msg.timestamp);
    if (dateLabel !== lastDateLabel) {
      lastDateLabel = dateLabel;
      prevSenderKey = null;
      const pill = document.createElement("div");
      pill.className = "date-pill";
      pill.textContent = dateLabel;
      container.appendChild(pill);
    }

    const isMine = msg.senderDeviceId === myDeviceId;
    const isVoice = msg.type === "voice";
    const isImage = msg.type === "image";
    const senderKey = `${msg.senderId}_${msg.senderDeviceId}`;
    const isFirstInGroup = senderKey !== prevSenderKey;
    prevSenderKey = senderKey;

    const row = document.createElement("div");
    row.className = "bubble-row" + (isMine ? " mine" : "") + (!isFirstInGroup ? " grouped" : "");
    row.dataset.msgId = msg.id;

    const bubble = document.createElement("div");
    bubble.className = "bubble" + (isVoice ? " voice-bubble" : "") + (isFirstInGroup ? " has-tail" : "");

    if (msg.forwarded) {
      const fwd = document.createElement("span");
      fwd.className = "forwarded-tag";
      fwd.textContent = "↪ Forwarded";
      bubble.appendChild(fwd);
    }

    if (!isMine && isFirstInGroup) {
      const sender = document.createElement("span");
      sender.className = "sender-name";
      sender.style.color = getSenderColor(msg.senderName);
      sender.textContent = msg.senderName;
      bubble.appendChild(sender);
    }

    // Quoted Reply Box
    if (msg.replyTo && msg.replyTo.id) {
      const qBox = document.createElement("button");
      qBox.type = "button";
      qBox.className = "reply-quote-box";
      const qSender = document.createElement("span");
      qSender.className = "reply-quote-sender";
      qSender.textContent = msg.replyTo.senderName || "Member";
      const qText = document.createElement("span");
      qText.className = "reply-quote-text";
      qText.textContent = msg.replyTo.preview || "";
      qBox.appendChild(qSender);
      qBox.appendChild(qText);
      qBox.addEventListener("click", () => {
        const targetRow = container.querySelector(`.bubble-row[data-msg-id="${msg.replyTo.id}"]`);
        if (targetRow) {
          targetRow.scrollIntoView({ behavior: "smooth", block: "center" });
          const targetBubble = targetRow.querySelector(".bubble");
          if (targetBubble) {
            targetBubble.classList.add("bubble-highlight");
            setTimeout(() => targetBubble.classList.remove("bubble-highlight"), 1400);
          }
        }
      });
      bubble.appendChild(qBox);
    }

    // Media / Text Body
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

      const waveWrap = document.createElement("div");
      waveWrap.className = "vm-wave-wrap";

      const waveform = document.createElement("div");
      waveform.className = "vm-waveform";
      waveform.dataset.msgId = msg.id;
      const bars = computeWaveformBars(msg.id, 24);
      const progressRatio = (playingMessageId === msg.id && currentAudio.duration)
        ? currentAudio.currentTime / currentAudio.duration
        : 0;

      bars.forEach((pct, idx) => {
        const bar = document.createElement("div");
        const barRatio = (idx + 1) / bars.length;
        bar.className = "vm-wave-bar" + (barRatio <= progressRatio ? " played" : "");
        bar.style.height = `${pct}%`;
        waveform.appendChild(bar);
      });

      waveform.addEventListener("click", (ev) => {
        const rect = waveform.getBoundingClientRect();
        const ratio = Math.max(0, Math.min(1, (ev.clientX - rect.left) / rect.width));
        if (playingMessageId === msg.id && currentAudio.duration && isFinite(currentAudio.duration)) {
          currentAudio.currentTime = ratio * currentAudio.duration;
          updateWaveformProgressUi(msg.id, ratio);
        } else {
          togglePlayVoicemail(msg);
        }
      });

      const timeRow = document.createElement("div");
      timeRow.className = "vm-time-row mono";
      const posSpan = document.createElement("span");
      posSpan.className = "vm-pos-label";
      posSpan.dataset.msgId = msg.id;
      posSpan.textContent = (playingMessageId === msg.id && currentAudio.currentTime > 0)
        ? formatDuration(currentAudio.currentTime * 1000)
        : formatDuration(msg.durationMs || 0);
      timeRow.appendChild(posSpan);

      waveWrap.appendChild(waveform);
      waveWrap.appendChild(timeRow);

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
      playerRow.appendChild(waveWrap);
      playerRow.appendChild(speedBtn);
      bubble.appendChild(playerRow);
    } else if (isImage) {
      const imgSrc = resolveImageSrc(msg);
      if (imgSrc) {
        const wrap = document.createElement("div");
        wrap.className = "chat-photo-wrap";
        const img = document.createElement("img");
        img.className = "chat-photo-img";
        img.src = imgSrc;
        img.alt = msg.text || "Shared photo";
        img.loading = "lazy";
        wrap.appendChild(img);
        wrap.addEventListener("click", () => openLightbox(msg));
        bubble.appendChild(wrap);
      }
      if (msg.text) {
        const cap = document.createElement("div");
        cap.className = "bubble-text";
        cap.textContent = msg.text;
        bubble.appendChild(cap);
      }
    } else {
      const body = document.createElement("div");
      body.className = "bubble-text";
      body.textContent = msg.text || "";
      bubble.appendChild(body);
    }

    // Reactions Strip
    const reactionCounts = new Map();
    let myReaction = null;
    Object.entries(msg.reactions || {}).forEach(([uid, emoji]) => {
      if (!emoji) return;
      reactionCounts.set(emoji, (reactionCounts.get(emoji) || 0) + 1);
      if (uid === currentUser?.uid) myReaction = emoji;
    });
    if (reactionCounts.size > 0) {
      const strip = document.createElement("div");
      strip.className = "reactions-strip";
      reactionCounts.forEach((count, emoji) => {
        const chip = document.createElement("button");
        chip.type = "button";
        chip.className = "reaction-chip" + (myReaction === emoji ? " mine" : "");
        chip.textContent = count > 1 ? `${emoji} ${count}` : emoji;
        chip.addEventListener("click", () => toggleReaction(msg, emoji));
        strip.appendChild(chip);
      });
      bubble.appendChild(strip);
    }

    // Footer: Time + Edited + Star + Ticks + Action Buttons
    const footer = document.createElement("div");
    footer.className = "bubble-footer";

    const meta = document.createElement("span");
    meta.className = "bubble-meta";
    const timeStr = msg.timestamp ? formatTs(msg.timestamp) : "Sending...";
    meta.append(document.createTextNode(timeStr));
    if (msg.edited) {
      const ed = document.createElement("span");
      ed.className = "edited-tag";
      ed.textContent = "· edited";
      meta.appendChild(ed);
    }
    if (msg.saved) {
      const star = document.createElement("span");
      star.className = "star-badge";
      star.textContent = "★";
      meta.appendChild(star);
    }
    if (isMine) {
      const tick = document.createElement("span");
      tick.className = msg.read ? "tick-read" : "tick-sent";
      tick.textContent = msg.read ? "✓✓" : msg.delivered ? "✓✓" : "✓";
      meta.appendChild(tick);
    }

    const actions = document.createElement("div");
    actions.className = "bubble-actions";

    const reactBtn = makeIconBtn("React", "☺", "msg-react-trigger");
    reactBtn.addEventListener("click", () => openReactionPicker(msg.id, reactBtn));
    actions.appendChild(reactBtn);

    const replyBtn = makeIconBtn(
      "Reply",
      `<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"><polyline points="9 17 4 12 9 7"/><path d="M20 18v-2a4 4 0 0 0-4-4H4"/></svg>`
    );
    replyBtn.addEventListener("click", () => startReplyTo(msg));
    actions.appendChild(replyBtn);

    const starBtn = makeIconBtn(
      msg.saved ? "Unstar" : "Star",
      msg.saved ? "★" : "☆",
      msg.saved ? "starred" : ""
    );
    starBtn.addEventListener("click", () => toggleStarMessage(msg));
    actions.appendChild(starBtn);

    const fwdBtn = makeIconBtn(
      "Forward",
      `<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"><polyline points="15 17 20 12 15 7"/><path d="M4 18v-2a4 4 0 0 1 4-4h12"/></svg>`
    );
    fwdBtn.addEventListener("click", () => openForwardModal(msg));
    actions.appendChild(fwdBtn);

    if (msg.type === "text" && msg.senderId === currentUser?.uid) {
      const editBtn = makeIconBtn(
        "Edit",
        `<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 20h9"/><path d="M16.5 3.5a2.1 2.1 0 0 1 3 3L7 19l-4 1 1-4Z"/></svg>`
      );
      editBtn.addEventListener("click", () => startEditMessage(msg));
      actions.appendChild(editBtn);
    }

    if (msg.text) {
      const copyBtn = makeIconBtn(
        "Copy",
        `<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="9" y="9" width="13" height="13" rx="2"/><path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1"/></svg>`
      );
      copyBtn.addEventListener("click", async () => {
        await navigator.clipboard.writeText(msg.text || "");
        copyBtn.style.color = "var(--accent-strong)";
        setTimeout(() => { copyBtn.style.color = ""; }, 1000);
      });
      actions.appendChild(copyBtn);
    }

    const delBtn = makeIconBtn(
      "Delete message",
      `<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><polyline points="3 6 5 6 21 6"/><path d="M19 6l-1 14a2 2 0 0 1-2 2H8a2 2 0 0 1-2-2L5 6"/><path d="M10 11v6M14 11v6"/><path d="M9 6V4a1 1 0 0 1 1-1h4a1 1 0 0 1 1 1v2"/></svg>`,
      "msg-delete-btn"
    );
    delBtn.addEventListener("click", () => deleteMessageFromGroup(msg));
    actions.appendChild(delBtn);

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

// --- VOICE AUDIO PLAYBACK WITH WAVEFORM SYNC ---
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

function updateWaveformProgressUi(msgId, ratio) {
  const wave = document.querySelector(`.vm-waveform[data-msg-id="${msgId}"]`);
  if (wave) {
    const bars = wave.querySelectorAll(".vm-wave-bar");
    bars.forEach((b, idx) => {
      const barRatio = (idx + 1) / bars.length;
      b.classList.toggle("played", ratio > 0 && barRatio <= ratio);
    });
  }
  const posLabel = document.querySelector(`.vm-pos-label[data-msg-id="${msgId}"]`);
  if (posLabel && currentAudio.duration && isFinite(currentAudio.duration) && msgId === playingMessageId) {
    posLabel.textContent = formatDuration(currentAudio.currentTime * 1000);
  }
}

function stopCurrentPlayback() {
  const prevId = playingMessageId;
  currentAudio.pause();
  playingMessageId = null;
  if (prevId) updateWaveformProgressUi(prevId, 0);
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
    if (currentAudio.duration && isFinite(currentAudio.duration)) {
      const ratio = currentAudio.currentTime / currentAudio.duration;
      updateWaveformProgressUi(msg.id, ratio);
    }
  });
  currentAudio.addEventListener("ended", () => {
    updateWaveformProgressUi(msg.id, 0);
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

// --- EMOJI PICKER ---
(function buildEmojiGrid() {
  const grid = el("emoji-grid");
  QUICK_EMOJIS.forEach((em) => {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = "emoji-btn";
    btn.textContent = em;
    btn.addEventListener("click", () => {
      const input = el("chat-input");
      input.value = (input.value + em).slice(0, 2000);
      updateSendButtonVisibility();
      input.focus();
      setTypingState(true);
    });
    grid.appendChild(btn);
  });
})();

el("btn-open-emoji").addEventListener("click", () => {
  el("emoji-picker-popup").classList.toggle("hidden");
});

// --- PHOTO ATTACHMENT + COMPRESSION + DRAG-DROP + CLIPBOARD PASTE ---
function compressImageToJpeg(file) {
  return new Promise((resolve, reject) => {
    const reader = new FileReader();
    reader.onload = () => {
      const img = new Image();
      img.onload = () => {
        const maxDim = 1024;
        let w = img.width;
        let h = img.height;
        if (w > maxDim || h > maxDim) {
          if (w >= h) {
            h = Math.round((h * maxDim) / w);
            w = maxDim;
          } else {
            w = Math.round((w * maxDim) / h);
            h = maxDim;
          }
        }
        const canvas = document.createElement("canvas");
        canvas.width = w;
        canvas.height = h;
        const ctx = canvas.getContext("2d");
        ctx.drawImage(img, 0, 0, w, h);

        let quality = 0.82;
        let dataUrl = canvas.toDataURL("image/jpeg", quality);
        let base64 = dataUrl.split(",")[1] || "";
        while (base64.length > 720000 && quality > 0.35) {
          quality -= 0.12;
          dataUrl = canvas.toDataURL("image/jpeg", quality);
          base64 = dataUrl.split(",")[1] || "";
        }
        if (!base64 || base64.length > 890000) {
          reject(new Error("Image is too large even after compression."));
          return;
        }
        resolve({ base64, dataUrl, mimeType: "image/jpeg" });
      };
      img.onerror = () => reject(new Error("Unable to read image file."));
      img.src = String(reader.result || "");
    };
    reader.onerror = () => reject(new Error("Failed to load image."));
    reader.readAsDataURL(file);
  });
}

async function handleSelectedImageFile(file) {
  if (!file || !file.type.startsWith("image/")) {
    showToast("Please select a valid image file.");
    return;
  }
  try {
    editingMessage = null;
    pendingPhoto = await compressImageToJpeg(file);
    el("photo-preview-img").src = pendingPhoto.dataUrl;
    el("photo-preview-bar").classList.remove("hidden");
    updateSendButtonVisibility();
    el("chat-input").focus();
  } catch (err) {
    showToast(err.message);
  }
}

el("btn-attach-photo").addEventListener("click", () => {
  el("photo-file-input").click();
});
el("photo-file-input").addEventListener("change", (e) => {
  const file = e.target.files?.[0];
  e.target.value = "";
  if (file) handleSelectedImageFile(file);
});
el("btn-cancel-photo").addEventListener("click", () => {
  pendingPhoto = null;
  el("photo-preview-bar").classList.add("hidden");
  updateSendButtonVisibility();
});

const dropZone = el("chat-drop-zone");
dropZone.addEventListener("dragover", (e) => {
  if (!activePair) return;
  e.preventDefault();
  el("drop-overlay").classList.remove("hidden");
});
dropZone.addEventListener("dragleave", (e) => {
  if (!dropZone.contains(e.relatedTarget)) {
    el("drop-overlay").classList.add("hidden");
  }
});
dropZone.addEventListener("drop", (e) => {
  e.preventDefault();
  el("drop-overlay").classList.add("hidden");
  const file = e.dataTransfer?.files?.[0];
  if (file) handleSelectedImageFile(file);
});

el("chat-input").addEventListener("paste", (e) => {
  const items = Array.from(e.clipboardData?.items || []);
  const imgItem = items.find((it) => it.type.startsWith("image/"));
  if (imgItem) {
    const file = imgItem.getAsFile();
    if (file) {
      e.preventDefault();
      handleSelectedImageFile(file);
    }
  }
});

// --- SEND TEXT / PHOTO / EDIT ---
function updateSendButtonVisibility() {
  const hasText = el("chat-input").value.trim().length > 0;
  const ready = hasText || pendingPhoto !== null;
  el("btn-send-text").classList.toggle("hidden", !ready);
}

el("chat-input").addEventListener("input", () => {
  updateSendButtonVisibility();
  const hasText = el("chat-input").value.trim().length > 0;
  if (hasText && !editingMessage) {
    setTypingState(true);
  } else {
    setTypingState(false);
  }
});

el("chat-form").addEventListener("submit", async (e) => {
  e.preventDefault();
  if (!currentUser || !activePair) return;

  const text = el("chat-input").value.trim();

  // Mode 1: Editing existing text message
  if (editingMessage) {
    if (!text) return;
    const targetId = editingMessage.id;
    el("chat-input").value = "";
    clearComposerContexts();
    updateSendButtonVisibility();
    try {
      await updateDoc(doc(db, "pairs", activePair.id, "messages", targetId), {
        text,
        edited: true,
        updatedAt: serverTimestamp()
      });
    } catch (err) {
      showToast("Edit failed: " + err.message);
    }
    return;
  }

  // Mode 2: Sending Photo (+ optional caption)
  if (pendingPhoto) {
    const photoToSend = pendingPhoto;
    const reply = replyTarget;
    el("chat-input").value = "";
    clearComposerContexts();
    updateSendButtonVisibility();
    setTypingState(false);
    try {
      const msgRef = doc(collection(db, "pairs", activePair.id, "messages"));
      const membersSnapshot = activePair.memberUids.includes(currentUser.uid)
        ? activePair.memberUids
        : [...activePair.memberUids, currentUser.uid];
      const payload = {
        senderId: currentUser.uid,
        senderDeviceId: myDeviceId,
        senderName: getDeviceName(),
        memberUids: membersSnapshot,
        type: "image",
        imageData: photoToSend.base64,
        mimeType: photoToSend.mimeType,
        delivered: false,
        read: false,
        saved: false,
        timestamp: serverTimestamp(),
        updatedAt: serverTimestamp()
      };
      if (text) payload.text = text;
      if (reply) payload.replyTo = reply;
      const batch = writeBatch(db);
      batch.set(msgRef, payload);
      await batch.commit();
    } catch (err) {
      showToast("Photo send failed: " + err.message);
    }
    return;
  }

  // Mode 3: Standard Text Message
  if (!text) return;
  const reply = replyTarget;
  el("chat-input").value = "";
  clearComposerContexts();
  updateSendButtonVisibility();
  setTypingState(false);
  try {
    const msgRef = doc(collection(db, "pairs", activePair.id, "messages"));
    const membersSnapshot = activePair.memberUids.includes(currentUser.uid)
      ? activePair.memberUids
      : [...activePair.memberUids, currentUser.uid];
    const payload = {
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
    };
    if (reply) payload.replyTo = reply;
    const batch = writeBatch(db);
    batch.set(msgRef, payload);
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
  cancelRequested = false;
  recordStartMs = Date.now();
  try {
    const stream = await navigator.mediaDevices.getUserMedia({ audio: true });
    if (!isRecording) {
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
      if (cancelRequested) {
        cancelRequested = false;
        audioChunks = [];
        return;
      }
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

function stopHoldRecording(discard = false) {
  if (!isRecording) return;
  if (discard) cancelRequested = true;
  isRecording = false;
  clearInterval(recordTimerHandle);
  updateHoldRecUi(false);
  if (mediaRecorder && mediaRecorder.state !== "inactive") {
    if (!discard) playChirp(980, 0.05);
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
  el("btn-open-emoji").classList.toggle("hidden", recording);
  el("btn-attach-photo").classList.toggle("hidden", recording);
  if (recording) {
    el("btn-send-text").classList.add("hidden");
    el("rec-elapsed-timer").textContent = "00:00";
  } else {
    updateSendButtonVisibility();
  }
}

el("btn-cancel-rec").addEventListener("click", () => stopHoldRecording(true));

async function uploadVoiceNote(blob, mimeType, durationMs) {
  if (!currentUser || !activePair) return;
  const reply = replyTarget;
  clearComposerContexts();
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
    if (reply) payload.replyTo = reply;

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
  stopHoldRecording(false);
});
micBtn.addEventListener("pointercancel", () => {
  activePointerId = null;
  stopHoldRecording(false);
});
micBtn.addEventListener("contextmenu", (e) => e.preventDefault());

document.addEventListener("keydown", (e) => {
  if (e.key === "Escape") {
    if (isRecording) stopHoldRecording(true);
    el("lightbox-modal").classList.add("hidden");
    el("forward-modal").classList.add("hidden");
    el("notifications-modal").classList.add("hidden");
    el("settings-modal").classList.add("hidden");
    el("new-group-modal").classList.add("hidden");
    closeReactionPicker();
  }
});

// --- SETTINGS MODAL ---
el("btn-open-settings").addEventListener("click", () => {
  if (!activePair) return;
  const title = getGroupDisplayTitle(activePair);
  el("settings-group-title").textContent = title;
  el("settings-pair-code").textContent = activePair.pairCode;
  el("settings-device-id").textContent = `Device ID: ${myDeviceId}`;
  el("input-settings-group-name").value = title;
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

el("btn-save-group-name").addEventListener("click", async () => {
  if (!activePair) return;
  const clean = el("input-settings-group-name").value.trim().slice(0, 60);
  if (!clean) return;
  try {
    await updateDoc(doc(db, "pairs", activePair.id), {
      groupName: clean,
      updatedAt: serverTimestamp()
    });
    el("settings-group-title").textContent = clean;
    showToast(`Group renamed to "${clean}"`);
  } catch (err) {
    showToast("Rename failed: " + err.message);
  }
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

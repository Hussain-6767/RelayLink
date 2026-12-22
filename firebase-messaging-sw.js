// Optional Background Web Push Service Worker for RelayLink PC Host
importScripts("https://www.gstatic.com/firebasejs/11.6.0/firebase-app-compat.js");
importScripts("https://www.gstatic.com/firebasejs/11.6.0/firebase-messaging-compat.js");

// Replace with your Firebase Web App config from web-host/firebase-config.js if enabling background Web Push
self.addEventListener("push", (event) => {
  const data = event.data ? event.data.json() : {};
  const title = data.notification?.title || "RelayLink";
  const body = data.notification?.body || "New incoming message or voice note";
  event.waitUntil(
    self.registration.showNotification(title, {
      body,
      tag: "relaylink-message"
    })
  );
});

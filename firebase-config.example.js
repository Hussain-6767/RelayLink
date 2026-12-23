// Copy this file to `web-host/firebase-config.js` locally (gitignored)
// OR inject it via GitHub Actions Secrets when deploying `web-host/`.
// If `firebase-config.js` is omitted, the Web Console prompts once to save this config privately in browser localStorage.

export const firebaseConfig = {
  apiKey: "REPLACE_WITH_FIREBASE_WEB_API_KEY",
  authDomain: "REPLACE_WITH_PROJECT_ID.firebaseapp.com",
  projectId: "REPLACE_WITH_PROJECT_ID",
  storageBucket: "REPLACE_WITH_PROJECT_ID.firebasestorage.app",
  messagingSenderId: "REPLACE_WITH_SENDER_ID",
  appId: "",
  databaseId: "REPLACE_WITH_FIRESTORE_DATABASE_ID",
  vapidKey: ""
};

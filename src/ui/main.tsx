import { StrictMode } from "react";
import { createRoot } from "react-dom/client";
import { App } from "./App.tsx";
import "./theme.css";

const root = document.getElementById("root");
if (root === null) throw new Error("The application root is missing.");

createRoot(root).render(
  <StrictMode>
    <App />
  </StrictMode>,
);

import { StrictMode } from "react";
import { createRoot } from "react-dom/client";
import { Guide } from "./Guide.tsx";
import "../ui/theme.css";

const root = document.getElementById("root");
if (root === null) throw new Error("The application root is missing.");

createRoot(root).render(
  <StrictMode>
    <Guide />
  </StrictMode>,
);

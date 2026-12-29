import { defineConfig } from "vite-plus";
import react from "@vitejs/plugin-react";

export default defineConfig(({ mode }) => ({
  base: "./",
  plugins: [react()],
  // Compiled from the Coq development; see experiments/checked-core/worlds/build.sh.
  fmt: { ignorePatterns: ["scripts/worlds/{worlds,quick}.cjs"] },
  lint: {
    ignorePatterns: ["scripts/worlds/{worlds,quick}.cjs"],
    options: { typeAware: true, typeCheck: true },
  },
  test: {
    include: ["src/**/*.test.ts", "scripts/**/*.test.ts"],
  },
  build: {
    target: "es2022",
    ...(mode === "library"
      ? {
          outDir: "dist/library",
          minify: false,
          lib: { entry: "src/index.ts", formats: ["es"], fileName: "funl" },
        }
      : // Two pages: the guide (the home page) and the debugger; the guide shares the machine and verifier.
        { rollupOptions: { input: { index: "index.html", debugger: "debugger.html" } } }),
  },
}));

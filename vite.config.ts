import { defineConfig } from "vite-plus";
import react from "@vitejs/plugin-react";

export default defineConfig(({ mode }) => ({
  base: "./",
  plugins: [react()],
  lint: {
    options: { typeAware: true, typeCheck: true },
  },
  test: {
    include: ["src/**/*.test.ts"],
  },
  build: {
    target: "es2022",
    ...(mode === "library"
      ? {
          outDir: "dist/library",
          minify: false,
          lib: { entry: "src/index.ts", formats: ["es"], fileName: "funl" },
        }
      : // Two pages: the debugger and the guide, which shares the machine and verifier.
        { rollupOptions: { input: { index: "index.html", learn: "learn.html" } } }),
  },
}));

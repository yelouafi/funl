/**
 * Programs the user wrote over an example: drafts kept in this browser, and
 * share links that carry a program in the URL. Neither reaches a server.
 */

/** What the user changed of one example. */
export interface Draft {
  /** The edited program the debugger runs. */
  readonly source: string;
  /** Text still in the editor, not yet run; absent when the editor is closed. */
  readonly editing?: string;
}

export type Drafts = Readonly<Record<string, Draft>>;

const STORAGE_KEY = "funl.drafts.v1";

/** Longest program a share link carries; longer links break in some places. */
export const SHARE_LIMIT = 20_000;

/** Line breaks as a textarea keeps them, so offsets agree with the editor's. */
export function normalizeNewlines(text: string): string {
  return text.replace(/\r\n?/g, "\n");
}

function isDraft(value: unknown): value is Draft {
  if (typeof value !== "object" || value === null) return false;
  const source: unknown = Reflect.get(value, "source");
  const editing: unknown = Reflect.get(value, "editing");
  return typeof source === "string" && (editing === undefined || typeof editing === "string");
}

/**
 * The drafts saved in this browser. Storage can be missing or refuse access
 * (private windows, blocked site data); then there are none.
 */
export function loadDrafts(): Drafts {
  try {
    const stored = window.localStorage.getItem(STORAGE_KEY);
    if (stored === null) return {};
    const parsed: unknown = JSON.parse(stored);
    if (typeof parsed !== "object" || parsed === null) return {};
    return Object.fromEntries(
      Object.entries(parsed).flatMap(([id, draft]: [string, unknown]) =>
        isDraft(draft)
          ? [
              [
                id,
                {
                  source: normalizeNewlines(draft.source),
                  ...(draft.editing === undefined
                    ? {}
                    : { editing: normalizeNewlines(draft.editing) }),
                },
              ],
            ]
          : [],
      ),
    );
  } catch {
    return {};
  }
}

/** Save the drafts; a failure only means they will not outlive the page. */
export function saveDrafts(drafts: Drafts): void {
  try {
    if (Object.keys(drafts).length === 0) window.localStorage.removeItem(STORAGE_KEY);
    else window.localStorage.setItem(STORAGE_KEY, JSON.stringify(drafts));
  } catch {
    // Storage is unavailable or full: keep working with the drafts in memory.
  }
}

/**
 * The drafts with `id`'s replaced. A draft that matches the original with
 * the editor closed is no draft at all.
 */
export function withDraft(
  drafts: Drafts,
  id: string,
  draft: Draft | null,
  original: string,
): Drafts {
  const others = Object.fromEntries(Object.entries(drafts).filter(([key]) => key !== id));
  if (draft === null) return others;
  if (draft.source === original && draft.editing === undefined) return others;
  return { ...others, [id]: draft };
}

/**
 * Save one example's draft over what storage holds now, so a page open in
 * another tab does not overwrite the drafts this one saved.
 */
export function persistDraft(id: string, draft: Draft | null, original: string): void {
  saveDrafts(withDraft(loadDrafts(), id, draft, original));
}

/** Whether storage holds the drafts, for a storage event from another tab. */
export function isDraftsKey(key: string | null): boolean {
  // A null key means another tab cleared all storage.
  return key === null || key === STORAGE_KEY;
}

/**
 * The drafts another tab saved, taken over these: their programs, but not
 * their open editors, which stay with the tab they were typed in. A draft
 * another tab dropped stays here while this tab is editing it.
 */
export function adoptStored(current: Drafts, stored: Drafts): Drafts {
  const ids = new Set([...Object.keys(current), ...Object.keys(stored)]);
  const adopted: Record<string, Draft> = {};
  for (const id of ids) {
    const mine = current[id];
    const theirs = stored[id];
    const source = theirs?.source ?? (mine?.editing === undefined ? undefined : mine.source);
    if (source === undefined) continue;
    adopted[id] = mine?.editing === undefined ? { source } : { source, editing: mine.editing };
  }
  return adopted;
}

/** Whether a link can carry the program: the recipient's page reads only so much. */
export function shareable(source: string): boolean {
  return source.length <= SHARE_LIMIT;
}

/** A program as URL-safe base64 of its UTF-8 bytes. */
export function encodeProgram(source: string): string {
  let binary = "";
  for (const byte of new TextEncoder().encode(source)) binary += String.fromCharCode(byte);
  return btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
}

/** The program `encodeProgram` made, or null for anything else. */
export function decodeProgram(encoded: string): string | null {
  if (!/^[A-Za-z0-9_-]*$/.test(encoded)) return null;
  try {
    const binary = atob(encoded.replaceAll("-", "+").replaceAll("_", "/"));
    const bytes = Uint8Array.from(binary, (character) => character.charCodeAt(0));
    const source = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
    return shareable(source) ? normalizeNewlines(source) : null;
  } catch {
    return null;
  }
}

/** The search and hash of a link to `exampleId`, carrying `source` when given. */
export function programLink(exampleId: string, source: string | null): string {
  const search = `?${new URLSearchParams({ example: exampleId }).toString()}`;
  return source === null ? search : `${search}#program=${encodeProgram(source)}`;
}

/**
 * What a link's hash says of a program: none (no `#program=`), one that does
 * not decode, or its source.
 */
export function linkedProgram(
  hash: string,
):
  | { readonly kind: "none" }
  | { readonly kind: "unreadable" }
  | { readonly kind: "program"; readonly source: string } {
  const encoded = new URLSearchParams(hash.replace(/^#/, "")).get("program");
  if (encoded === null) return { kind: "none" };
  const source = decodeProgram(encoded);
  return source === null ? { kind: "unreadable" } : { kind: "program", source };
}

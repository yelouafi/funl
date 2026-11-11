import { useMemo, useState } from "react";
import { ask, assume, comparisons, constant, noFacts, variable } from "../solver.ts";
import type { Comparison, Facts, Term } from "../solver.ts";
import { Prose } from "./Term.tsx";
import styles from "./Guide.module.css";

/** Facts and a question the lab opens on, and what they show. */
interface Preset {
  readonly title: string;
  readonly facts: string;
  readonly question: string;
  readonly watch: string;
}

const presets: readonly Preset[] = [
  {
    title: "implied",
    facts: "x > 5",
    question: "x > 3",
    watch:
      "`x > 5` is the edge `0 → x` of weight −6 (over the integers, that's `x ≥ 6`). The question `x > 3` asks for `0 − x ≤ −4`. The matrix already holds a tighter bound, so it's entailed.",
  },
  {
    title: "the discharged copy",
    facts: "x > 5\nx <= 3",
    question: "",
    watch:
      "This is the path condition of a copy that verify throws away: a world that assumes both. The cycle `0 → x → 0` weighs −6 + 3 = −3, in other words the facts claim `0 ≤ −3`.",
  },
  {
    title: "a chain",
    facts: "x < y\ny <= z - 2",
    question: "x < z - 2",
    watch:
      "No fact mentions `x` and `z` together. But closing the matrix adds the path through `y`: `x − z ≤ −3`. That derived cell answers the question.",
  },
  {
    title: "sharpening",
    facts: "n >= 0\nn != 0",
    question: "n >= 1",
    watch:
      "A disequality isn't a difference constraint. funl uses it in 2 ways: to refute, when the bounds force both sides to be equal, and to sharpen a tight bound it sits on. This is the shape of `fact`: in the else of `n = 0`, a natural `n` is at least 1.",
  },
  {
    title: "out of reach",
    facts: "x >= 1\ny >= x",
    question: "y = 1",
    watch:
      "Here the facts neither entail nor refute the question. So the comparison may do either, and verify splits the world in 2, one copy per answer. Try adding `y <= 1`.",
  },
];

const TERM = String.raw`(-?\d+|[A-Za-z_]\w*(?:\s*[+-]\s*\d+)?)`;
const FACT = new RegExp(String.raw`^\s*${TERM}\s*(<=|>=|!=|<|>|=)\s*${TERM}\s*$`);

/** `x`, `x + 2`, `y - 1` or `-3`, with each new name given the next variable id. */
function parseTerm(text: string, ids: Map<string, number>): Term {
  const literal = /^-?\d+$/.exec(text);
  if (literal) return constant(BigInt(text));
  const [, name = "", sign = "+", digits = "0"] =
    /^([A-Za-z_]\w*)(?:\s*([+-])\s*(\d+))?$/.exec(text) ?? [];
  let id = ids.get(name);
  if (id === undefined) {
    id = ids.size + 1;
    ids.set(name, id);
  }
  return variable(id, sign === "-" ? -BigInt(digits) : BigInt(digits));
}

/** One line as a comparison the solver takes; `>` and `>=` are their mirror images. */
function parseFact(line: string, ids: Map<string, number>): Comparison | null {
  const match = FACT.exec(line);
  if (match === null) return null;
  const [, leftText = "", relation = "", rightText = ""] = match;
  const left = parseTerm(leftText, ids);
  const right = parseTerm(rightText, ids);
  switch (relation) {
    case "<":
    case "<=":
    case "=":
    case "!=":
      return { left, relation, right };
    case ">":
      return { left: right, relation: "<", right: left };
    case ">=":
      return { left: right, relation: "<=", right: left };
    default:
      return null;
  }
}

/** A stated bound `a − b ≤ weight`, drawn as an edge from a to b; 0 is the constant vertex. */
interface Edge {
  readonly a: number;
  readonly b: number;
  readonly weight: bigint;
}

function edgesOf({ left, relation, right }: Comparison): Edge[] {
  const a = left.variable ?? 0;
  const b = right.variable ?? 0;
  const difference = right.offset - left.offset;
  switch (relation) {
    case "<=":
      return [{ a, b, weight: difference }];
    case "<":
      return [{ a, b, weight: difference - 1n }];
    case "=":
      return [
        { a, b, weight: difference },
        { a: b, b: a, weight: -difference },
      ];
    case "!=":
      return [];
  }
}

/**
 * A cycle of the stated edges whose weights sum below zero, if there is one,
 * by Bellman–Ford: after as many rounds as vertices, an edge that still
 * relaxes lies behind such a cycle. Only for showing why facts are unsat; the
 * verdicts come from the solver.
 */
function negativeCycle(edges: readonly Edge[], vertices: readonly number[]): Edge[] | null {
  const distance = new Map<number, bigint>(vertices.map((vertex) => [vertex, 0n]));
  const via = new Map<number, Edge>();
  let relaxed: Edge | null = null;
  for (let round = 0; round <= vertices.length; round++) {
    relaxed = null;
    for (const edge of edges) {
      const through = (distance.get(edge.a) ?? 0n) + edge.weight;
      if (through < (distance.get(edge.b) ?? 0n)) {
        distance.set(edge.b, through);
        via.set(edge.b, edge);
        relaxed = edge;
      }
    }
    if (relaxed === null) return null;
  }
  if (relaxed === null) return null;
  // Walk back far enough to be on the cycle, then once around it.
  let vertex = relaxed.b;
  for (let count = 0; count < vertices.length; count++) vertex = via.get(vertex)?.a ?? vertex;
  const cycle: Edge[] = [];
  for (let at = vertex; cycle.length <= vertices.length;) {
    const edge = via.get(at);
    if (edge === undefined) return null;
    cycle.unshift(edge);
    at = edge.a;
    if (at === vertex) return cycle;
  }
  return null;
}

interface Lab {
  /** The variables the facts name, and 0 when a fact compares with a constant. */
  readonly vertices: readonly { readonly id: number; readonly name: string }[];
  /** Per line: the fact read from it, or null when it does not parse. */
  readonly lines: readonly { readonly text: string; readonly ok: boolean }[];
  readonly edges: readonly Edge[];
  readonly facts: Facts | "unsat";
  readonly cycle: readonly Edge[] | null;
}

function build(text: string): { lab: Lab; ids: Map<string, number> } {
  const ids = new Map<string, number>();
  const lines: { text: string; ok: boolean }[] = [];
  const edges: Edge[] = [];
  let facts: Facts | "unsat" = noFacts;
  for (const line of text.split("\n")) {
    if (line.trim() === "") continue;
    const fact = parseFact(line, ids);
    lines.push({ text: line.trim(), ok: fact !== null });
    if (fact === null) continue;
    edges.push(...edgesOf(fact));
    if (facts !== "unsat") facts = assume(facts, fact);
  }
  // The constant vertex is drawn only when a fact compares with a constant.
  const usesZero = edges.some((edge) => edge.a === 0 || edge.b === 0);
  const vertices = [
    ...(usesZero ? [{ id: 0, name: "0" }] : []),
    ...[...ids].map(([name, id]) => ({ id, name })),
  ];
  const cycle =
    facts === "unsat"
      ? negativeCycle(
          edges,
          vertices.map((vertex) => vertex.id),
        )
      : null;
  return { lab: { vertices, lines, edges, facts, cycle }, ids };
}

const WIDTH = 340;
const HEIGHT = 230;

function place(index: number, total: number): { x: number; y: number } {
  const angle = (index / total) * 2 * Math.PI - Math.PI / 2;
  return { x: WIDTH / 2 + 105 * Math.cos(angle), y: HEIGHT / 2 + 78 * Math.sin(angle) };
}

/** The stated bounds as a weighted graph; a negative cycle is drawn in the danger colour. */
function Graph({ lab }: { readonly lab: Lab }) {
  const total = lab.vertices.length;
  const position = (id: number) => lab.vertices.findIndex((vertex) => vertex.id === id);
  const onCycle = (edge: Edge) => lab.cycle?.includes(edge) === true;
  return (
    <svg
      className={styles.zoneGraph}
      viewBox={`0 0 ${WIDTH} ${HEIGHT}`}
      role="img"
      aria-label="The facts as a graph: an edge from a to b of weight k means a minus b is at most k."
    >
      <defs>
        <marker
          id="zone-arrow"
          viewBox="0 0 8 8"
          refX="7"
          refY="4"
          markerWidth="7"
          markerHeight="7"
          orient="auto"
        >
          <path d="M0 0.5 L7 4 L0 7.5 z" fill="context-stroke" />
        </marker>
      </defs>
      {lab.edges.map((edge, index) => {
        const from = place(position(edge.a), total);
        const to = place(position(edge.b), total);
        const dx = to.x - from.x;
        const dy = to.y - from.y;
        const length = Math.hypot(dx, dy) || 1;
        // Bend each edge to its left, so a pair in opposite directions stays apart.
        const bend = 22;
        const mx = (from.x + to.x) / 2 - (dy / length) * bend;
        const my = (from.y + to.y) / 2 + (dx / length) * bend;
        const inset = 15;
        const start = { x: from.x + (dx / length) * inset, y: from.y + (dy / length) * inset };
        const end = { x: to.x - (dx / length) * inset, y: to.y - (dy / length) * inset };
        return (
          <g key={index} data-cycle={onCycle(edge)}>
            <path
              d={`M${start.x} ${start.y} Q${mx} ${my} ${end.x} ${end.y}`}
              fill="none"
              markerEnd="url(#zone-arrow)"
            />
            <text
              x={(from.x + to.x) / 2 - (dy / length) * (bend - 2)}
              y={(from.y + to.y) / 2 + (dx / length) * (bend - 2)}
              textAnchor="middle"
              dominantBaseline="middle"
            >
              {String(edge.weight).replace("-", "−")}
            </text>
          </g>
        );
      })}
      {lab.vertices.map(({ id, name }, index) => {
        const { x, y } = place(index, total);
        return (
          <g key={name} data-zero={id === 0}>
            <circle cx={x} cy={y} r="13" />
            <text x={x} y={y} textAnchor="middle" dominantBaseline="central">
              {name}
            </text>
          </g>
        );
      })}
    </svg>
  );
}

/** The closed matrix: the tightest bound on row − column that the facts imply. */
function Matrix({ lab, facts }: { readonly lab: Lab; readonly facts: Facts }) {
  const bound = new Map<string, bigint>();
  for (const { left, right } of comparisons(facts)) {
    if (left.variable === null && right.variable === null) continue;
    bound.set(`${left.variable ?? 0},${right.variable ?? 0}`, right.offset);
  }
  const stated = new Set(lab.edges.map((edge) => `${edge.a},${edge.b},${edge.weight}`));
  return (
    <table className={styles.zoneMatrix}>
      <caption>tightest bound on row − column</caption>
      <thead>
        <tr>
          <th aria-hidden="true">−</th>
          {lab.vertices.map(({ name }) => (
            <th key={name} scope="col">
              {name}
            </th>
          ))}
        </tr>
      </thead>
      <tbody>
        {lab.vertices.map(({ id: a, name: row }) => (
          <tr key={row}>
            <th scope="row">{row}</th>
            {lab.vertices.map(({ id: b, name: column }) => {
              const held = a === b ? 0n : bound.get(`${a},${b}`);
              const derived = a !== b && held !== undefined && !stated.has(`${a},${b},${held}`);
              return (
                <td key={column} data-derived={derived} data-self={a === b}>
                  {held === undefined ? "·" : `≤ ${String(held).replace("-", "−")}`}
                </td>
              );
            })}
          </tr>
        ))}
      </tbody>
    </table>
  );
}

const verdicts = {
  true: { text: "entailed", count: "the comparison succeeds", tone: "good" },
  false: { text: "refuted", count: "the comparison fails", tone: "bad" },
  unknown: { text: "neither", count: "it may do either: the world splits", tone: "warn" },
} as const;

/**
 * The fact solver on its own: facts in, a closed matrix of difference bounds
 * out, and a question answered from it. This is `src/solver.ts` itself, the
 * code verify asks at every comparison.
 */
export function ZoneLab() {
  const [selected, setSelected] = useState(0);
  const preset = presets[selected] ?? presets[0];
  const [text, setText] = useState(preset?.facts ?? "");
  const [question, setQuestion] = useState(preset?.question ?? "");
  const { lab, ids } = useMemo(() => build(text), [text]);
  const asked = useMemo(() => {
    if (question.trim() === "" || lab.facts === "unsat") return null;
    // A name only the question uses is a variable the facts say nothing about.
    const fact = parseFact(question, new Map(ids));
    return fact === null ? "unreadable" : ask(lab.facts, fact);
  }, [question, lab, ids]);
  const choose = (index: number) => {
    const next = presets[index];
    if (next === undefined) return;
    setSelected(index);
    setText(next.facts);
    setQuestion(next.question);
  };
  const unread = lab.lines.filter((line) => !line.ok);
  const cycleSum = lab.cycle?.reduce((sum, edge) => sum + edge.weight, 0n);
  return (
    <div className={styles.zone}>
      <div className={styles.tabs} role="tablist" aria-label="Facts to start from">
        {presets.map((item, index) => (
          <button
            key={item.title}
            type="button"
            role="tab"
            aria-selected={index === selected}
            onClick={() => choose(index)}
          >
            {item.title}
          </button>
        ))}
      </div>
      <div className={styles.zoneBody}>
        <div className={styles.zoneInputs}>
          <label>
            <span className={styles.paneLabel}>facts on this path, one per line</span>
            <textarea
              value={text}
              rows={Math.max(3, text.split("\n").length)}
              spellCheck={false}
              onChange={(event) => setText(event.target.value)}
            />
          </label>
          {unread.length > 0 && (
            <p className={styles.warn}>
              Not a fact the solver takes: <code>{unread.map((line) => line.text).join(", ")}</code>
              . It reads <code>a ⋈ b</code> where each side is a name, an integer, or a name ± an
              integer.
            </p>
          )}
          <label>
            <span className={styles.paneLabel}>a comparison reached next</span>
            <input
              value={question}
              spellCheck={false}
              placeholder="x > 3"
              onChange={(event) => setQuestion(event.target.value)}
            />
          </label>
          <p className={styles.zoneVerdict} aria-live="polite">
            {lab.facts === "unsat" ? (
              <span data-tone="bad">
                unsat: no integers satisfy these
                {lab.cycle && cycleSum !== undefined
                  ? `. The marked cycle sums to ${String(cycleSum).replace("-", "−")}, so they claim 0 ≤ ${String(cycleSum).replace("-", "−")}`
                  : ". A disequality's sides are forced equal"}
                . A path with these facts is dead.
              </span>
            ) : asked === null ? (
              <span className={styles.quiet}>Ask something.</span>
            ) : asked === "unreadable" ? (
              <span data-tone="warn">Not a comparison the solver takes.</span>
            ) : (
              <span data-tone={verdicts[asked].tone}>
                <strong>{verdicts[asked].text}</strong>: {verdicts[asked].count}
              </span>
            )}
          </p>
        </div>
        <Graph lab={lab} />
        {lab.facts !== "unsat" && lab.vertices.length > 1 && <Matrix lab={lab} facts={lab.facts} />}
      </div>
      {preset && (
        <p className={styles.filmWatch}>
          <Prose text={preset.watch} />
        </p>
      )}
    </div>
  );
}

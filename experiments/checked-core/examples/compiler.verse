// A compiler from arithmetic to a stack machine. An expression is a number, or (1, a, b) for a + b,
// (2, a, b) for a - b, (3, a, b) for a * b.
op(n: int)<decides> := { 1 <= n <= 3; n };
expr(e: any)<decides> := if (int[e]) then { e } else { exists o, a, b { e = (o, a, b); op[o]; expr[a]; expr[b]; e } };
apply(o: op, a: int, b: int): int :=
  if (o = 1) then { a + b } else { if (o = 2) then { a - b } else { a * b } };
value(e: expr): int := if (int[e]) then { e } else { apply(e[0], value(e[1]), value(e[2])) };

// An instruction is (0, n), which puts n on the stack, or (o, 0), which takes two numbers off and puts the result on.
instruction(i: any)<decides> := exists o, n { i = (o, n); int[o]; int[n]; if (o = 0) then { i } else { op[o]; n = 0; i } };
code(c: any)<decides> := if (c = ()) then { c } else { exists i, r { c = (i, r); instruction[i]; code[r]; c } };
ints(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };

// One step fails if there are too few numbers on the stack.
step(i: instruction, s: ints)<decides>: ints :=
  if (i[0] = 0) then { (i[1], s) }
  else { exists b, a, r { s = (b, (a, r)); (apply(i[0], a, b), r) } };
exec(c: code, s: ints)<decides>: ints := if (c = ()) then { s } else { exec[c[1], step[c[0], s]] };

// What exec does, as (1, the stack at the end), or (0, ()) if it fails.
outcome(c: code, s: ints): tuple :=
  if (c = ()) then { (1, s) }
  else { if (c[0][0] = 0) then { outcome(c[1], (c[0][1], s)) }
  else { if (s = (:any, (:any, :any))) then { outcome(c[1], (apply(c[0][0], s[1][0], s[0]), s[1][1])) } else { (0, ()) } } };
// If outcome is a success, exec gives the same stack.
same_end(c: any, s: any, r: any) := ((u: int)<decides> =>
  { code[c]; ints[s]; ints[r]; if (outcome(c, s) = (1, r)) then { exec[c, s] = r; u } else { u } });
outcome_exec(c: code, s: ints, r: ints): same_end(c, s, r) :=
  if (c = ()) then { 0 } else { if (t := step[c[0], s]) then { outcome_exec(c[1], t, r) } else { 0 } };

// Code that puts the value of e on top of the stack s, and then does what rest does.
value_then(e: any, rest: any, s: any) := ((c: code)<decides> =>
  { expr[e]; code[rest]; ints[s]; outcome(c, s) = outcome(rest, (value(e), s)); c });
number_onto(n: int, rest: code, s: ints): value_then(n, rest, s) := ((0, n), rest);
compile_onto(e: expr, rest: code, s: ints): value_then(e, rest, s) :=
  if (int[e]) then { number_onto(e, rest, s) }
  else { compile_onto(e[1], compile_onto(e[2], ((e[0], 0), rest), (value(e[1]), s)), s) };

// Code that never takes too much off the stack, and leaves exactly the value of e on it.
computes(e: any) := ((c: code)<decides> => { expr[e]; exec[c, ()] = (value(e), ()); c });
compile(e: expr): computes(e) := { c := compile_onto(e, (), ()); outcome_exec(c, (), (value(e), ())); c };

value_of(e: any) := ((n: int)<decides> => { expr[e]; n = value(e); n });
calculate(e: expr): value_of(e) := { c := compile(e); if (s := exec[c, ()]) then { s[0] } else { 0 } };
0

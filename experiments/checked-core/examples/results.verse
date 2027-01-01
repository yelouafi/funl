// Who passed the exam? A result is (student, points), and students with at least `limit` points passed.
result(r: any)<decides> := exists who, points { r = (who, points); int[who]; int[points]; points >= 0; r };
results(rs: any)<decides> :=
  if (rs = ()) then { rs } else { exists h, t { rs = (h, t); result[h]; results[t]; rs } };
passed(limit: int, rs: results)<decides>: results :=
  if (rs = ()) then { rs } else { rs[0][1] >= limit; passed[limit, rs[1]]; rs };
failed(limit: int, rs: results)<decides>: results :=
  if (rs = ()) then { rs } else { rs[0][1] < limit; failed[limit, rs[1]]; rs };

// rs is made of as and bs, each in its own order, and of nothing else
woven(rs: results, as: results, bs: results)<decides>: int :=
  if (rs = ()) then { as = (); bs = (); 0 }
  else { if (as = (rs[0], :any); woven[rs[1], as[1], bs]) then { 0 } else { bs = (rs[0], :any); woven[rs[1], as, bs[1]] } };

split_of(limit: any, rs: any) := ((p: tuple)<decides> =>
  { int[limit]; results[rs]; p = (:any, :any); passed[limit, p[0]]; failed[limit, p[1]]; woven[rs, p[0], p[1]]; p });
split(limit: int, rs: results): split_of(limit, rs) :=
  if (rs = ()) then { ((), ()) }
  else {
    p := split(limit, rs[1]);
    if (rs[0][1] >= limit) then { ((rs[0], p[0]), p[1]) } else { (p[0], (rs[0], p[1])) } };

// how often the result r is in the list
often(r: result, rs: results): int :=
  if (rs = ()) then { 0 } else { if (rs[0] = r) then { 1 + often(r, rs[1]) } else { often(r, rs[1]) } };

// those who passed come first
passed_first(limit: int, rs: results)<decides>: results :=
  if (rs = ()) then { rs } else { if (rs[0][1] >= limit) then { passed_first[limit, rs[1]]; rs } else { failed[limit, rs] } };
// whatever r is, it is in the result as often as in rs
list_of(r: any, limit: any, rs: any) := ((qs: results)<decides> =>
  { result[r]; int[limit]; results[rs]; passed_first[limit, qs]; often(r, qs) = often(r, rs); qs });
// Counting in the whole is counting in the parts.
counts_split(r: any, rs: any, as: any, bs: any) := ((u: int)<decides> =>
  { result[r]; results[rs]; results[as]; results[bs]; often(r, rs) = often(r, as) + often(r, bs); u });
woven_counts(r: result, rs: results, as: results, bs: results where (woven[rs, as, bs])): counts_split(r, rs, as, bs) :=
  if (rs = ()) then { 0 }
  else { if (as = (rs[0], :any); woven[rs[1], as[1], bs]) then { woven_counts(r, rs[1], as[1], bs) }
  else { woven_counts(r, rs[1], as, bs[1]) } };
// The list as followed by bs: those who passed come first, and r is in it as often as in both.
list_from(r: any, limit: any, as: any, bs: any) := ((qs: results)<decides> =>
  { result[r]; int[limit]; results[as]; results[bs]; passed_first[limit, qs]; often(r, qs) = often(r, as) + often(r, bs); qs });
join(r: result, limit: int, as: results, bs: results where (passed[limit, as]; failed[limit, bs])): list_from(r, limit, as, bs) :=
  if (as = ()) then { bs } else { (as[0], join(r, limit, as[1], bs)) };

announce(r: result, limit: int, rs: results): list_of(r, limit, rs) := {
  p := split(limit, rs);
  woven_counts(r, rs, p[0], p[1]);
  join(r, limit, p[0], p[1]) };
0

c1 = p + 1 - d;
c2 = (p + 1) p/2 - (p + 1) d + d^2;
normalTop[m_, s_] := Sum[Binomial[m + 1, j] (-s)^(m - j), {j, 0, m}];
{FullSimplify[c2 - (p - 1) c1 + p (p - 1)/2],
 normalTop[2, 3], normalTop[2, 3] - 1/3,
 And @@ Flatten[Table[normalTop[m, s] - 1/s == (-1)^m (s - 1)^(m + 1)/s,
  {m, 2, 12}, {s, 2, 7}]]}
(* {(d-1)^2, 3, 8/3, True}; ranges are arithmetic checks only. *)

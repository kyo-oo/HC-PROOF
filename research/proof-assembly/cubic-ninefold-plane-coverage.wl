u = {x, y, z};
topChern[d_] := Times @@ ((u.#) & /@ Select[Tuples[Range[0, d], 3], Total[#] == d &]);
f = Expand[topChern[2] topChern[3] Total[u]^2 (x-y) (x-z) (y-z)];
degree = Coefficient[Coefficient[Coefficient[f, x, 8], y, 7], z, 6];
If[degree != 71280, Abort[]];
degree

(* Independent exact quadratic-residue counts and degree formula. *)
Module[{primes = {107, 503, 1013, 5003, 10007, 50021}, trace, disc, delta},
 Table[
  trace = -Total[Table[KroneckerSymbol[x^3-x+1, p], {x, 0, p-1}]];
  disc = trace^2-4p;
  delta = Ceiling[-disc/4];
  {p, trace, disc, delta, Ceiling[2 Sqrt[delta]]},
  {p, primes}]
]

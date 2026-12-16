(* Exact diagnostic for the strict GST period-error budget. *)
Table[
  With[{a = IdentityMatrix[n] - ConstantArray[1/(2 n), {n,n}],
        b = IdentityMatrix[n] - ConstantArray[1/n, {n,n}]},
    {n, Det[a], MatrixRank[a], Det[b], MatrixRank[b],
     Max[Abs[Flatten[a-IdentityMatrix[n]]]]}],
  {n, 2, 8}]
(* {n, det interior, rank interior, det boundary, rank boundary, error} *)

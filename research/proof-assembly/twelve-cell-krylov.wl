(* The owner's N12 = U + J + M, in lexicographic (carry,digit) order.
   Exact arithmetic. Run in Wolfram Language to reproduce the rank plot. *)
cells = Tuples[{Range[0, 3], Range[0, 2]}];
radix[{c_, d_}] := {Quotient[c + 4 d, 3], Mod[c + 4 d, 3]};
phase[{c_, d_}] := If[MemberQ[{0, 1, 3, 4, 5, 9}, c + 4 d], 1, -1];
u = Table[Boole[cells[[b]] == radix[cells[[a]]]], {a, 12}, {b, 12}];
j = Table[If[cells[[b]] == {3, 2} - cells[[a]], phase[cells[[a]]], 0],
    {a, 12}, {b, 12}];
matter = DiagonalMatrix[{0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2}];
fold = u + j + matter;
seed = {1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
krylov = Transpose[NestList[fold.# &, seed, 11]];
ranks = Table[MatrixRank[krylov[[All, 1 ;; i]]], {i, 12}];
Print[<|"Determinant" -> Det[krylov], "Prefix ranks" -> ranks|>];
ListLinePlot[Prepend[ranks, 0], DataRange -> {0, 12},
  Frame -> True, FrameLabel -> {"Orbit vectors used", "Exact rational rank"},
  PlotMarkers -> Automatic, PlotLabel -> "GST twelve-cell Krylov certificate"]

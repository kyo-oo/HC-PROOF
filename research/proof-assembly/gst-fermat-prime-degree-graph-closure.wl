(* Exact Hodge-character gate and rank; no floating arithmetic. *)
Clear[B,cols,rows];
cols[d_] := Range[Floor[(d-1)/2]];
rows[d_] := Select[cols[d], CoprimeQ[#,d]&];
B[d_] := Table[2 Mod[u a,d]-d,{u,rows[d]},{a,cols[d]}];
Print[Table[{d,MatrixRank[B[d]],EulerPhi[d]/2,Length[cols[d]],NullSpace[B[d]]},{d,3,31}]];
Print["sextic fourfold nonpairable character: ",
 Table[Total[Mod[u {1,1,4,4,4,4},6]],{u,{1,5}}]];

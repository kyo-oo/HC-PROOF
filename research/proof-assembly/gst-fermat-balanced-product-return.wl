(* Exact finite character certificates used in the symbolic proofs. *)
Clear[bmat,rows,cols];
cols[d_] := Range[Floor[(d-1)/2]];
rows[d_] := Select[cols[d],CoprimeQ[#,d]&];
bmat[d_] := Table[2 Mod[u a,d]-d,{u,rows[d]},{a,cols[d]}];
Print[Table[{d,bmat[d],NullSpace[bmat[d]]},{d,{6,8,9,10}}]];
patterns={{6,{1,4,4}},{8,{7,2,3}},{9,{1,7,6,4}},
{10,{1,8,8,3}},{10,{8,3,4}},{10,{9,3,4,4}},{10,{9,2,4}}};
Print[Table[With[{d=e[[1]],p=e[[2]]},{d,p,Table[Total[Mod[u p,d]],{u,Select[Range[d-1],CoprimeQ[#,d]&]}]}],{e,patterns}]];
rays={{1,0},{1,1},{1,2},{0,1},{-1,0},{-1,-1},{-1,-2},{0,-1}};
Print[Table[Det[{rays[[i]],rays[[Mod[i,8]+1]]}],{i,8}]];

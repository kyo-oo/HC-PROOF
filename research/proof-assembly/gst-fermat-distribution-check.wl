(* Independent exact Wolfram calculation; proof is in the companion .md. *)
ClearAll[ev,row,rel,test];
ev[d_,a_]:=Table[Boole[Mod[a,d]==i]-Boole[Mod[a,d]==d-i],
 {i,Floor[(d-1)/2]}];
row[d_,t_]:=Total[ev[d,#]&/@t];
rel[d_]:=Flatten[Table[
 Table[row[d,Join[Table[b/p+j*d/p,{j,0,p-1}],{d-b},
 If[p==2,{d/2},{}]]],{b,p,d-p,p}],
 {p,FactorInteger[d][[All,1]]}],1];
test[d_]:=Module[{r=rel[d],s,f,inv,inv2},
 f=Table[2 Mod[u a,d]-d,
 {u,Select[Range[Floor[(d-1)/2]],CoprimeQ[#,d]&]},
 {a,Floor[(d-1)/2]}];
 s=SmithDecomposition[r][[2]];
 inv=DeleteCases[Diagonal[s],0];
 inv2=If[Mod[d,12]==0,
 DeleteCases[Diagonal[SmithDecomposition[
 Append[r,row[d,d/12 {1,4,9,10}]]][[2]]],0],inv];
 {d,MatrixRank[f],Length[inv],Select[inv,#>1&],
 Select[inv2,#>1&],Max[Abs[Flatten[f.Transpose[r]]]]}];
test/@{8,9,12,18,24,36,54,72,108,144}
(* Actual evaluator output:
{{8,2,1,{},{},0},{9,3,1,{},{},0},{12,2,3,{2},{},0},
 {18,3,5,{},{},0},{24,4,7,{2},{},0},{36,6,11,{2},{},0},
 {54,9,17,{},{},0},{72,12,23,{2},{},0},
 {108,18,35,{2},{},0},{144,24,47,{2},{},0}} *)

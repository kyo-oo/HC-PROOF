Module[{rows},
 rows=Flatten[Table[
  With[{ds=Join[{4},ConstantArray[3,r-1]]},
   {r,s,SeriesCoefficient[Times@@(1/(1+# t)&/@ds),{t,0,s}],
    Mod[(-1)^s,3]}],{r,1,14},{s,1,8}],1];
 {Length[rows],And@@(Mod[#[[3]],3]==#[[4]]&/@rows),Take[rows,6]}]
(* Wolfram result: {112, True, {{1,1,-4,2},{1,2,16,1},{1,3,-64,2},
 {1,4,256,1},{1,5,-1024,2},{1,6,4096,1}}} *)

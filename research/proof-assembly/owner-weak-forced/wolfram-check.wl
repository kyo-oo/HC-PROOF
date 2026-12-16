Module[{g = {{4, 2}, {2, 4}}, d, checks},
 d = Inverse[g];
 checks = Table[
   With[{gg = Fold[KroneckerProduct, IdentityMatrix[1], ConstantArray[g, r]],
         dd = Fold[KroneckerProduct, IdentityMatrix[1], ConstantArray[d, r]]},
     {r, MatrixRank[gg], gg.dd == IdentityMatrix[2^r]}],
   {r, 1, 6}];
 {d, checks[[All, {1, 2}]], And @@ checks[[All, 3]]}
]

Module[{rows = Flatten[Table[
  Min[Table[Binomial[n+2 r,n+r-p],{p,s,n-s}]] == Binomial[n+2 r,r+s],
  {n,4,24},{r,0,20},{s,0,Floor[n/2]}]],
  examples = Table[{r,Binomial[4+2 r,r+2]},{r,0,8}]},
 {Length[rows],And@@rows,examples}]

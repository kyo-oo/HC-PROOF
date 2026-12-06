(* Exact signed-local-word check. This is a linear circuit, not a geometric source. *)
v={{1,0,1},{0,1,1}};
a={0,0,1}; c={-1,-1,1}; x={1,2};
d=c/(Transpose[v].x);
m=v.DiagonalMatrix[d].Transpose[v]; rhs=v.DiagonalMatrix[d].a;
positive=v.Transpose[v]; positiveRhs=v.a;
{d,m,rhs,m.x,x.rhs,MatrixRank[m],
 MatrixRank[Join[m,Transpose[{rhs}],2]],
 MatrixRank[positive],MatrixRank[Join[positive,Transpose[{positiveRhs}],2]]}

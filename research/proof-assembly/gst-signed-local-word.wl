(* Exact signed-local-word check. This is a linear circuit, not a geometric source. *)
v={{1,0,1},{0,1,1}};
a={0,0,1}; c={-1,-1,1}; x={1,2};
d=c/(Transpose[v].x);
m=v.DiagonalMatrix[d].Transpose[v]; rhs=v.DiagonalMatrix[d].a;
positive=v.Transpose[v]; positiveRhs=v.a;
{d,m,rhs,m.x,x.rhs,MatrixRank[m],
 MatrixRank[Join[m,Transpose[{rhs}],2]],
 MatrixRank[positive],MatrixRank[Join[positive,Transpose[{positiveRhs}],2]]}

(* Long circuit simultaneous rank obstruction. *)
r=4; s=2r+1; b=Table[i^j,{j,0,r-1},{i,1,s}];
a0=Join[ConstantArray[0,{s-r,r}],IdentityMatrix[s-r],2];
k=Transpose[NullSpace[b]];
{MatrixRank[b],Dimensions[k],MatrixRank[a0.k],And@@(Det[b[[All,#]]]!=0&/@Subsets[Range[s],{r}]),MatrixRank[Join[a0,b]]}

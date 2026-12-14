(* Exact independent arithmetic checks; these are not geometry or general GST proofs. *)
Module[{r=25,b=5,p,l,t,u,c={1,3,-7,11,-13,17},s,h,dual},
 p=Table[Boole[Mod[i-1,b]==j-1],{j,b},{i,r}];
 l=Transpose[p];
 t=Table[Boole[Mod[i-j,r]==1],{i,r},{j,r}];
 u=Table[Boole[Mod[i-j,b]==1],{i,b},{j,b}];
 s=CoefficientList[Series[1/Sum[c[[i+1]] h^i,{i,0,5}],{h,0,5}],h];
 dual=Table[Sum[If[j>=i+k,c[[k+1]] s[[j-i-k+1]],0],{k,0,5-i}],{i,0,5},{j,0,5}];
 {dual==IdentityMatrix[6],
 p.l==5 IdentityMatrix[b],
 p.t==u.p,
 l.p==Sum[MatrixPower[t,k b],{k,0,4}],
 MatrixPower[t-IdentityMatrix[r],r-1][[r,1]],
 Table[25 Sum[Mod[i^2+3i,7],{i,0,n}],{n,0,8}]}
]
(* Wolfram exact result:
 {True, True, True, True, 1, {0,100,175,275,275,400,525,525,625}}
*)

(* Exact polynomial and scoped forward-graph tests. No geometric inference. *)
Clear[t,s,k,a,M,B,v];
M={{25,0,0},{0,0,-625},{0,1,-14}};
B=625 Inverse[M]; v={1,1,0};
checks=Table[
 Module[{roots=Table[a[j],{j,r}],lhs,rhs,base,coef,ch},
  lhs=Coefficient[Expand[Times@@(1+(#+k)t&/@roots)],t,m];
  rhs=Sum[Binomial[r-j,m-j] k^(m-j)
    Coefficient[Expand[Times@@(1+# t&/@roots)],t,j],{j,0,m}];
  base=Times@@(1+# t&/@roots);
  coef=Coefficient[Normal[Series[
    Exp[s Normal[Series[Log[base],{t,0,m}]]],{t,0,m}]],t,m];
  ch=Sum[roots[[j]]^m,{j,1,r}]/m!;
  {r,m,Expand[lhs-rhs]===0,
   Expand[Coefficient[coef,s]-(-1)^(m-1)(m-1)! ch]===0}],
 {r,1,5},{m,1,r}];
{M,B,Det[Transpose[Table[MatrixPower[M,j].v,{j,0,2}]]],
 Det[Transpose[Table[MatrixPower[B,j].v,{j,0,2}]]],checks}
(* Output: determinants 1600 and -1600; all 30 identity checks True. *)

(* Exact symbolic audit of field-switch arithmetic. *)
assumptions = c>0 && d>0 && Element[{c,d,r,b0,b1},Reals];
b = b0 + I Sqrt[d] b1;
a = I Sqrt[d] r;
mat = {{a,-c Conjugate[b]},{c b,-c a}};
nq = d r^2+c (b0^2+d b1^2);
(* divide by i, not by a, for the actual hermitian matrix *)
hdet2 = FullSimplify[Det[mat/(I Sqrt[d])],assumptions];
(* quaternion i^2=-d, j^2=-c, k=ij *)
mul[x_,y_] := {
 x[[1]]y[[1]]-d x[[2]]y[[2]]-c x[[3]]y[[3]]-c d x[[4]]y[[4]],
 x[[1]]y[[2]]+x[[2]]y[[1]]+c(x[[3]]y[[4]]-x[[4]]y[[3]]),
 x[[1]]y[[3]]+x[[3]]y[[1]]+d(x[[4]]y[[2]]-x[[2]]y[[4]]),
 x[[1]]y[[4]]+x[[4]]y[[1]]+x[[2]]y[[3]]-x[[3]]y[[2]]
};
nr[x_] := x[[1]]^2+d x[[2]]^2+c x[[3]]^2+c d x[[4]]^2;
x={0,x1,x2,x3};y={0,y1,y2,y3};
orbit = Table[Binomial[4,k] If[k==0,1,t^k],{k,0,4},{t,0,4}];
traceSeq={0,0,0,1,-a3,a3^2-a2,-a3^3+2 a3 a2-a1};
traceMat=Table[traceSeq[[r+s+1]],{r,0,3},{s,0,3}];
checks={
 FullSimplify[Det[mat]==c nq,assumptions],
 FullSimplify[hdet2==-(c/d)nq,assumptions],
 Expand[nr[mul[x,y]]-nr[x]nr[y]]==0,
 Det[orbit]==27648,
 MatrixRank[orbit]==5,
 Det[traceMat]==1
};
Print[{checks,hdet2,Det[orbit]}];
If[!And@@checks,Exit[1]];

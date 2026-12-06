(* Exact symbolic checks for gst-quadratic-spectral-anchor.md. *)
ClearAll[a,b,c,d,dd,t,x,h,m,u,p,q,ii,s,vct,checks];
q={{a,b},{c,d}}; ii=IdentityMatrix[2];
s=ArrayFlatten[{{q,dd ii-q.q},{ii,-q}}];
vct=ArrayFlatten[{{q+t ii},{ii}}];
checks=<|
 "ScalarSquare" -> (Expand[s.s-dd IdentityMatrix[4]]===ConstantArray[0,{4,4}]),
 "TraceZero" -> (Expand[Tr[s]]===0),
 "EigenGraph" -> (Expand[(s-t IdentityMatrix[4]).vct]===ArrayFlatten[{{(dd-t^2) ii},{ConstantArray[0,{2,2}]}}]),
 "AnchorReturn" -> And@@Flatten[Table[Coefficient[Expand[(x+h^p)^2 h^(n-p)],h,n]===2 x,{n,1,10},{p,1,n}]],
 "RankBoundCoefficient" -> And@@Table[Expand[Coefficient[Normal[Series[Exp[(-1)^(p-1) (p-1)! m (x+h^p) u^p],{u,0,2p}]],u,2p]]===Expand[((p-1)! m)^2 (x+h^p)^2/2],{p,1,6}]
 |>;
checks

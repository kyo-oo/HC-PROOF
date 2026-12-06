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

(* Quadratic-conjugate higher-degree CRT factors, §7. *)
ClearAll[z,t,u,gp,gm,poly,comp,bez,pr,sc,ev,pm,sm];
gp=(z-t)^2-u; gm=(z+t)^2-u; poly=Expand[gp gm];
comp={{0,0,0,-Coefficient[poly,z,0]},
      {1,0,0,-Coefficient[poly,z,1]},
      {0,1,0,-Coefficient[poly,z,2]},
      {0,0,1,-Coefficient[poly,z,3]}};
bez=PolynomialExtendedGCD[gp,gm,z];
pr=Together[PolynomialRemainder[bez[[2,2]] gm,poly,z]];
sc=Together[(2pr-1)t];
ev[f_]:=Total[Table[Coefficient[f,z,k] MatrixPower[comp,k],{k,0,3}]];
pm=Map[Together,ev[pr],{2}]; sm=Map[Together,ev[sc],{2}];
<|"Resultant"->Factor[Resultant[gp,gm,z]],
  "ProjectorIdempotent"->(Map[Together,pm.pm-pm,{2}]===ConstantArray[0,{4,4}]),
  "DeckInvariance"->(Map[Together,(sm/.t->-t)-sm,{2}]===ConstantArray[0,{4,4}]),
  "ScalarSquare"->(Map[Together,sm.sm-t^2 IdentityMatrix[4],{2}]===ConstantArray[0,{4,4}]),
  "TraceZero"->(Together[Tr[sm]]===0),"S"->sm|>

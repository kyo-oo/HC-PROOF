(* Exact diagnostics; not proofs of geometric existence. *)
ClearAll[p,k,t,z,a,b,c,d,x,y,coef,moments,grid];
coef[p_,k_]:=(-1)^k Binomial[p+1,k+1];
moments[p_]:=And[Sum[coef[p,k],{k,0,p}]==1,
 And@@Table[Sum[coef[p,k] k^j,{k,0,p}]==(-1)^j,{j,1,p}]];
virtual[p_]:=Expand[
 Coefficient[Normal[Series[(1+a z+b z^2)/(1+c z+d z^2),{z,0,p}]],z,p]-
 Sum[coef[p,k] Coefficient[Expand[(1+a z+b z^2)(1+c z+d z^2)^k],z,p],{k,0,p}]];
grid[k_]:=Module[{p=Flatten[Table[x^i y^j,{i,0,k},{j,0,k}]],s=Tuples[Range[k],2],a},
 a=Flatten[Table[(#/.{x->u[[1]],y->u[[2]]})& /@ {p,D[p,x],D[p,y]},{u,s}],1];
 {k,Length[p],MatrixRank[a],Length[p]-MatrixRank[a]}];
<|"Moments"->Table[{p,moments[p]},{p,1,8}],
  "VirtualChernDifference"->Table[{p,virtual[p]},{p,1,8}],
  "GridJetRank"->Table[grid[k],{k,1,7}]|>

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

(* Diagonal and simultaneous source calibrations. *)
ClearAll[x,y,m,red2,red3,top2,top3];
red2[f_]:=PolynomialRemainder[PolynomialRemainder[Expand[f],x^2,x],y^2,y];
top2[f_]:=Coefficient[Coefficient[red2[f],x,1],y,1];
red3[f_]:=PolynomialRemainder[PolynomialRemainder[Expand[f],x^3,x],y^3,y];
top3[f_]:=Coefficient[Coefficient[red3[f],x,2],y,2];
alpha3=x^2-x y+y^2;
centers3={y^2,x^2,x^2+x y+y^2};
<|"SurfaceDiagonal"->{red2[(x+y)(x-y)],top2[(x-y)^2],
 Expand[top2[((2m-2)x+2m y)(2m x+(2m-2)y)]]},
 "SimultaneousThreeCenters"->{red3[(x+y)alpha3],top3[alpha3^2],
 top3[alpha3 #]&/@centers3,
 Det[Table[Coefficient[Coefficient[centers3[[i]],x,j],y,2-j],{i,1,3},{j,0,2}]],
 Expand[2m^2+(4m^2-6m+3)-3]}|>

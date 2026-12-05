(* Bounded exact test of explicit one-relation decomposition.
   The all-k statement is established by the symbolic proof in the md. *)
Clear[h,ex,k,pairs,balance,decomp];
pairs=Table[UnitVector[8,j]+UnitVector[8,j+4],{j,4}];
h=Join[pairs,{Join[ConstantArray[1,4],ConstantArray[0,4]],
              Join[ConstantArray[0,4],ConstantArray[1,4]]}];
balance[k_]:=SameQ@@(Take[k,4]-Drop[k,4]);
decomp[k_]:=Module[{d=Take[k,4]-Drop[k,4],u},
 u=First[d];
 Join[MapThread[Min,{Take[k,4],Drop[k,4]}],{Max[u,0],Max[-u,0]}].h];
ex=Select[Tuples[Range[0,2],8],balance];
{Length[ex],And@@(decomp[#]==#& /@ ex),h}
(* Exact result: {115, True, six generators}. *)

(* Full-symplectic surface squared, middle Hodge representation:
   Sym^4(C^2) plus det^2, dimension 5+1. Exact graph-span test. *)
Clear[rep,a,b,x,y];
rep[m_] := Module[{d=Det[m],sym},
 sym=Transpose[Table[
   Coefficient[Expand[(m[[1,1]] x+m[[1,2]] y)^(4-i)
        (m[[2,1]] x+m[[2,2]] y)^i],x,4-j] /. y->1,
   {i,0,4},{j,0,4}]];
 ArrayFlatten[{{sym,ConstantArray[0,{5,1}]},
   {ConstantArray[0,{1,5}],{{d^2}}}}]];
SeedRandom[250];
a=Table[Module[{m=RandomInteger[{-2,2},{2,2}]},
 While[Det[m]==0,m=RandomInteger[{-2,2},{2,2}]];m],{40}];
b=(Det[#]^4 Inverse[rep[#]]& /@ a);
z={1,0,2,0,1,1};
t=Total[Table[(Mod[j,7]-3)b[[j]],{j,Length[b]}]];
{MatrixRank[Flatten /@ b],MatrixRank[Transpose[(#.z& /@ b)]],
 Det[Transpose[Table[MatrixPower[t,j].z,{j,0,5}]]]}
(* {26, 6, -598226710063712357030407965445432181760}.
   z is a representative of a vector with nonzero projections on
   both block modules; the actual polarization projection property
   is proved separately, not inferred from this finite test. *)

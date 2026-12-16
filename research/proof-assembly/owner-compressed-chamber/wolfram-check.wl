(* Evaluated in Wolfram Language, 2026-12-14:
   {21, True, 144, True}. Exact finite address checks only. *)
Clear[comp, expand, old, jet];
comp[r_,d_]:=Table[Boole[Mod[j,r]==i],{i,0,r-1},{j,0,r d-1}];
expand[r_,d_]:=Transpose[comp[r,d]];
old[r_,d_]:=Table[Boole[i==d j],{i,0,r d-1},{j,0,r-1}];
jet[r_,k_]:=Nest[RotateRight[#]-#&,UnitVector[r,1],k];
pairs=Select[Flatten[Table[{p^b,p^e},{p,{2,3,5,7}},{b,0,3},{e,1,2}],2],
 #[[1]]<=49&&Times@@#<=100&];
results=Table[With[{r=q[[1]],d=q[[2]]},
 And[comp[r,d].expand[r,d]==d IdentityMatrix[r],
 Transpose[old[r,d]].old[r,d]==IdentityMatrix[r],
 MatrixRank[comp[r,d]]==r,
 And@@Table[comp[r,d].old[r,d].UnitVector[r,j+1]==UnitVector[r,1+Mod[d j,r]],
 {j,0,r-1}]]],{q,pairs}];
jets=Flatten[Table[Table[With[{w=jet[r,k]},Total[w]==0&&w[[k+1]]==1&&
 w==Table[If[i<=k,(-1)^(k-i) Binomial[k,i],0],{i,0,r-1}]],
 {k,1,r-1}],{r,{2,3,4,5,7,8,9,16,25,27,49}}]];
{Length[results],And@@results,Length[jets],And@@jets}

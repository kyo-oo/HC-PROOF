(* Exact graph span tests on explicit cohomology representations.
   No Hodge group theorem is inferred from a finite test. *)
Clear[minorRep,symRep,cmRep,matrices,rankOf];
minorRep[a_,p_] := Module[{is=Subsets[Range[Length[a]],{p}]},
 Table[Det[a[[i,j]]],{i,is},{j,is}]];
(* action A Q A^t on symmetric matrices; basis Eii, Eij+Eji *)
symRep[a_] := Module[{n=Length[a],ij,bs},
 ij=Select[Tuples[Range[n],2],#[[1]]<=#[[2]]&];
 bs=Table[If[i[[1]]==i[[2]],SparseArray[{i->1},{n,n}],
   SparseArray[{i->1,Reverse[i]->1},{n,n}]],{i,ij}];
 Transpose[Table[Extract[Normal[a.b.Transpose[a]],ij],{b,bs}]]];
cmRep[a_,p_] := KroneckerProduct[minorRep[a,p],minorRep[Conjugate[a],p]];
rankOf[ms_] := MatrixRank[Flatten /@ ms];
SeedRandom[4231];
matrices[n_,count_,cm_] := Table[Module[{a},
 a=RandomInteger[{-3,3},{n,n}]+If[cm,I RandomInteger[{-3,3},{n,n}],0];
 While[Det[a]==0,a=RandomInteger[{-3,3},{n,n}]+
   If[cm,I RandomInteger[{-3,3},{n,n}],0]];a],{count}];
{
 Table[With[{d=n(n+1)/2}, {n,d,rankOf[symRep /@ matrices[n,d^2+10,False]]}],
   {n,2,4}],
 Map[Function[np, With[{n=np[[1]],p=np[[2]]}, With[{d=Binomial[n,p]^2},
   {n,p,d,rankOf[(cmRep[#,p]& /@ matrices[n,d^2+10,True])] }]]],
   {{2,1},{3,1},{3,2}}]
}

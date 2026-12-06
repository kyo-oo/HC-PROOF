(* Exact pairing and reflection checks for finite orthogonal tensors.
   The all-rank formula is proved in the mathematical note. *)
Clear[calc];
calc[d_]:=Module[{q,perms,eps,pair,reflection},
 q=DiagonalMatrix[Table[If[i==d,-2,i+1],{i,d}]];
 perms=Permutations[Range[d]];
 eps=Signature /@ perms;
 pair=Total[Flatten[Table[eps[[i]] eps[[j]]
   Product[q[[perms[[i,k]],perms[[j,k]]]],{k,d}],
   {i,Length[perms]},{j,Length[perms]}]]];
 reflection=DiagonalMatrix[Join[{-1},ConstantArray[1,d-1]]];
 {d,pair,Factorial[d] Det[q],Det[reflection],
   Transpose[reflection].q.reflection==q,
   And@@Table[Signature[perms[[i]]] Det[reflection]==-eps[[i]],
      {i,Length[perms]}]}];
Table[calc[d],{d,2,5}]
(* {{2,-8,-8,-1,True,True},{3,-72,-72,-1,True,True},
    {4,-1152,-1152,-1,True,True},{5,-28800,-28800,-1,True,True}} *)

(* Independently compute invariant dimensions from all infinitesimal
   rotations, and then impose a single orthogonal reflection. *)
Clear[inv];
inv[d_,k_]:=Module[{tuples,idx,pairs,mat,rows,reflection},
 tuples=Tuples[Range[d],k];idx=AssociationThread[tuples->Range[Length[tuples]]];
 pairs=Subsets[Range[d],{2}];
 mat[{a_,b_}]:=SparseArray[Normal@Merge[Flatten[Table[
 If[tuples[[j,i]]==a,{({idx[ReplacePart[tuples[[j]],i->b]],j})->1},
 If[tuples[[j,i]]==b,{({idx[ReplacePart[tuples[[j]],i->a]],j})->-1},{}]],
 {j,Length[tuples]},{i,k}]],Total],{Length[tuples],Length[tuples]}];
 rows=Join@@(mat /@ pairs);
 reflection=DiagonalMatrix[(-1)^Count[#,1]& /@tuples]-IdentityMatrix[Length[tuples]];
 {d,k,Length[tuples]-MatrixRank[rows],
      Length[tuples]-MatrixRank[Join[rows,reflection]]}];
{inv[3,2],inv[3,3],inv[3,4],inv[4,4]}
(* dimension SO, dimension O: {{3,2,1,1},{3,3,1,0},{3,4,3,3},{4,4,4,3}} *)

(* Exact triangular incidence threshold; do not enumerate partitions
   at huge n, the minimum sum of distinct positive sizes is symbolic. *)
MaxDistinct[n_]:=Floor[(Sqrt[8 n+1]-1)/2];
Table[{d,d(d+1)/2-1,MaxDistinct[d(d+1)/2-1],
  MaxDistinct[d(d+1)/2]},{d,{2,3,4,5,10,21}}]

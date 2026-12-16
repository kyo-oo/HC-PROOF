(* Exact finite-field action. g=symplectic half-rank, d=primitive rank.
   These are arithmetic fixtures, not realized complex hyperplanes. *)
verify[q_,g_,d_]:=Module[{j,vs,ts,ms,pts,perms,ord,expected,n},
 n=2g+d;
 j=ArrayFlatten[{{ConstantArray[0,{g,g}],IdentityMatrix[g]},
                 {-IdentityMatrix[g],ConstantArray[0,{g,g}]}}];
 vs=Join[IdentityMatrix[2g],{UnitVector[2g,1]+UnitVector[2g,2],
  UnitVector[2g,g+1]+If[g==1,-UnitVector[2g,1],UnitVector[2g,g+2]]}];
 ts=Join[Table[Join[ConstantArray[0,d],vs[[i]]],{i,2g}],
         Table[Join[UnitVector[d,i],vs[[2g+i]]],{i,d}]];
 ms=(IdentityMatrix[n]+Outer[Times,#,Join[ConstantArray[0,d],j.Take[#,-2g]]])&/@ts;
 pts=Tuples[Range[0,q-1],n];
 perms=Table[PermutationCycles[(FromDigits[Mod[mat.#,q],q]+1)&/@pts],{mat,ms}];
 ord=GroupOrder[PermutationGroup[perms]];
 expected=q^(2g*d+g^2) Product[q^(2i)-1,{i,g}];
 {q,g,d,MatrixRank[ts,Modulus->q],ord,expected,ord==expected}];
{verify[3,1,2],verify[5,1,2],verify[3,2,2]}
(* {{3,1,2,4,1944,1944,True}, {5,1,2,4,75000,75000,True},
    {3,2,2,6,340122240,340122240,True}} *)

(* Exact rational all-endpoint path test on the g=2,d=2 fixture. *)
j={{0,0,1,0},{0,0,0,1},{-1,0,0,0},{0,-1,0,0}};
vs=Join[IdentityMatrix[4],{{1,1,0,0},{0,0,1,1}}];
ts=Join[Table[Join[{0,0},vs[[i]]],{i,4}],
 {Join[{1,0},vs[[5]]],Join[{0,1},vs[[6]]]}];
forms=Join[{0,0},j.#]&/@vs;
ns=MapThread[Outer[Times,#1,#2]&,{ts,forms}];
edges=Select[Subsets[Range[6],{2}],forms[[#[[1]]]].ts[[#[[2]]]]!=0&];
gr=Graph[Range[6],UndirectedEdge@@@edges];
paths=Flatten[Table[{FindShortestPath[gr,i,k]},{i,6},{k,6}],2];
checks=Table[With[{coeff=Times@@Table[forms[[path[[a]]]].ts[[path[[a+1]]]],
 {a,1,Length[path]-1}]},Dot@@ns[[path]]==coeff Outer[Times,ts[[First[path]]],forms[[Last[path]]]]],{path,paths}];
{Length[paths],And@@checks,MatrixRank[Flatten/@ns],
 MatrixRank[Flatten/@Flatten[Table[{Outer[Times,ts[[i]],forms[[k]]]},{i,6},{k,6}],2]],GraphDiameter[gr]}
(* {36, True, 6, 24, 3} *)

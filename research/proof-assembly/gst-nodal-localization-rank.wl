(* Modular circuit arithmetic, not simultaneous algebraic localization. *)
test[q_,d_,t_]:=Module[{k=d(t-1),s=d t,v,b,n,rel,dist,counts},
 v=KroneckerProduct[IdentityMatrix[d],Join[IdentityMatrix[t-1],ConstantArray[1,{t-1,1}],2]];
 b=KroneckerProduct[IdentityMatrix[d],{Join[ConstantArray[0,t-1],{1}]}];
 n=NullSpace[v,Modulus->q]; rel=Mod[b.Transpose[n],q];
 dist=Min[(Count[Mod[#.n,q],_?(#!=0&)])&/@Rest[Tuples[Range[0,q-1],d]]];
 counts=Count[Table[MatrixRank[Join[v,{a.b}],Modulus->q]==k,
                    {a,Tuples[Range[0,q-1],d]}],True];
 {q,d,t,MatrixRank[v,Modulus->q],MatrixRank[Join[v,b],Modulus->q],
  MatrixRank[rel,Modulus->q],dist,counts}];
{test[3,2,3],test[5,3,4],test[7,2,6],test[3,4,5]}
(* {q,d,t,boundaryRank,liftedRank,defectRank,minSupport,solubleTargets}
   {{3,2,3,4,6,2,3,1},{5,3,4,9,12,3,4,1},
    {7,2,6,10,12,2,6,1},{3,4,5,16,20,4,5,1}} *)

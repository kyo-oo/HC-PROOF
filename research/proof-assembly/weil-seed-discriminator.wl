ClearAll[t,a,b,c,s,k];
t={{25,0,0},{0,0,-625},{0,1,-14}};
s={a,b,c};
k=Transpose[{s,t.s,t.t.s}];
Print[Factor[Det[k]]];
Print[Table[MatrixRank[Transpose[Table[MatrixPower[t,n].v,{n,0,2}]]],
 {v,{{1,0,0},{0,1,0},{1,1,0}}}]];
Graph[{1->1,2->3,3->2,3->3},
 VertexLabels->{1->"ambient",2->"exceptional e",3->"exceptional Te"}]

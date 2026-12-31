(* Signed swap repair on the product chart *)
Print[n={{0,0,0,0},{1,0,0,0},{0,1,0,0},{0,1,0,0}}; s={{0,1,0,0},{1,0,0,0},{0,0,0,1},{0,0,1,0}};q=DiagonalMatrix[{0,0,1,1}];u=(IdentityMatrix[4]-s).q;w=n+u;orbit=Transpose[NestList[w.#&,{1,0,1,-1},3]]; {n.u,u.n,u.u==2u,orbit,Det[orbit],Inverse[orbit].{a,b,c,d}}];
(* Out[1]= {{{0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}}, {{0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}}, True, {{1, 0, 0, 0}, {0, 1, 0, 0}, {1, 2, 5, 8}, {-1, -2, -3, -8}}, -16, {a, b, c/2 + d/2, -1/8*a - b/4 - (3*c)/16 - (5*d)/16}} *)

check[r_]:=Module[{slots=Rest[Subsets[Range[r]]],m,delta,graphSum,edges,word,orbit,transitions},
m=Length[slots];
delta=Transpose[Table[Table[If[SubsetQ[b,c],(-1)^(Length[b]-Length[c]),0],{c,slots}],{b,slots}]];
graphSum[a_,b_]:=Module[{read=AssociationThread[b,PadRight[a,Length[b],a]]},
Transpose[Table[Total[Table[With[{moving=Select[d,MemberQ[s,read[#]]&]},
(-1)^(Length[b]-Length[d]) (Boole[#===moving]& /@ slots)],{d,Subsets[b]}]],{s,slots}]]];
edges=MapThread[graphSum,{Most[slots],Rest[slots]}];word=Total[edges];
orbit=Transpose[NestList[word.#&,UnitVector[m,1],m-1]];
transitions=And@@Table[edges[[i]].delta===Transpose[Table[If[j==i,delta[[All,i+1]],ConstantArray[0,m]],{j,m}]],{i,m-1}];
{r,m,transitions,orbit===delta,MatrixRank[orbit],MatrixPower[word,m]===ConstantArray[0,{m,m}],Det[orbit]}];
Print[Table[check[r],{r,2,5}]];
(* Out[1]= {{2, 3, True, True, 3, True, 1}, {3, 7, True, True, 7, True, 1}, {4, 15, True, True, 15, True, 1}, {5, 31, True, True, 31, True, 1}} *)

whole[r_]:=Module[{slots=Rest[Subsets[Range[r]]],tuples=Tuples[Range[0,r],r],m,reset,edge,transitions,action,dim},
m=Length[slots];dim=Length[tuples];
reset[x_,b_,a_,d_]:=With[{rd=AssociationThread[b,PadRight[a,Length[b],a]]},Table[If[MemberQ[d,i],x[[rd[i]]],0],{i,r}]];
edge[a_,b_]:=Transpose[Table[Total[Table[(-1)^(Length[b]-Length[d]) UnitVector[dim,1+FromDigits[reset[x,b,a,d],r+1]],{d,Subsets[b]}]],{x,tuples}]];
transitions=MapThread[edge,{Most[slots],Rest[slots]}]; action=Total[transitions];
{r,dim,m,Table[MatrixRank[MatrixPower[action,i]],{i,1,m}],And@@Flatten[Table[If[i==j+1,True,transitions[[i]].transitions[[j]]===ConstantArray[0,{dim,dim}]],{i,m-1},{j,m-1}]]}];
Print[Table[whole[r],{r,2,3}]];
(* Out[1]= {{2, 9, 3, {4, 2, 0}, True}, {3, 64, 7, {36, 27, 18, 9, 6, 3, 0}, True}} *)

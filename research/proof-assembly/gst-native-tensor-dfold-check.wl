(* Exact finite evidence, not a theorem about algebraic cycles. *)
values = <|"111" -> 1, "112" -> 2, "113" -> 0, "122" -> -2,
 "123" -> 1, "133" -> 1, "222" -> 0, "223" -> 1, "233" -> -2,
 "333" -> -1|>;
t = Table[values[StringJoin[ToString /@ Sort[{i,j,k}]]],
 {i,3},{j,3},{k,3}];
a = Table[Sum[t[[i,j,k]] t[[l,j,k]],{j,3},{k,3}],{i,3},{l,3}];
v = Table[Sum[t[[i,j,k]] a[[j,k]],{j,3},{k,3}],{i,3}];
orbit = Transpose[{v,a.v,a.a.v}];
addresses = {{1,1,0},{0,1,1},{1,1,1}};
checks = {
 Table[Sum[t[[i,j,j]],{j,3}],{i,3}] == {0,0,0},
 a == {{16,-6,-3},{-6,20,-4},{-3,-4,14}},
 v == {-42,14,4},
 Det[orbit] == 14866200,
 MatrixRank[addresses,Modulus->2] == 3,
 Mod[addresses[[2]]+addresses[[3]],2] == {1,0,0},
 Mod[Total[addresses],2] == {0,1,0},
 Mod[addresses[[1]]+addresses[[3]],2] == {0,0,1},
 Length[DeleteDuplicates[Flatten[Table[(2+I)^i (2-I)^j,{i,0,4},{j,0,4}]]]]==25,
 GCD[2,3]==1
};
Print[{checks, a, v, orbit, Det[orbit]}];
If[!And@@checks,Exit[1]];

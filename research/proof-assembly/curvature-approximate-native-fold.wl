(* Exact finite checks of the GST normalized curvature recurrence.
   No underlying algebraic variety or native correspondence is inferred. *)
Table[Module[{k,b,d,seed,z,err},
 k=Table[If[i==j+1,1,If[i==j-1,-1,0]],{i,n},{j,n}];
 d=1/(2 n 4^(n-1));
 b=k+d ConstantArray[1/n,{n,n}];
 seed=UnitVector[n,1];
 z=NestList[{#[[2]],b.#[[2]]+#[[1]]}&,{ConstantArray[0,n],seed},n-1][[All,2]];
 err=Max[Abs[Flatten[Transpose[z]-IdentityMatrix[n]]]];
 {n,d,err<1/n,MatrixRank[Transpose[z]],err}
],{n,2,8}]

(* Original unit-gap curvature law with arbitrary integral carry errors.
   The output tests the arithmetic on information-space coordinates;
   it is not an original-X geometric realization. *)
SeedRandom[20261208];
Table[
 Module[{c,t,seed,states,f,err},
  c=Table[If[i==j+1,1,If[i==j-1,-1,0]],{i,n},{j,n}];
  t=10 c+3 RandomInteger[{-10,10},{n,n}];
  seed=UnitVector[n,1]+3 RandomInteger[{-20,20},n];
  states=NestList[{#[[2]],t.#[[2]]+#[[1]]}&,{ConstantArray[0,n],seed},n-1];
  f=Transpose[states[[All,2]]];
  err=f-IdentityMatrix[n];
  {n, Mod[Det[f],3], Mod[err,3]==ConstantArray[0,{n,n}],
   IntegerLength[Max[Abs[Flatten[err]]]]}],
 {n,{1,2,3,4,8,14,24,32}}]

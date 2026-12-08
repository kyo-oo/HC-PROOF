(* Independent exact rational D-fold wave calculation. *)
Module[{b,t,r0,r1,r2,r3,a,s,extract},
  b=Table[Outer[Times,UnitVector[3,i],UnitVector[3,i]],{i,3}];
  t={IdentityMatrix[3],{{1,0,0},{2,1,0},{0,0,1}},{{1,0,0},{0,1,0},{1,3,1}}};
  r0=ConstantArray[0,{3,3}];
  r1=b[[1]];
  r2=t[[2]].r1+b[[2]];
  r3=t[[3]].r2+r1+b[[3]];
  a={7,-5,11};
  s=LinearSolve[r3,a];
  extract=r3.s-t[[3]].r2.s-r1.s;
  If[!(MatrixRank/@b=={1,1,1}&&Det[r3]==2&&r3.s==a&&extract==b[[3]].s),
    Abort[]];
  <|"BirthRanks"->(MatrixRank/@b),"Response"->r3,"Determinant"->Det[r3],
    "Mod3Det"->Mod[Det[r3],3],"Packet"->s,"Return"->r3.s,
    "Extraction"->extract,"ExpectedBirth"->b[[3]].s|>
]

(* Unbounded family of finite rank-one pulse schedules. *)
Module[{n=64,w,a,s,result},
  w=Table[Fibonacci[n-i+1],{i,n}];
  a=Table[(-1)^i(2 i+1),{i,n}];
  s=a/w;
  result=w*s;
  If[!(And@@(#>0& /@w))||result!=a,Abort[]];
  <|"Dimensions"->n,"TerminalRank"->Count[w,Except[0]],
    "ExactPacketReturn"->(result==a),
    "ZeroMod3WeightsBeforeNormalization"->Count[Mod[w,3],0],
    "LargestWeight"->Max[w]|>
]

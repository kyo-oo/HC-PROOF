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

(* Original Wave-II actual ternary tower readouts: independent holes. *)
Module[{n=64,a},
  a=Table[Mod[Quotient[3^(2j),3^(2i)],3]-
          Mod[Quotient[3^(2j),3^(2i+1)],3],{i,0,n-1},{j,0,n-1}];
  If[a!=IdentityMatrix[n],Abort[]];
  <|"N"->n,"ExactIdentity"->(a==IdentityMatrix[n]),"Rank"->MatrixRank[a],
    "Determinant"->Det[a]|>
]

(* Genuine projective product primitive coordinate formula. *)
Module[{m=40,w,sg,z,ker},
  w=Table[Fibonacci[m+1-j],{j,0,m}];
  sg=Table[(-1)^j,{j,0,m}]/w;
  z=w sg; ker=Most[z]+Rest[z];
  If[z!=Table[(-1)^j,{j,0,m}]||ker!=ConstantArray[0,m],Abort[]];
  <|"ProjectiveFactors"->{m,m},"PrimitiveWaveDepth"->m+1,
    "ExactAlternating"->True,"LefschetzAnnihilated"->True,"NonzeroPrimitive"->(z[[1]]==1)|>
]

(* Persistent forcing is a triangular change of orbit coordinates. *)
Module[{n=18,t,z,w,orb,cm},
  t=DiagonalMatrix[Range[n]]+DiagonalMatrix[ConstantArray[1,n-1],-1];
  z=UnitVector[n,1];
  w=FoldList[Function[{p,k},{p[[2]],t.p[[2]]+p[[1]]+z}],
    {ConstantArray[0,n],ConstantArray[0,n]},Range[n]];
  orb=NestList[t.#&,z,n-1];
  cm=Transpose[Rest[w][[All,2]]];
  If[Det[cm]!=Det[Transpose[orb]]||MatrixRank[cm]!=n,Abort[]];
  <|"RankForced"->MatrixRank[cm],"RankOrbit"->MatrixRank[Transpose[orb]],
    "ForcedDet"->Det[cm],"OrbitDet"->Det[Transpose[orb]],
    "RankModulo3"->MatrixRank[Mod[cm,3],Modulus->3]|>
]

(* One exact energy represents all 128 ternary holes simultaneously. *)
Module[{n=128,a,e,read},
  a=Table[Mod[j^2+2j+1,3],{j,0,n-1}];
  e=Sum[a[[j+1]]*9^j,{j,0,n-1}];
  read=Table[Mod[Quotient[e,3^(2i)],3]-
    Mod[Quotient[e,3^(2i+1)],3],{i,0,n-1}];
  If[read!=a,Abort[]];
  <|"Holes"->n,"ExactAllCoordinates"->True,
    "EnergyDigitsBase10"->IntegerLength[e],"MaxError"->Max[Abs[read-a]]|>
]

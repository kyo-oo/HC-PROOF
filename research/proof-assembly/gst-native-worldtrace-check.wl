(* Native arithmetic check, not an original-X geometric source. *)
Module[{e={{2,-3,5},{4,0,-7},{1,5,2}},f,a={11,-19,25},s={},r,
        acc={0,0,0},p=1,z,k},
 f=IdentityMatrix[3]+3 e;
 r=a;
 Do[z=Mod[r,3];
    acc=acc+p z;
    r=(r-f.z)/3;
    p=3 p;
    AppendTo[s,{k,acc,f.acc-a,Mod[f.acc-a,p]}],
    {k,1,7}];
 <|"determinant"->Det[f],"det mod 3"->Mod[Det[f],3],
   "exact native weights"->LinearSolve[f,a],
   "actual exact return"->(f.LinearSolve[f,a]==a),
   "all seven residue checks"->And@@Map[Last[#]=={0,0,0}&,s],
   "successive carry data"->s|>
]

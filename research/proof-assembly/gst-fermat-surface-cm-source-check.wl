(* Exact independent Hodge-profile checks, and monomial substitutions. *)
Module[{pairs,profiles,transform,fibration,T,u},
 pairs={{35,{1,8,28,33},{9,17,20,24}},
 {44,{1,22,24,41},{7,11,31,39}},
 {52,{2,3,7,40},{1,5,9,37}},
 {102,{3,11,34,54},{1,7,13,81}},
 {110,{1,23,93,103},{1,4,107,108}},
 {114,{2,11,42,59},{1,13,14,86}},
 {204,{11,23,31,139},{5,29,61,109}}};
 profiles=Table[With[{d=row[[1]],t=row[[2]],s=row[[3]]},
  With[{u=Select[Range[d-1],CoprimeQ[#,d]&]},
   With[{f=Table[Total[Mod[v t,d]]/d-2,{v,u}],
         g=Table[Total[Mod[v s,d]]/d-2,{v,u}]},
    {d,f===g,Count[f,-1],Count[f,0],Count[f,1],
      And@@Table[Total[Mod[v Join[t,d-s],d]]==4d,{v,u}]}]]],{row,pairs}];
 transform=Expand[(-T^23 u)^3-T^24(-T^23 u)-T^47-
                     T^46*T*(u-1-T^22*u^3)]===0;
 fibration=Expand[u^8*T^31*u^-5*(u-1-T^11*u^-2)-
                      T^31*(u^4-u^3-T^11*u)]===0;
 {profiles,transform,fibration}
]

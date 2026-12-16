(* Arithmetic checks only; not a verification of algebraic source existence. *)
Module[{h,d,a,b,k,r,normal,ample,ret,ranks,n},
  normal=Expand[d-(-d+a h)-(2 d+b h)];
  ample=Expand[k h-2(-d+a h)-(2 d+b h)];
  ret=FullSimplify[(-1/(2r))(-2r),r>0];
  ranks=Table[MatrixRank[Table[
       Boole[i==Mod[j,n,1]]-Boole[i==Mod[j+1,n,1]],{i,n},{j,n}]],{n,2,20}];
  {normal,ample,ret,ranks,And@@Table[ranks[[n-1]]==n-1,{n,2,20}]}
]

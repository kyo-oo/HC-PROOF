(* k=corank, a=half quotient dimension, l=a+k=plane dimension. *)
rows=Flatten[Table[{a,k,
 Coefficient[Normal[Series[(1+x)^(a+1)/(1+2x),{x,0,a+k}]],x,a+k],
 (-1)^(a+k) 2^(k-1),
 Det[{{1,(-1)^(a+k) 2^(k-1)},{1,-(-1)^(a+k) 2^(k-1)}}]},
 {a,0,6},{k,1,6}],1];
{Length[rows],And@@((#[[3]]==#[[4]]&&#[[5]]!=0)&/@rows)}
(* {42, True} *)

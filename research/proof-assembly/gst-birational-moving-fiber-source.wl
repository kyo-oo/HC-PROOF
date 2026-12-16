(* A rank-four, p=2 cofactor fixture. *)
m={{1,0,2,3,5},{0,1,-1,4,2},{2,1,1,0,3},{1,-2,3,1,4}};
k=Table[(-1)^(j+1) Det[m[[All,Delete[Range[5],j]]]],{j,5}];
{MatrixRank[m],k,m.k,Take[k,-3],m[[All,3;;5]].Take[k,-3]+m[[All,1;;2]].Take[k,2]}

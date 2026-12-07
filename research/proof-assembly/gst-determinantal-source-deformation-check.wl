(* Checks only the exact finite Koszul bounds and explicit family period.
   See the accompanying mathematical note for all geometric arguments. *)
Module[{rangeOK,rows},
 rangeOK=And@@Flatten@Table[
   With[{n=2p,r=a+p-1},
    And[
      And@@Table[If[a==1||j>=a+1,n+a-1-(j-2)>=p+2,True],{j,2,r}],
      And@@Table[If[a==1,True,Which[
        j==1,n>=p+1,j==a,n+a-2-(j-1)>=p+1,
        j>a,n+a-1-(j-1)>=p+1,True,True]],{j,1,r}]
    ]],{p,2,100},{a,1,100}];
 rows=Table[With[{r=2^(p-1)},
   {p,r,FactorialPower[r,p]/2^(p-1),-36 FactorialPower[r,p]/2^(p-1)}],
   {p,2,9}];
 {rangeOK,rows}
]

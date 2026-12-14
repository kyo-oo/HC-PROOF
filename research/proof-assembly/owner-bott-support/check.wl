(* Exact finite tests, separate from geometry. *)
cases = Flatten[Table[{l,c,v},{l,{2,3,5,7}},{c,1,4},{v,0,2}],2];
results = Map[Function[a, Module[{l,c,v,t,s,ex,R,B,d},
  {l,c,v}=a;
  t=Table[Mod[j,3],{j,c}]; s=Table[Mod[j+1,2],{j,c}];
  ex=t+s+v;
  R=Table[If[j<i,0,If[j==i,1,(-1)^(i+j) Binomial[c+i+j,i]]],{i,c},{j,c}];
  B=Table[l^ex[[j]] (l+1)(1+l*j) R[[i,j]]+
      l^(ex[[j]]+1)(i^2-j),{i,c},{j,c}];
  d=Det[B];
  Divisible[d,l^Total[ex]]&&!Divisible[d,l^(Total[ex]+1)]
]],cases];
jet = Flatten[Table[Module[{J=Table[
    If[a<=n-k,(-1)^(n-k-a) Binomial[n-k,a],0],
    {a,0,n},{k,0,c-1}]},
  And@@Thread[Mod[Total[J],l^nu]==ConstantArray[0,c]]&&
  Mod[Det[J[[Range[n+1,n-c+2,-1],All]]],l^nu]==1
],{l,{2,3,5,7}},{nu,1,3},{n,1,8},{c,1,n}]];
{Length[results],Count[results,True],Length[jet],Count[jet,True]}
(* Actual Wolfram kernel result: {48, 48, 432, 432}.
   Connector returned harmless global-symbol warning messages alongside
   the evaluated exact result. *)

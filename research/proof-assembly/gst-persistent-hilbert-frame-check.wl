(* Exact rational linear algebra, not evidence of geometric source existence. *)
SeedRandom[193];
Table[
 Module[{d=r+2,v,g,l,j,t,z,orb,w},
  v=RandomInteger[{-8,8},{d,r}];
  While[MatrixRank[v]<r,v=RandomInteger[{-8,8},{d,r}]];
  g=Transpose[v].v; l=Inverse[g].Transpose[v];
  j=Table[Boole[i==k+1],{i,r},{k,r}]; t=v.j.l;
  z=v[[All,1]]; orb=NestList[t.#&,z,r];
  w=NestList[{#[[2]],t.#[[2]]+#[[1]]+z}&,{ConstantArray[0,d],z},r-1][[All,2]];
  {r,MatrixRank[Transpose[orb]],MatrixRank[Transpose[w]],
   orb[[1;;r]]==Transpose[v],Last[orb]==ConstantArray[0,d],t.v==v.j}
 ],{r,1,12}]
(* Wolfram returned for every r=1,...,12: {r,r,r,True,True,True}. *)

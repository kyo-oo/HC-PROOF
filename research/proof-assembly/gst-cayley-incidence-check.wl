(* Exact integer rank check for section 6 of the Cayley incidence theorem.
   p=1..8, c=2..8. Matrix columns are actual ambient product
   cycle intersections with a bidegree (3,1) hypersurface. *)
results=Flatten[Table[
  Module[{N=2 p+c,r,q,rows,ts,base,top,sm},
    r=N+1;q=p+N;rows=Range[p,N];ts=Range[p,N-1];
    base=Table[KroneckerDelta[j,t]+3 KroneckerDelta[j,t+1],
      {j,rows},{t,ts}];
    top=Table[KroneckerDelta[j,N],{j,rows}];
    sm=Table[KroneckerDelta[j,s-1]+3 KroneckerDelta[j,s],
      {j,rows},{s,Range[p+1,N]}];
    {p,c,MatrixRank[base]==p+c,
      MatrixRank[Join[base,Transpose[{top}],2]]==p+c+1,base==sm}
  ],{p,1,8},{c,2,8}],1];
{Length[results],Count[results,{_,_,True,True,True}],
 Select[results,Not[And@@Take[#,-3]]&]}
(* Kernel output: {56,56,{}}. Finite receipt only. *)

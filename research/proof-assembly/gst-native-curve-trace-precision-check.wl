Module[{v,rows,t},
 v[n_Integer]:=IntegerExponent[Abs[n],3];
 t=6^2(21-1/6);
 rows=Flatten[Table[With[{k=v[a]+v[e]+v[q]},
   {a,e,q,k,Divisible[a e q,3^k],Not[Divisible[a e q,3^(k+1)]]}],
   {a,1,12},{e,1,16},{q,{1,3,9,27,125,750,-750}}],2];
 {t,v[t],Mod[4*9*(-t),3^4],Length[rows],
  And@@(And[#[[5]],#[[6]]]&/@rows)}]
(* Exact Wolfram result: {750, 1, 54, 1344, True}.
   The first charge is the square of the scaled Fermat plane primitive
   class 6[P]-h^2; that class is algebraic, not a hypothetical residual.
   This checks only integer valuations and the finite precision formula. *)

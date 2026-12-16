(* Exact ring tests for every listed pair (n,p). Columns:
   n, p, singular dimension n-2p, h alpha mod relations,
   alpha-period on the fiber Z, degree of singular locus for k=3. *)
Table[
 Module[{al=Sum[(-1)^j a^j b^(n-p-j),{j,0,p}],
         rel={a^(p+1),b^(n-p+1)}},
  {n,p,n-2p,
   Last[PolynomialReduce[Expand[(a+b) al],rel,{a,b}]],
   Coefficient[Coefficient[Expand[a^p al],a,p],b,n-p],
   3^p}],
 {n,4,9},{p,2,Floor[n/2]}]

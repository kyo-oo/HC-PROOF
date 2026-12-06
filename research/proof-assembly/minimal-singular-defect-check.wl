(* Columns n, p, m, required singular dimension, strict-transform curve degree *)
{
 Simplify[Solve[2 c == 2 p m h,m],p h!=0],
 Table[{n,p,m,n-2 p,m*m^(p-1)-2*m^p},{n,4,9},{p,2,Floor[n/2]},{m,2,4}],
 FullSimplify[m*m^(p-1)-2*m^p, m>0]
}

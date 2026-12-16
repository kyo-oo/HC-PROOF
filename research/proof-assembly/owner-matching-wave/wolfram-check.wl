(* Exact independent count check, using the owner's formula (9). *)
Table[{m,r,CatalanNumber[m]+(1+r)^m-1,
  Sum[Binomial[m,t]r^t CatalanNumber[m-t],{t,0,m}],
  Coefficient[(1+(2+r)x+x^2)^m,x,m]-Coefficient[(1+(2+r)x+x^2)^m,x,m-1]},
  {r,1,2},{m,1,8}]
(* Independent quotient primitive count, Section 3 of quotient-return.md. *)
Table[With[{pol=Sum[(1+(2+r)x^(m/GCD[m,a])+x^(2m/GCD[m,a]))^GCD[m,a],{a,0,m-1}]/m},
  {2m,r,Coefficient[pol,x,m]-Coefficient[pol,x,m-1]}],{r,1,2},{m,2,9}]

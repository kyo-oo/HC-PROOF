{
 Table[{p, 2*(p+1), 2*p+1, 3*p}, {p,2,12}],
 Table[{p,m,2*m^p-1},{p,2,6},{m,2,5}],
 Expand[(lam z+q h)^2] /. h*z->0,
 Table[Expand[InterpolatingPolynomial[
   Table[{m,2*m^p-1},{m,2,p+2}],x]]==2*x^p-1,{p,2,10}]
}

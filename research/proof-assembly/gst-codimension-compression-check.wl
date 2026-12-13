Module[{cases, a, b, h, alpha, red},
 cases=Flatten[Table[{c,k,SeriesCoefficient[1/(1+k t),{t,0,c-1}],
     Mod[(-k)^(c-1),3]},{c,2,18},{k,{1,4,7}}],1];
 red[f_]:=PolynomialRemainder[PolynomialRemainder[Expand[f],a^3,a],b^3,b];
 h=a+b; alpha=a^2-a b+b^2;
 {And@@(#[[3]]==(-#[[2]])^(#[[1]]-1)&/@cases),Length[cases],
  Union[cases[[All,4]]],red[h alpha],
  Coefficient[Coefficient[red[alpha a^2],a,2],b,2],
  Coefficient[Coefficient[red[alpha^2],a,2],b,2]}]
(* Executed in Wolfram: {True, 51, {1, 2}, 0, 1, 3} *)

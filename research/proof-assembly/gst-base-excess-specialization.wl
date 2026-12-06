(* Exact arithmetic receipts: geometry is established in the note. *)
Clear[a,b,x0,x1,x2,t];
red[f_,p_] := PolynomialRemainder[PolynomialRemainder[Expand[f],a^(p+1),a],b^(p+1),b];
integral[f_,p_] := Coefficient[Coefficient[red[f,p],a,p],b,p];
mat={{x0+t x2,x1,0},{0,x0+2t x2,x1},{x1,0,x0+3t x2}};
Print["fourfold determinant: ",Expand[Det[mat]]];
Print["rank certificate: ",Det[mat[[{1,2},{2,3}]]]];
checks=Table[
  Module[{h=a+b,alpha=Sum[(-1)^j a^j b^(p-j),{j,0,p}],f},
    f=h^p-a^p;
    {p,red[h alpha,p],integral[alpha^2,p],integral[alpha h^p,p],
     integral[alpha f,p],integral[h^p f,p],integral[h^(2p),p],
     Det[Table[If[j==p+1,t,1]*i^(j-1),{i,1,p+1},{j,1,p+1}]]}
  ],{p,1,8}];
Print[checks];
Print["signed trace cancellation versus Gram: ",{Total[{1,-1}],{1,-1}.{1,-1}}];

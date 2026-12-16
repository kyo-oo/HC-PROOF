Clear[t,r,p,polys,rank];
polys[r_]:={(1+t)^(5+r),(1+t)^(1+r)(1-t^2)^2,(1+t)^(2+r)(1+t^3)};
rank[r_,p_]:= (With[{v=Coefficient[#,t,p]& /@ (Expand /@ polys[r])},v[[1]]^2+3 v[[2]]^2+2 v[[3]]^2])/6;
Table[{5+r,Table[rank[r,p],{p,0,5+r}]},{r,0,6}]

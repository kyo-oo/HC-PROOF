(* Complex Hodge-number upper bounds, not rational Tate ranks. *)
Table[{p,d,Coefficient[Expand[Sum[t^j,{j,0,d-2}]^(2p)],t,p(d-2)]},{p,2,5},{d,2,6}]
(* Fermat linear-plane self-intersection coefficient. *)
Table[{p,a,SeriesCoefficient[(1+h)^p/(1+a h),{h,0,p-1}],(1-(1-a)^p)/a},{p,2,6},{a,3,7}]

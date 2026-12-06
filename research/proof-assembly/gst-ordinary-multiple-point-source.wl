(* Complex Hodge-number upper bounds, not rational Tate ranks. *)
Table[{p,d,Coefficient[Expand[Sum[t^j,{j,0,d-2}]^(2p)],t,p(d-2)]},{p,2,5},{d,2,6}]

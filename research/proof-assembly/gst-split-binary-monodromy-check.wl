(* Independent exact coefficient computation, not proof of geometry. *)
Table[{d,Table[If[MemberQ[{3,4,6},d],Coefficient[Expand[((d-1)t+(d-2)(t^2+1))^(p+1)],t,p+1],(d-1)^(p+1)],{p,2,5}]},{d,2,10}]

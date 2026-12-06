(* Exact example of the norm-one spanning theorem. *)
u=FullSimplify[(1+I Sqrt[2])/(1-I Sqrt[2])];
q={1,I,u,ComplexExpand[I u]};
m={{1,0,-1/3,0},{0,0,0,-2/3},{0,1,0,-1/3},{0,0,2/3,0}};
{FullSimplify[q Conjugate[q]],Det[m],MatrixRank[m]}

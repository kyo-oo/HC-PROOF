(* Independent exact rational checks. These do not check schemes. *)
With[
 {path=Table[
   With[{a=Table[KroneckerDelta[i,j]-KroneckerDelta[i,j+1],{i,m},{j,m-1}],
          p=Table[Boole[j<=i],{i,m-1},{j,m}]},
     {m,MatrixRank[a],p.a==IdentityMatrix[m-1],
      ConstantArray[1,m].a==ConstantArray[0,m-1]}],{m,2,16}],
  ranks={MatrixRank[{{1,0,0},{0,1,0}}],
         MatrixRank[{{1,0,0},{0,1,0},{0,0,1}}],
         MatrixRank[{{1,0,0}}],MatrixRank[{{1,0,0},{0,1,0}}]}},
 {path,ranks,Expand[((1+t)^2+m t)-((1+t)^2+t)-(m-1)t]}]
(* Wolfram kernel: m=2..16 ranks m-1, all inverse and zero-sum
   tests True; rank list {2,3,1,2}; polynomial remainder 0. *)
Table[Det[Table[2 KroneckerDelta[i,j]-KroneckerDelta[i,j+1]-
 KroneckerDelta[i+1,j],{i,n},{j,n}]],{n,1,12}]
(* {2,3,4,5,6,7,8,9,10,11,12,13} from Wolfram. *)

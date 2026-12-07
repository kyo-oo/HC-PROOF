(* Exact sheet-factor arithmetic. The geometric proof is in the md note. *)
Table[
 Module[{a,c,p},
  a=(n-2)! (n IdentityMatrix[n]-ConstantArray[1,{n,n}]);
  c=n (n-2)!;
  p=a/c;
  {n,MatrixRank[p],p.p==p,
   p.ConstantArray[1,n]==ConstantArray[0,n],Tr[p]}],
 {n,2,10}]

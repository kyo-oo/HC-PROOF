(* Mathematical calibration only: finite exact tests of §§4–6. *)
ClearAll[m,d,z,p,a,b,nodeCount,jetBound,densityGap];
nodeCount[p_,m_,d_]:=Sum[(m-1)^(p-j)(d-1)^j,{j,0,p}];
jetBound[n_,m_,r_]:=Ceiling[Binomial[m+r,r]/(n+1)];
densityGap[p_,m_,d_]:=2 nodeCount[p,m,d]-m(m+d-2)^(p-1);
<|
 "ChernExpansion"->And@@Table[Expand[Coefficient[Normal[Series[(1+(m-1)z)^(p+1)/(1+(m-d)z),{z,0,p}]],z,p]-nodeCount[p,m,d]]===0,{p,2,10}],
 "CodimTwoIdentity"->(Expand[(densityGap[2,a+1,b+1])-a(a+b-1)-b(2b-1)]===0),
 "ExplicitWindow"->And@@Flatten[Table[densityGap[p,4p(d-1)+1,d]>0,{p,2,12},{d,2,12}]],
 "SelectedMiddlePacketBounds"->Table[{2p,m,Ceiling[m/2],jetBound[2p,m,p],Binomial[Floor[m/2]+p,p],Max[jetBound[2p,m,p],Binomial[Floor[m/2]+p,p]]},{p,{2,3,4}},{m,{10,20,100}}],
 "CubicFourfoldPlane"->Table[{m,nodeCount[2,m,3],densityGap[2,m,3]},{m,{2,3,5,10,20,100}}]
|>

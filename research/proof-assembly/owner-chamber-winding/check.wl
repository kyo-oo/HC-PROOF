Clear[t, Ivl, Profile];
Ivl[a_, n_] := Sum[t^(a+k), {k,0,n-1}];
Profile[n_, z_, p_] := If[z>0,Ivl[1,n]+Ivl[n+1,z-1]+Ivl[n+z,p],Ivl[1,n]+Ivl[n,p]-t^n];
cases=Select[Tuples[Range[0,15],3],Total[#]>0&];
tests=And@@Map[(Expand[Profile@@# - Ivl[1,Total[#]-1]]==0)&,cases];
{Length[cases],tests,Expand[Profile[5,3,4]],Expand[Profile[5,0,4]],
 {6+6-2-4,6+4-2-6},{1,1}.{{3,-1},{-2,3}}}

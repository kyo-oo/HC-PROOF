primeCheck[p_] := Module[{g, lines, count}, g=Tuples[Range[0,p-1],2]; lines=Join[Table[Table[{x,Mod[m x,p]},{x,0,p-1}],{m,0,p-1}],{Table[{0,y},{y,0,p-1}]}]; count=Counts[Flatten[lines,1]]; {p,Length[lines],And@@Table[Lookup[count,Key[z],0]==If[z=={0,0},p+1,1],{z,g}]}];
lengthCheck[a_,b_] := Module[{mons=Tuples[{Range[0,a-1],Range[0,b-1]}],n=a b}, And@@Table[(Count[Total /@ mons,x_/;x<j]>=j)==(n>=j),{j,1,n+1}]];
{primeCheck/@{2,3,5,7,11,19,31},And@@Flatten[Table[lengthCheck[a,b],{a,1,12},{b,1,12}]]}

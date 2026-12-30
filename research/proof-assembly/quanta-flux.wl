(* Quanta-Flux. Run in a fresh Wolfram kernel. Source: GSTSConstructionField.lean and GSTQuantaFlux.lean. *)
ClearAll[charge,jump,pulse,row,flux,s,v];
charge[c_] := Which[c==0,5,c==3,21,True,15];
jump[c_,d_] := 3 charge[Quotient[c+4d,3]]-charge[c]-24d;
pulse[t_,d_] := Module[{x,y},x=jump[Mod[Quotient[t,4],4],Mod[Quotient[t,16]+4d,3]]-4 jump[Quotient[t,16],d];y=jump[Mod[t,4],Mod[Quotient[t,4]+16d,3]]-16 jump[Quotient[t,16],d];Which[y<=-200||-120<=y< -40,0,y< -120||(-8<=y<=24&&MemberQ[{16,6,24,-6},x])||(y>=88&&x==18),1,True,-1]];
row[k_,i_] := Module[{b=3^(i+1),e},e=PowerMod[4,k,3b];pulse[Quotient[64 Mod[e,b],b],Quotient[e,b]]];
flux[i_] := Module[{t=Floor[Sqrt[i]],u},u=Floor[Sqrt[t]];row[Min[u,t-u^2],i-t^2]];
s[0]=0;s[n_Integer?Positive]:=s[n]=SelectFirst[s[n-1]+3^(n-1) Range[0,2],row[#,n-1]==flux[n-1]&];
Table[s[n],{n,1,96}];
v=Table[flux[i],{i,0,95}];
checks = <|
  "Exponent history" -> Table[{n,s[n]},{n,{4,8,16,32,64,96}}],
  "Coherent tower" -> And@@Table[Mod[s[n+1],3^n]==s[n],{n,0,95}],
  "Every pulse reproduced" -> (Table[row[s[96],i],{i,0,95}] == v),
  "First matching four-pulse position (one-based)" -> FirstPosition[Partition[v,4,1],{1,-1,-1,1},Missing["Outside window"]]
|>;
plot = ListStepPlot[Table[{i,v[[i+1]]},{i,0,95}],Filling->Axis,Frame->True,Axes->False,PlotRange->{{0,96},{-1.3,1.3}},FrameLabel->{"Equation III address","Pulse"},PlotStyle->Directive[RGBColor[0.04,0.39,0.49],Thick],GridLines->{Range[0,9]^2,{0}},PlotLabel->"Quanta-Flux  /  first 96 addresses",ImageSize->810];
Column[{checks,plot}]

(* GST Equation III. Exact Wolfram Language computations. *)
Module[{q,carry,jump,c,digit,j,flux,mix,read,s,tab,hit,raw,build,code,recover,v,cl,w,pair,readPair,orbit,audit,xx,bank,doubleTable,vals,wins,r,results,ink,muted,fog,hot,cool,ice,warm,label,box,vio,lilac,links,y1,y2,fig,x0,x1,y0},
q={5,15,15,21};
carry[c_,d_]:=Quotient[c+4d,3];
jump[c_,d_]:=3 q[[carry[c,d]+1]]-q[[c+1]]-24 d;
c[e_,p_]:=Quotient[4 Mod[e,3^p],3^p]; digit[e_,p_]:=Mod[Quotient[e,3^p],3];
j[e_,p_]:=jump[c[e,p],digit[e,p]];
flux[e_,w_,p_]:=j[4^w e,p]-4^w j[e,p];
mix[f_]:= f[1,1]-f[1,0]-f[0,1]+f[0,0];

read[x_,y_]:=Which[y<=-200||-120<=y< -40,0,y< -120||(-8<=y<=24&&MemberQ[{16,6,24,-6},x])||(88<=y&&x==18),1,True,-1];
s[e_,p_]:=read[flux[e,1,p],flux[e,2,p]];
tab[f_]:=Table[f[a,b],{a,0,1},{b,0,1}];

hit[w_] := s[4^(8+4w),2];
raw[k_,i_]:=s[PowerMod[4,k,3^(i+1)],i];
build[seq_List]:=Fold[Function[{k,i},SelectFirst[k+3^(i-1) Range[0,2],Function[t,raw[t,i]==seq[[i]]]]],0,Range[Length[seq]]];
code[seq_List]:=build[Join[ConstantArray[0,4],seq]]-1;
recover[w_,m_] := Table[raw[w+1,i+4]-raw[w+1,4],{i,1,m}];

v={{1,0,0,0,1,0},{1,0,0,0,0,1},{0,1,1,0,0,0},{0,1,0,1,0,0}};
cl={{1,0,1,1,0,0},{0,1,0,0,1,1}};
w={1,1,-1,-1}.v;
pair[w_]:=Table[raw[36+2 w,i],{i,{6,3}}];
readPair=Transpose[pair/@w];
orbit=cl.Transpose[readPair];

audit = {v.Transpose[cl],w,cl.w,Table[{x,36+2x,Table[{i,flux[4^(36+2x),1,i],flux[4^(36+2x),2,i],raw[36+2x,i]},{i,{3,6}}]},{x,-2,2}],readPair,orbit,Det[orbit],orbit.{1,-1},
Table[{Factor[(x0 y0+x1 y1)/.y1->k y0],Factor[(x0 y0+x1 y1)/.y1->k x0]},{k,{1,2}}]};
If[orbit =!= IdentityMatrix[2] || cl.w =!= {0,0} || cl.v[[1]] =!= {1,1},Abort[]];
xx=Table[{u,code[u],recover[code[u],3]},{u,{{1,0,1},{0,1,-1}}}];
bank = {xx,Table[{w,Table[raw[w+1,i],{i,4,7}],recover[w,3]},{w,Join[{-1,0,1},xx[[All,2]]]}],Table[{m,Length[Select[Tuples[{-1,0,1},m],Function[sig,recover[code[sig],m]===sig]]]},{m,1,4}]};
If[Last[bank] =!= {{1,3},{2,9},{3,27},{4,81}},Abort[]];
doubleTable = Table[{t,8+4t,hit[t]},{t,-1,2}];
If[Last /@ doubleTable =!= {0,0,0,1},Abort[]];
(* Search for a two-row affine exponent on multiplicities -2 to 2. *)
vals = Table[raw[k,i],{k,0,160},{i,10}];
wins = Reap[Do[
  r = Transpose[vals[[1+aa+bb Range[-2,2]]]];
  If[SubsetQ[Union[r,-r],{{0,0,0,0,1},{1,0,0,0,0}}],Sow[{aa,bb}]],
  {aa,4,120},{bb,1,Min[Quotient[aa,2],Quotient[160-aa,2]]}]][[2,1]];
If[!MemberQ[wins,{36,2}],Abort[]];
results = {audit,bank,doubleTable,Length[wins],First[wins]};
ink=RGBColor["#162943"]; muted=RGBColor["#51677B"]; fog=RGBColor["#DCE6ED"]; hot=RGBColor["#B33C2C"]; cool=RGBColor["#007C68"]; ice=RGBColor["#E4F6F0"]; warm=RGBColor["#FFF0E9"];
label[s_,pt_,size_,col_,align_:0,weight_:Plain]:=Text[Style[s,FontFamily->"Helvetica",FontSize->size,FontColor->col,weight],pt,{align,0}];
box[pt_,wide_,high_,col_]:={col,Rectangle[pt-{wide,high}/2,pt+{wide,high}/2,RoundingRadius->9]};

vio=RGBColor["#6344A3"]; lilac=RGBColor["#F2EDFB"];
links=Position[v,1]; y1={343,275,207,139}; y2={386,328,270,212,154,96};
fig=Graphics[{
label["S construction    /    Two directions from a zero class",{34,518},25,ink,-1,Bold],
label["All four inputs have class (1, 1).  Their signed packet has class (0, 0).  The two rows recover different rulings.",{35,484},16,muted,-1],
fog,Line[{{34,462},{1126,462}}],
MapThread[label[#1,{#2,431},13,muted,0,Bold]&,{{"INPUT","ADDRESS","COUNT  w","K = 36 + 2w","ROW 6","ROW 3","ORBIT"},{98,326,457,608,745,850,1032}}],
Table[With[{i=p[[1]],j=p[[2]]},{Which[j==1,cool,j==2,vio,True,RGBColor["#B7C7D7"]],AbsoluteThickness[If[j<=2,3,1.8]],Arrowheads[.012],Arrow[{{157,y1[[i]]},{273,y2[[j]]}}]}],{p,links}],
Table[With[{pt={98,y1[[i]]},co=If[i<=2,ink,hot]},{box[pt,116,42,co],label[{"+ C1","+ C2","- D1","- D2"}[[i]],pt,17,White,0,Bold]}],{i,4}],
Table[With[{t=y2[[j]],co=Which[j==1,cool,j==2,vio,True,muted]},
{box[{326,t},99,38,Which[j==1,ice,j==2,lilac,True,RGBColor["#EEF3F7"]]],label[{"A","B","A1","A2","B1","B2"}[[j]],{326,t},16,co,0,Bold],
label[ToString[w[[j]]],{457,t},17,co],label[ToString[36+2w[[j]]],{608,t},17,co],
Table[With[{pt={640+105r,t},n=readPair[[r,j]]},{box[pt,65,37,If[n==1,co,RGBColor["#F1F5F7"]]],label[ToString[n],pt,17,If[n==1,White,muted],0,Bold]}],{r,2}]}],{j,6}],
box[{1032,363},144,45,ice],label["A   (1, 0)",{1032,363},16,cool,0,Bold],
ink,AbsoluteThickness[2.4],Arrowheads[.012],Arrow[{{1032,334},{1032,259}}],label["swap",{1046,298},14,muted,-1],
box[{1032,228},144,45,lilac],label["B   (0, 1)",{1032,228},16,vio,0,Bold],
label["Orbit rank   2",{1032,162},16,ink,0,Bold],
fog,Line[{{34,52},{1126,52}}],label["Equation III    /    Both widths read the same address count before the cycle-class map.",{35,27},14,muted,-1]
},PlotRange->{{0,1160},{0,556}},ImageSize->1160,Background->White];
{results,fig}
]

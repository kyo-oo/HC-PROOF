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
enc[v_]:=FromDigits[Reverse[v+1],3];
scan[n_,k_]:=Table[-raw[Quotient[k,3^i],1],{i,0,n-1}];
batch={{1,1,1,0,-1},{1,1,-1,0,-1},{0,1,1,0,-1},{0,0,1,-1,0},{0,0,1,-1,0},{-1,-1,0,1,1},{-1,-1,-1,1,1},{0,-1,-1,0,1},{0,0,-1,0,0}};
Print[{Table[With[{v=Tuples[{-1,0,1},n]}, {n,Length[v],Count[Map[Function[t,scan[n,enc[t]]===t],v],True]}],{n,1,6}],Total[batch],Map[{#,enc[#],scan[5,enc[#]]}&,batch]}];

extra={0,0,0,1,-1,0,0,0,0};
extended=MapThread[Prepend,{batch,extra}];
Print[{Total[extra],Map[enc,extended],Map[Rest[scan[6,enc[#]]]&,extended]===batch,Length[DeleteDuplicates[extended]]}];

Print[Table[{n,Count[Tuples[{-1,0,1},n],x_/;Count[x,Except[0]]>=2],3^n-2n-1},{n,1,8}]];

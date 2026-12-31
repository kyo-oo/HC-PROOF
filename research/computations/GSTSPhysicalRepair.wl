Module[{joint,cls,u,v,d,r,samples,zero,step,ledgers},
joint={{1,0,-1,0},{0,1,0,-1}};cls={{1,1,1,1},{1,1,-1,-1}};
u={{1,0},{0,1},{0,0},{0,0}}; v={{1/2,0},{0,0},{1/2,0},{0,0}};
d=u-v.cls.u;r=IdentityMatrix[4]-d.joint;
samples=Tuples[{-1,0,1},4];zero={0,0};
step[w_]:=And[joint.r.w==zero,cls.r.w==cls.v.cls.w,cls.d.joint.w==cls.w-cls.v.cls.w,If[joint.w==zero,r.w==w,True]];
ledgers=Table[{joint.w,cls.w,cls.d.joint.w,r.w,cls.r.w},{w,{{1,0,0,0},{0,0,0,1},{1,0,0,1}}}];
{r.r===r,Count[step/@samples,True],ledgers}]
(* Out[1]= {True, 81, {{{1, 0}, {1, 1}, {0, 1}, {1/2, 0, 1/2, 0}, {1, 0}}, {{0, -1}, {1, -1}, {0, -1}, {-1/2, 1, -1/2, 1}, {1, 0}}, {{1, -1}, {2, 0}, {0, 0}, {0, 1, 0, 1}, {2, 0}}}} *)

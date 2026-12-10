#!/usr/bin/env python
# Lane 7-g (attempt 3) — engine probe: verify every cypari2/PARI API piece the twins use.
# command: /home/z/.venv/bin/python probe_engines.py
import sys, time
print("python:", sys.version.split()[0])
import sympy
print("sympy:", sympy.__version__)
from sympy import Matrix, symbols, discriminant, Rational, factorint
lam = symbols("lam")
F = Matrix([[25, 0, 0], [0, 0, -625], [0, 1, -14]])
cp = F.charpoly(lam).as_expr()
print("charpoly F:", cp)
print("disc F:", discriminant(cp, lam))
print("factorint(5898240000):", factorint(5898240000))

try:
    from cypari2 import Pari
    pari = Pari()
    print("PARI version:", pari("version()"))
    print("statement seq:", pari("a = 3; b = a^2; b"))
    # the exact brute-force counter used by the PARI twin:
    pari("cntreg(T,q)=my(n=0,Tm=T%q,r0=Tm[1,3],r1=Tm[2,3],r2=Tm[3,3],"
         "m0=(Tm[1,1]*r0+Tm[1,2]*r1+Tm[1,3]*r2)%q,m1=(Tm[2,1]*r0+Tm[2,2]*r1+Tm[2,3]*r2)%q,"
         "m2=(Tm[3,1]*r0+Tm[3,2]*r1+Tm[3,3]*r2)%q);"
         "forvec(wx=[[0,q-1],[0,q-1]],my(x=wx[1],y=wx[2],"
         "b0=(Tm[1,1]*x+Tm[1,2]*y)%q,b1=(Tm[2,1]*x+Tm[2,2]*y)%q,b2=(Tm[3,1]*x+Tm[3,2]*y)%q,"
         "t0=(Tm[1,1]*b0+Tm[1,2]*b1+Tm[1,3]*b2)%q,t1=(Tm[2,1]*b0+Tm[2,2]*b1+Tm[2,3]*b2)%q,"
         "t2=(Tm[3,1]*b0+Tm[3,2]*b1+Tm[3,3]*b2)%q);"
         "for(c=0,q-1,my(u0=b0+c*r0,u1=b1+c*r1,u2=b2+c*r2,v0=t0+c*m0,v1=t1+c*m1,v2=t2+c*m2,"
         "d=(x*(u1*v2-u2*v1)-y*(u0*v2-u2*v0)+c*(u0*v1-u1*v0))%q);if(d,n++)));n")
    print("cntreg(I3,q=2) expect 0:", pari("cntreg([1,0,0;0,1,0;0,0,1],2)"))
    print("cntreg(T2,q=2) expect 4:", pari("cntreg([1,0,6;3,1,0;0,3,1],2)"))
    print("cntreg(F,q=3) expect 12:", pari("cntreg([25,0,0;0,0,-625;0,1,-14],3)"))
    t0 = time.time()
    r47 = pari("cntreg([25,0,0;0,0,-625;0,1,-14],47)")
    print("cntreg(F,q=47) expect 101568:", r47, " elapsed %.2fs" % (time.time() - t0))
    print("charpoly:", pari("charpoly([25,0,0;0,0,-625;0,1,-14])"))
    print("poldisc:", pari("poldisc(charpoly([25,0,0;0,0,-625;0,1,-14]))"))
    print("polcoeffs:", [pari("polcoeff(charpoly([25,0,0;0,0,-625;0,1,-14]),%d)" % k) for k in (3, 2, 1, 0)])
    print("factor size:", pari("matsize(factor(5898240000))"))
    print("factor rows:", [(pari("factor(5898240000)[%d,1]" % i), pari("factor(5898240000)[%d,2]" % i)) for i in (1, 2, 3)])
    print("factor negative:", pari("factor(-19683)"))
    print("matrank:", pari("matrank([1,2;3,4])"), pari("matrank([1,2;2,4])"), pari("matrank([1,2,3;4,5,6;7,8,9;1,1,1])"))
    print("matdet:", pari("matdet([1,25,625;1,0,-625;0,1,-14])"))
    print("matsolve 2x2:", pari("matsolve([1,-625;1,-13],[1,0]~)"))
    print("matsolve 1x1:", pari("matsolve([7],[3]~)"))
    c = pari("[1, 2, 3]~")
    print("col str:", str(c), "| c[1]:", str(c[1]))
    r = pari("[1,0,0;0,0,-625;0,1,-14]*[1,1,0]~")
    print("mat*col:", str(r), "| r[2]:", str(r[2]))
    print("frac strings:", str(pari("12/27")), str(pari("4/9")), str(pari("-13/612")))
    print("abs sum:", str(pari("abs(0-1)+abs(1-(-13/612))+abs(0-0)")))
    print("matker fallback:", pari("length(matker([1,2;2,4]))"))
    # Mod matdet spot-check path used by the PARI twin:
    print("matdet Mod:", pari("my(Tq=[1,0,6;3,1,0;0,3,1]*Mod(1,2),s=Mod([1,0,0],2)~,u=Tq*s,v=Tq*u);matdet([s,u,v])"))
    print("PROBE OK")
except Exception as e:
    import traceback
    traceback.print_exc()
    print("PARI PROBE FAIL:", type(e).__name__, e)

"""Deterministic cross-checks. Lean proves the inequalities and the full construction."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import log2, fsum

for a,b,m,n in [(1,9,19,6),(8,9,1,6),(153,1000,46,17),
                (847,1000,11,46),(16561,20000,16,59),(379,20000,17,3)]:
    assert a**n*2**m < b**n
assert 81**55 < 2*80**55 and 80**2 < 2**13
assert F(1,55)+F(5,4)*F(19,100) < 1-F(93,125)
assert F(1,9)*F(19,6)+F(8,9)*F(1,6) == F(1,2)
assert F(153,1000)*F(46,17)+F(847,1000)*F(11,46)>F(77,125)
assert (16561*F(16,59)+3060*F(46,17)+379*F(17,3))/20000>F(93,125)
print("Exact integer and rational bounds passed.")

def H(ps):
    return fsum(-p*log2(p) for p in ps if p)
def B(p):
    return H([p,1-p])
def inv(t):
    a,b=0.,.5
    for _ in range(64):
        c=(a+b)/2
        if B(c)<t: a=c
        else: b=c
    return b
p,q,k=1/256,1/512,1/16
r=4*p*(1-p)+4*B(q)-2*B(2*q*(1-q))
g=B(p*p)+B(p*(2-p))-2*B(p)+2*p*(1-p)
t=.5-2*B(p)-2*B(q)
x,y,z=(1-r)/2+k+g,1-r,.75+k/2
assert 1/64<=r<=1/32 and 0<g and k<=t
target=[0,.5,.5,1,x,z,z,1,x,z,z,1,y,1,1,1]
laws=[defaultdict(float) for _ in target]
ps=[p]*4+[q]*4+[inv(k)]*2+[inv((t-k)/2)]*4
for row in product(range(2),repeat=14):
    a,b,c,d,e,f,h,i,u,v,m,n,o,j=row
    labels=((a,c,e,h,u,m,o),(b,d,f,i,v,n,j),
            (a&b,c|d,e^f,u,v,m,n),(a|b,c&d,h^i,u,v,o,j))
    w=1.
    for prob,val in zip(ps,row):
        w*=prob if val else 1-prob
    for s,law in enumerate(laws):
        law[tuple(labels[l] for l in range(4) if (s>>l)&1)]+=w
err=max(abs(H(law.values())-goal) for law,goal in zip(laws,target))
assert err<1e-10
print("16384-row check, r=%.10g g=%.10g k=%.10g. All 16 errors below 1e-10."%(r,g,k))
print("All finite diagnostics passed.")

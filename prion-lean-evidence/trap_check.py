"""Exact pointwise certificate. See REPORT.md for the derivation.
Only the integer table tube.json is input. The search in design.py is irrelevant.
"""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

# Parameters and the two transverse radii, contractions and phase coefficients
a = Q(1,128)
d = a*a
T = 2*d
c = 512
g = Q(1,640)
scale = Q(c,2)/a
rad = [Q(1,8192),Q(1,32768)]
rate = [Q(15575,262144),Q(40939,262144)]
tilt = [Q(2103,262144),Q(5527,262144)]
grid = 1 << 48

class Reject(Exception): pass

counts = {}
tests = {}
def count(key, n=1):
    counts[key] = counts.get(key,0)+n

def require(test, name):
    tests[name] = tests.get(name,0)+1
    if not test: raise Reject(name)

# Dense power basis, constant first. All arithmetic on polynomials is exact.
def add(*terms):
    out=[Q(0)]*max(map(len,terms))
    for p in terms:
        for i,x in enumerate(p): out[i]+=x
    return out

def sc(k,p): return [k*x for x in p]
def sub(p,q): return add(p,sc(-1,q))
def diff(p): return [i*p[i] for i in range(1,len(p))]
def norm(p): return sum(map(abs,p))
def mul(p,q):
    count('convolutions')
    count('coefficient products',len(p)*len(q))
    out=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): out[i+j]+=x*y
    return out

def cross(p,q):
    return [sub(mul(p[i-2],q[i-1]),mul(p[i-1],q[i-2])) for i in range(3)]

def dot(p,q): return sum(x*y for x,y in zip(p,q))
def detbound(p,q,r):
    # Six-term unsigned determinant majorant, nonnegative arguments.
    return sum(p[i]*(q[i-2]*r[i-1]+q[i-1]*r[i-2]) for i in range(3))

def exp0(t):
    # |t/256| <= 1/8. Taylor error < 2^-56, Horner floor error < 2/S.
    require(abs(t)<=32,'Taylor domain')
    S=2**64
    z=S
    for j in range(10,0,-1):
        z=S+(t*z//(256*j))
        count('Horner floors')
    l,u=Q(z-258,S),Q(z+258,S)
    require(0<l,'positive base')
    for _ in range(8):
        l=Q((l*l*S)//1,S)
        u=Q(-((-u*u*S)//1),S)
        count('outward squares',2)
    return l,u

def exp_error(f,P,m,dx):
    # Approximate m*exp(f + transverse increment) by P*(1 + increment).
    # If t is between 0 and s, |f(s)-f(t)| <= norm(f[1:]).
    l,u=exp0(f[0])
    err0=max(abs(P[0]-m*l),abs(P[0]-m*u))
    defect=norm(sub(diff(P),mul(P,diff(f))))
    change=norm(f[1:])
    n= -((-change)//1)
    require(n<=5,'oscillation bound')
    center=3**n*(err0+defect)
    require(dx<=Q(1,2),'transverse Taylor domain')
    return 2*center+norm(P)*dx**2

def decode(row):
    # Row order: time half-width, C (3), B1 (3), B2 (3), E,K,W.
    h=Q(row[0],grid)
    P=[[Q(x,grid) for x in p] for p in row[1:]]
    return h,P[:3],[P[3:6],P[6:9]],P[9:]

def end(row,side):
    return [sum(x*side**i for i,x in enumerate(p)) for p in row[1:10]]

def check(row,diagnose=False):
    h,C,B,aux=decode(row)
    require(h>0,'positive half-width')
    X,H,Y=C
    E,K,W=aux
    # In chart Z=C+u1*B1+u2*B2, |uj|<=rad[j].
    delta=[dot(rad,[norm(b[i]) for b in B]) for i in range(3)]
    for i,(l,r) in enumerate([(-32,4),(-10,10),(-24,-8)]):
        w=norm(C[i][1:])+delta[i]
        require(l<C[i][0]-w,'coordinate lower')
        require(C[i][0]+w<r,'coordinate upper')
    re=exp_error(X,E,1,delta[0])
    rk=exp_error(Y,K,scale,delta[2])
    rw=exp_error(sc(g,sub(X,Y)),W,1,g*(delta[0]+delta[2]))
    # Approximate h*F by D0+u1*D1+u2*D2. D0=C_s.
    D0=list(map(diff,C))
    DB=[list(map(diff,b)) for b in B]
    D=[[add(DB[j][i],sc(-tilt[j],D0[i]),sc(-h*rate[j],B[j][i]))
        for i in range(3)] for j in range(2)]
    # Residual in the first component is measured before division by 1+a*Ktrue.
    G=mul(K,add([h],sc(a,D0[0])))
    residual=[norm(add(D0[0],sc(-h,H),sc(h*a,E),G)),
              norm(add(D0[1],[-h],sc(h*a,H),sc(h*(1-d),E))),
              norm(add(D0[2],sc(-h/a,sub(W,[1]))))]
    for b,f,r in zip(B,D,rad):
        ex=mul(E,b[0])
        residual[0]+=r*norm(add(f[0],sc(-h,b[1]),sc(h*a,ex),
                              sc(a,mul(K,f[0])),mul(G,b[2])))
        residual[1]+=r*norm(add(f[1],sc(h*a,b[1]),sc(h*(1-d),ex)))
        residual[2]+=r*norm(sub(f[2],sc(h*g/a,mul(W,sub(b[0],b[2])))))
    dx=dot(rad,[norm(f[0]) for f in D])
    residual[0]+=h*a*re+(h+a*(norm(D0[0])+dx))*rk+a*norm(K)*delta[2]*dx
    residual[1]+=h*(1-d)*re
    residual[2]+=h/a*rw
    # True chart velocity at (1-tilt.u,-h*rate_j*u_j) adds a quadratic term.
    phase=dot(tilt,rad)
    dt=[dot(rad,[norm(z[i]) for z in DB]) for i in range(3)]
    eps=[x+phase*y for x,y in zip(residual,dt)]
    # Lower determinant bound for [C_s + sum u_j B_j_s, B1, B2].
    area=cross(B[0],B[1])
    det=add(*(mul(p,q) for p,q in zip(D0,area)))
    low=abs(det[0])-norm(det[1:])-dot(dt,list(map(norm,area)))
    require(low>0,'invertible chart')
    speed=[norm(D0[i])+dt[i] for i in range(3)]
    b1,b2=[list(map(norm,b)) for b in B]
    # Corrections by Cramer. The last two tests each cover both opposite faces.
    errors=[dot(eps,list(map(norm,area))),detbound(speed,eps,b2),detbound(speed,b1,eps)]
    budgets=[low*(1-phase),low*h*rate[0]*rad[0],low*h*rate[1]*rad[1]]
    ratios=[x/y for x,y in zip(errors,budgets)]
    if not diagnose:
        for e,w,name in zip(errors,budgets,['forward phase','inward u','inward v']):
            require(e<w,name)
    return ratios,low/h

def analytic():
    # One labelled comparison per require. Constants for the analytic steps.
    require(2*2**56 < 8**11*39916800,'Taylor remainder')
    require(0 < d,'d positive')
    require(d < 1,'d below one')
    require(T/d == 2,'R0')
    require(g*640 == 1,'unit fraction')
    require(2*a*scale == c,'coefficient')
    # log(2 Q_infty) via monotonicity. W^640 = exp(X-Y), -24 < X-Y < 28.
    qstar = 1/(T/d+c)
    require(exp0(Q(-6))[1] < 2*qstar,'log lower')
    require(2*qstar < exp0(Q(-5))[0],'log upper')
    require(Q(1,2**35) < exp0(Q(-24))[0],'power lower')
    require(exp0(Q(28))[1] < 2**41,'power upper')
    M=1/d+1
    vmin=Q(99,100)/(d+T*M)
    require((1-a*(10+a*81))/T>vmin,'tube V lower')
    require((1+a*10)/T+Q(81,2)<M,'tube mass upper')
    require(1-d*M<0,'V and mass upper faces')
    require(1-(d+T*M)*vmin>0,'V lower face')
    require(M<M+1,'Q upper face')
    require(T*M>2,'W upper cap')

def read_rows():
    rows=json.loads(Path(__file__).with_name('tube.json').read_text())
    # Format checks are not part of the mathematical comparison count.
    sizes=[13]*3+[8]*6+[13]*3
    for row in rows:
        if (type(row[0]) is not int or list(map(len,row[1:]))!=sizes or
                any(type(x) is not int for p in row[1:] for x in p)):
            raise Reject('invalid table format')
    return rows

def positive(rows):
    analytic()
    require(len(rows)>0,'nonempty')
    ratios=[]
    dets=[]
    for i,row in enumerate(rows):
        try:
            for x,y in zip(end(rows[i-1],1),end(row,-1)):
                require(x==y,'seam equality')
            rr,ll=check(row)
            ratios.append(rr)
            dets.append(ll)
        except Reject as e:
            raise Reject('cell %d: %s'%(i,e)) from e
    return ratios,dets

def det3(p,q,r):
    return sum(p[i]*(q[i-2]*r[i-1]-q[i-1]*r[i-2]) for i in range(3))

def negative(row):
    # A bump in H leaves the seam data exactly unchanged.
    bad=[row[0]]+[p[:] for p in row[1:]]
    bad[2][0]+=grid//2**16
    bad[2][2]-=grid//2**16
    if not all(end(bad,j)==end(row,j) for j in (-1,1)): raise Reject('control seam')
    try:
        check(bad)
    except Reject as e:
        if str(e)!='inward u': raise
        print('Negative control rejected:',e)
    else:
        raise Reject('negative control accepted')

    # Independently certify outward motion at s=0,u=rad[0],v=0.
    # Here solve for F itself (not h*F). The middle Cramer quotient
    # is linear in F, so its minimum over an interval box is at a vertex.
    _,C,B,_=decode(bad)
    L,N=[[p[0] for p in col] for col in B]
    tangent=[p[1]+rad[0]*b[1] for p,b in zip(C,B[0])]
    x,H,y=[p[0]+rad[0]*b[0] for p,b in zip(C,B[0])]
    E=exp0(x)
    K=[scale*z for z in exp0(y)]
    W=exp0(g*(x-y))
    num=[H-a*e-k for e,k in product(E,K)]
    den=[1+a*k for k in K]
    require(min(den)>0,'control denominator')
    vals=[n/r for n,r in product(num,den)]
    box=[[min(vals),max(vals)], [1-a*H-(1-d)*e for e in E], [(w-1)/a for w in W]]
    jac=det3(tangent,L,N)
    require(jac!=0,'control determinant')
    for f in product(*box):
        require(det3(tangent,f,N)/jac>Q(1,20000),'outward control')
    print('Control point: du/d(scaled time) > 1/20000 on the upper u face at (s,v)=(0,0)')

def main():
    rows=read_rows()
    ratios,dets=positive(rows)
    print('PASS',len(rows),'charts;',4*len(rows),'side faces;',len(rows),'forward seams')
    print('Worst error/budget, upper numerators over 10^9:',
          [-((-max(col)*10**9)//1) for col in zip(*ratios)])
    print('Lower bound on |det|/h, numerator over 10^6:',(min(dets)*10**6)//1)
    print('Comparisons:',sum(tests.values()),tests)
    print('Operations:',counts)
    negative(rows[0])

if __name__=='__main__':
    try: main()
    except Reject as e: sys.exit('FAIL '+str(e))

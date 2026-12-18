"""Rational interval checks for the four-site maximum, including derivatives.
Run with Python 3, no external dependencies. Decimal literals passed to I
are read as their printed decimal fractions. All arithmetic rounds outwards.
"""
from math import isqrt, factorial
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
N = 10**26

def fixed(l,h):
    a = I.__new__(I)
    a.l, a.h = l,h
    assert l<=h
    return a

class I:
    def __init__(self,a,b=None):
        x = Fraction(str(a))*N
        y = x if b is None else Fraction(str(b))*N
        self.l,self.h = x//1, -((-y)//1)
        assert self.l<=self.h

    def __repr__(self):
        return '[%.14g,%.14g]'%(self.l/N,self.h/N)

    def __add__(self,b):
        if isinstance(b,Jet): return NotImplemented
        b = val(b)
        return fixed(self.l+b.l,self.h+b.h)
    __radd__ = __add__

    def __neg__(self): return fixed(-self.h,-self.l)
    def __sub__(self,b): return self+(-b)
    def __rsub__(self,b): return -self+b

    def __mul__(self,b):
        if isinstance(b,Jet): return NotImplemented
        b = val(b)
        v = (self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return fixed(min(v)//N,-((-max(v))//N))
    __rmul__ = __mul__

    def inv(self):
        assert self.l*self.h>0
        return fixed(N*N//self.h,-((-N*N)//self.l))

    def __truediv__(self,b):
        if isinstance(b,Jet): return NotImplemented
        return self*val(b).inv()
    def __rtruediv__(self,b): return self.inv()*b

    def __pow__(self,k):
        assert isinstance(k,int) and k>=0
        a = one
        for _ in range(k): a = a*self
        return a

    def __gt__(self,b): return self.l>val(b).h
    def __lt__(self,b): return self.h<val(b).l
    def mag(self): return fixed(0,max(abs(self.l),abs(self.h)))

def val(t):
    if isinstance(t,I): return t
    if isinstance(t,int): return fixed(t*N,t*N)
    return I(t)

one = I(1)
def sqrt(t):
    t = val(t)
    assert t.l>=0
    return fixed(isqrt(t.l*N),1+isqrt(t.h*N))

class Jet:
    """Value, first derivative and second derivative on an interval."""
    def __init__(self,v,d=0,dd=0): self.v,self.d,self.dd=val(v),val(d),val(dd)
    def __add__(self,b):
        b = jet(b)
        return Jet(self.v+b.v,self.d+b.d,self.dd+b.dd)
    __radd__ = __add__
    def __neg__(self): return Jet(-self.v,-self.d,-self.dd)
    def __sub__(self,b): return self+(-b)
    def __rsub__(self,b): return -self+b
    def __mul__(self,b):
        b = jet(b)
        return Jet(self.v*b.v,self.v*b.d+self.d*b.v,
                   self.v*b.dd+2*self.d*b.d+self.dd*b.v)
    __rmul__ = __mul__
    def inv(self):
        u = self.v.inv()
        return Jet(u,-self.d*u**2,(2*self.d**2*u-self.dd)*u**2)
    def __truediv__(self,b): return self*jet(b).inv()
    def __rtruediv__(self,b): return self.inv()*b
    def __pow__(self,k):
        assert isinstance(k,int) and k>=0
        a = Jet(1)
        for _ in range(k): a = a*self
        return a

def jet(t): return t if isinstance(t,Jet) else Jet(t)

# Uniform errors for the reduced exp/log series.
assert 3*N < factorial(30)
assert 2*N*Fraction(34,100)**61 < 61*(1-Fraction(34,100)**2)
unit = fixed(-1,1)
def exp(t):
    if isinstance(t,Jet):
        u = exp(t.v)
        return Jet(u,u*t.d,u*(t.dd+t.d**2))
    t = val(t)
    if t.l < -N or t.h > N: return exp(t/2)**2
    y = one
    for j in range(29,0,-1):
        y = 1+y*t/j
    return y+unit

def log(t):
    if isinstance(t,Jet):
        u = t.d/t.v
        return Jet(log(t.v),u,t.dd/t.v-u**2)
    t = val(t)
    assert t.l>0
    if t.h>2*N or 2*t.l<N: return 2*log(sqrt(t))
    x = (t-1)/(t+1)
    assert x.mag()<.34
    u = x*x
    y = val(0)
    for j in range(59,0,-2): y = one/j+u*y
    return 2*x*y+unit

def atan_inv(n):
    # Alternating series at 1/n.
    z = one/n
    u = z*z
    y = val(0)
    for j in range(43,0,-2): y = one/j-u*y
    assert N < 45*n**45
    return z*y+unit
pi = 16*atan_inv(5)-4*atan_inv(239)
K = sqrt(2*exp(1)/pi)

def f(t): return val(t)-1-log(t)
def L(t): return log(K*sqrt(t))
def k(t):
    t = val(t)
    if t.l==t.h==N//2: return -L(t)
    u = (1/sqrt(1-(1-1/(2*t))**2)-1)/2
    return (1+u)*log(1+u)-u*log(u)-L(t)

w,r = I(.75),I(.92)
assert -L(.5)<.073 and 4*I(1.6)/pi>1/w
assert log(1.6)/2-2*.073>.088
assert k(.61)<.0213 and k(.62)<.0193 and L(.61)+k(.61)<.049
assert k(.75)<.0065 and 2.3*exp(-I(.84)*8)<.003
assert 2.16*exp(-8)<.00073 and 2.16*exp(-I(.92)*8)<.0015

def p(t):
    z = (5-3*t+sqrt((5-3*t)**2+12*t))/6
    return 2*f((t+z)/2)+f(z)/2

for j in range(200,248):
    a,b = I(j)/400,I(j+1)/400
    assert k(a)-f(b/w)/2<.038
    assert k(a)-f(b/w)-p(b/w)<-.00073
assert f(one/1.38)-.0015>.038
assert f(one/1.5)-.0213>.038
assert log(w/.62)/2>.073+.00073
omega = log(2*K**2*w)+log(r/(1+r))/2
assert omega-1+I(2.5)*log(I(3)/I(2.5))>.041
assert .46*I(.125)/w>.008
assert omega-log(4*w)/2-.5-.305/(2*w)+3*log(I(3.92)/3)>.13
assert (L(w)-.5+log(2)/2+log((1-one/9)*(1-2*one/9))/2-2*log(.9))>.0031
y0 = w/(2*(1-one/9))
z0 = r*w/(1-4*r/(9*(1+r)))
assert f(.35/y0)/2>.008 and f(.30/y0)/2>.026 and f(.56/z0)/2>.043
assert 4*I(.35)*.56/(I(.35)+.56)>.84 and 4*I(.30)*.56/(I(.30)+.56)>.75
assert I(.0193)+.00073<.021
T0 = w*(1+r/(1+r))
h = I(.9)
q0 = 1/(1+2*r)
R0 = 1+(1+h*h-2*q0*h)/4+I(9)/32*(1/h-h)**2
R1 = (h-q0)/2-I(9)/16*(1/h-h)*(1+1/h**2)
margin = (log(R0-R1**2/(2*I(2.75)))-.25/T0)/2
assert margin>.021
print("D at a failed angle is at least",margin)
a = I(8.875)
assert (8*w*(1+2*r)-a*(1+r)).l==0
assert .73*T0>.61 and .78*T0>.83 and .92*T0>1.02
assert f(.73)/2>.021
assert 8.2*exp(-.73*a)<f(.78)/2
assert 4.6*exp(-.92*a)-f(.92)/2<0
assert (one/.92-1)/2-4.6*a*exp(-.92*a)>0
assert 4.6*a*a*exp(-.78*a)<.36
assert 4.16*a*a*exp(-.92*a)<.1
assert 4.16+(4.16*a)**2*exp(-a)/.8<4.4
print("Four-site comparison passed.")

# On the positive horizontal line of depth 1/2.
Z = pi/2
rt = sqrt(2)
tail = I(1e-20)
err = I(-1e-20,1e-20)
assert exp(-I(3.64)*Z)<.0034
assert 40*11**2*I(.0034)**11/(1-I(.005))<tail
assert I(.0034)*(I(12)/11)**2<.005

def rate(s):
    e = exp(-Z*s)
    J = 1+rt*e+e*e
    b = (1-e*e)/J
    m = rt*e/J
    D = s*s+.25
    a = (2*s/D)*b-(1-1/D)*m
    t = (1-1/D)*b+(2*s/D)*m
    E = log(2*(1-e)/(1+e)/a)-log(D)/2
    for j in range(1,11,2):
        co = rt/2 if j%8 in (1,7) else -rt/2
        si = rt/2 if j%8 in (1,3) else -rt/2
        E = E+e**j*((2-1.5*co)/j-(s/j+1/(Z*j*j))*si)
    E = E+(Jet(err,err,err) if isinstance(s,Jet) else err)
    r = 1-1/(s*s)
    o = 1/(s*s+.5)
    alpha = a*(2*r-1)*(r+1)/(r*(r+3))
    tau = t-o
    Q = (tau*tau+alpha*alpha)/(2*alpha)
    w = pi*(3+r)/(16*a*(1+r))
    T = w*(1+r/(1+r))
    if isinstance(s,Jet):
        assert r.v>.92 and r.v<1 and w.v>.75 and Q.v>1.60, (s.v,r.v,w.v,Q.v)
        assert tau.v>0 and a.v>0 and a.v*exp(.25)<1
    V = log(8*a)/2+log(r)/2-1.5*log(1+r)+3.5*log((3+r)/4)
    cost = E+log(1+(o/a)**2)/2
    if isinstance(s,Jet):
        assert cost.v-(exp(-.25)-1+.25)<-.001, (s.v,cost.v)
    return cost+log(Q/tau)/4+(V+4.40*exp(-8*T))/2


# The maximum of the two affine functions is convex, so its chord
# on a subinterval majorizes it even if the lines cross there.
best = 1000*N
prev = None
for j in range(728,1251):
    s = I(j)/200
    y = max((245-500*(s-4.5)).h,(61-104*(s-5.25)).h)
    margin = (-rate(s)*10**6).l-y
    if prev is not None:
        u = Jet(fixed(left.l,s.h),1)
        penalty = rate(u).dd.mag()*(s-left)**2*10**6/8
        residual = min(prev,margin)-penalty.h
        assert residual>0,(left,s,prev,margin,penalty)
        best = min(best,residual)
    prev,left = margin,s
print("Horizontal cancellation passed on 522 intervals.")
print("Worst margin in millionths, lower bound:",(best*10**6//N)/10**6)

# Elliptic remainder, Appendix B
for t,q,coef in [(1,.61,4.1),(1.60,.83,2.3),(1.79,.914,2.16),(2.02,1.02,2.08)]:
    T=I(t)
    x=exp(-4*T)
    M=4*T*(1-I(7.55)*x)/(1-16*T*x)
    assert M<8*I(q)
    assert 2*exp((I(1.15)+I(17.5)*T-29*T*T)*x+M-4*T)<coef
print("Spherical error endpoint checks passed.")

"""Scalar inequalities for the single-rectangle proof, Sections 8 and 9.

Run with Python 3 and assertions enabled. Only the standard library is used.
All comparisons use rational enclosures. Floats appear only in the report.
"""
from fractions import Fraction as F
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled.")

N = 10**100


class I:
    """Interval with endpoints rounded outwards to multiples of 1/N."""

    def __init__(self, a, b=None):
        if isinstance(a, I):
            assert b is None
            self.lo, self.hi = a.lo, a.hi
            return
        a = F(a)
        b = a if b is None else F(b)
        assert a <= b
        self.lo = F((a*N)//1, N)
        self.hi = -F((-b*N)//1, N)

    def __add__(self, other):
        y = I(other)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-I(other))

    def __rsub__(self, other):
        return I(other) + (-self)

    def __mul__(self, other):
        y = I(other)
        products = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(products), max(products))

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        value = I(1)
        for _ in range(n):
            value *= self
        return value

    def __truediv__(self, other):
        y = I(other)
        assert y.lo*y.hi > 0
        return self * I(1/y.hi, 1/y.lo)

    def __rtruediv__(self, other):
        return I(other)/self

    def __lt__(self, other):
        return self.hi < I(other).lo

    def __gt__(self, other):
        return self.lo > I(other).hi

    def __repr__(self):
        return "%.12g" % float((self.lo+self.hi)/2)


def sqrt(x):
    x = I(x)
    assert x.lo >= 0
    return I(F(isqrt(int(N*N*x.lo)), N), F(isqrt(int(N*N*x.hi))+1, N))


def exp(x):
    x = I(x)
    if x < 0:
        return 1/exp(-x)
    if x.hi > 1:
        return exp(x/2)**2
    assert x.lo >= 0
    s = I(1)
    for j in range(30, 0, -1):
        s = 1 + x*s/j
    return s + I(0, F(2, factorial(31)))


def trig(x):
    """Cosine and sine. Bound each remainder by the first omitted term."""
    assert 0 < x < 2
    c = s = I(1)
    for j in range(30, 0, -2):
        c = 1 - x*x*c/(j*(j-1))
        s = 1 - x*x*s/(j*(j+1))
    err = F(2**32, factorial(32))
    return c+I(-err, err), x*s+I(-err, err)


def atan_reciprocal(n):
    assert n > 1
    t = F(1, n)
    lo = sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(20))
    return I(lo, lo+t**41/41)


pi = 16*atan_reciprocal(5)-4*atan_reciprocal(239)
Z = pi/2
C, q = pi**2/96, pi**2/48
bands = [(I('4.6'), I('4.7'), I('958e-6'))]
area = sum((r-l)*b for l, r, b in bands)
assert area.lo == area.hi == F('95.8e-6')
J0 = sum(b*(exp(-Z*l)-exp(-Z*r)) for l, r, b in bands)
assert I('1.0133436e-7') < J0 < I('1.0133437e-7')
D, J, tilt, quad = I('2.15e-11'), I('1.006e-7'), I('5e-10'), I('1e-17')
ell = sqrt(J/C)
H = J*ell
assert I('.000989') < ell < I('.000990')
assert I('9.951e-11') < H < I('9.952e-11')
assert I('.999')*J0-tilt > J
print("one-sided mass, J0, ell, H_*", area, J0, ell, H)

# Strip kernel. Bound the first two derivatives of the omitted Gaussian.
rad, delta, offset = I('.005'), I('5e-6'), I('5e-5')
assert 10*delta.lo == offset.lo and I('4.6')-2*offset-rad > 4
tail = exp(-100)
assert tail < I('4e-44')
g0 = tail/delta
g1 = 20*g0/delta
g2 = 402*g0/delta**2
assert 2*area*(g2+4*g1/offset+10*g0/offset**2) < I('1e-27')
assert 2*area*(g1+2*g0/offset) < I('1e-27')
assert 2*area*g0 < I('1e-27')
assert I('.5')+5/pi < 3
assert (1-(Z*rad)**2/6)*(1-tail) > I('.999')
assert 1-(Z*rad)**2/2 > I('.5')
assert exp(2*Z*offset)/(1-exp(-4*Z))**2 < I('1.01')
X = (exp(3*Z)+exp(-3*Z))/2
assert Z**2*X*(X+1)/(4*(X-1)**3) < I('.014')
band_cost = I('1.5e-6')
assert area*I('.014')+I('1e-27') < band_cost
# Complex Gaussian reflection near 0, including two Cauchy derivatives.
assert ((I('4.6')-I('.006'))**2-I('.006')**2)/delta**2 > 200
assert 2*area/delta * tail**2 * 2/I('.001')**2 < I('1e-60')

# The central conformal map, its derivative at 0, and the arc.
alpha, R = I('.55'), I('1.44')
A = (1-alpha**2)*R**2/3
cosine, sine = trig(alpha*pi/2)
x = alpha*R*cosine/sine


def cubic(t):
    return (1-A)*t+t**3/3


hc = cubic(x)
assert hc > I('.45348')
qp = (1-A+x*x)*alpha**2/sine**2-1-3*q*ell*hc
assert -I('.5') < qp < I('.5')
co, si = trig((1/alpha-1)*pi/2)
arc = R*si/co
assert arc < I('4.91') and 0 < (arc**2-R**2)/(2*arc) < I('3.05')
assert I('4.91')*ell < rad
co, si = trig(alpha*pi/4)
assert alpha*R*co/si < I('1.73')
assert cubic(I('1.73'))+R+R**3/3 < I('5.2')
assert cubic(alpha*R) < I('.58') and I('5.2')*R < I('7.5')
assert 3*q*ell*I('7.5') < I('.0046')
assert I('7.5')/R+I('.0046') < I('5.3')
assert I('.45348')-I('.0046')-I('7.5')*ell/I('3.9') > I('.446')
assert I('.45348')-I('.0046') > I('.448')
assert I('1e-24') < I('.001')*H

# Taylor estimates in (15), extended to radius .005.
assert 4/pi*(1+I(1)/16+I(1)/24)/(256*(1-rad**2/16)) < I('.006')
assert (3-rad)/(1-rad/2)**2 < I('3.02')
assert 8/pi*I('3.02')*(I(1)/16+I(1)/1296+I(1)/(12*216)) < I('.50')
zerr = rad*pi**3/48+I('.50')*rad**2
assert (pi/24*I('.50')+I('.006')*(pi/4+zerr))/5 < I('.020')
assert pi/4-zerr > I('.78') and pi/4+zerr < I('.79')
assert pi*q/(2*I('.78')) < I('.42')
assert R**2+2*I('3.05')*I('.42')*ell*I('4.91')**2 < I('1.5')**2
assert q**2/(2*(1-q*rad**2)) < I('.023')
assert 3*q*ell*(I('4.91')**2+I('4.91')*I('.58')) < I('.0165')
assert I('.020')*rad**5/H < I('.00064')
assert I('.023')*(I('1.5')*ell)**4/H < I('.00113')
assert quad*rad**2+I('1e-24') < I('.00001')*H
assert hc-I('.0165')-I('.00064')-I('.00113')-I('.00001') > I('.435')
print("H_c(0), Q'(0)/i, arc radius", hc, qp, arc)

# Fourier saddle. The scaled horizontal change uses a split at .48 ell.
ymin, bstar, M = I('.0006'), I('2e-7'), I('980e-6')
assert 8/pi*15/289 > I('.13')
assert 128/(pi*305)*I('.13')/2 > I('.008')
split, disk = I('.48'), I('.6')
assert sqrt(disk**2+split**2)+disk < R
assert I('5.3')*H/(disk*ell)**2 < I('.0047')
assert 2*I('5.3')*H/(split*ell)**2 < I('.0047')
assert I('5.3')*H < I('5.4e-10')
assert 2*I('.5846')*H < I('1.2e-10')
base_der = I('1.01')*J0+I('3e-27')+tilt+4*quad
assert base_der+I('5.3')*H < I('1.04e-7')
assert base_der+I('5.3')*J/disk < I('1e-6')
assert base_der+I('.55')*J < I('1.6e-7')
assert I('1.04e-7')*I('1.58')/I('.13') < I('1.3e-6')
assert I('1e-6')*I('1.58')/I('.13') < I('1.3e-5')
assert I('1.3e-6')+band_cost+I('5.4e-10') < I('.008')*ymin
assert I('1.3e-6')+I('1.2e-10') < (I('.008')-M/2)*ymin
assert I('1.3e-5')+band_cost+I('.0047') < I('.008')
assert I('1.3e-5')+M+I('1.2e-10') < I('.008')
assert I('1.04e-7')/I('.77')+I('.14')*ymin**2 < 2/pi*(1-exp(-2*bstar))
assert I('.13') < pi/24-I('.006')*rad**2
assert pi/24+I('.006')*rad**2 < I('.14')

# Continuation past depth 2. Bound both the curvature and the joins.
axis = I('1.6e-7')
assert pi*axis < I('6e-7')
small = I('.00012')
assert small/ell+disk < R
assert 2*I('5.3')*H/(disk*ell)**2 < I('.0031')
co, si = trig(pi/40)
assert I('1.05')*si/co < I('.09')
assert 8/pi*(2/I('3.9')**2+2/(4*I('3.9'))) < 1
ratio = small/I('.1')
assert I('.090001')/I('.1')*(1/(1-ratio)**2-1) < I('.003')
assert I('.003')+I('1e-5')+I('.0031')+4*band_cost+2*quad < I('.05')
assert I('.016')-I('1.3e-5')-band_cost-I('.0047') > I('.003')
assert I('.016')-I('1.3e-5')-M-I('1.2e-10') > I('.003')
reach = I('1e-6')
assert I('.2')*reach > axis
assert I('.0001')+reach < small
assert (axis+I('.30')*reach)*reach < I('1e-12')
assert I('.003')*I('.0001')**2 > 2*I('1e-12')
origin = I('6.5e-14')
assert axis**2/I('.4') < origin

# Explicit constant in (9), bottom-line decay, and contradiction.
assert I('3.2')*sqrt(bstar) < rad
assert I('.13')*I('3.2')**2 > 4/pi
assert sqrt(bstar)+I('3.2')*I('.79')*2/pi < 2
bottom = I('9e-10')
assert 2*tilt-4*quad-I('.5846')*H > bottom
assert 2*(D+2*bstar*sqrt(bstar))+origin < bottom
saving = I('.434')*H
assert bottom > saving > I('4.318e-11') > 2*D+origin
print("physical saving, required, margin", saving, 2*D+origin, saving-2*D-origin)
print("D, absolute improvement in base", D, sqrt(exp(1)/(2*pi))*(1-exp(-D)))
print("All density comparisons passed.")

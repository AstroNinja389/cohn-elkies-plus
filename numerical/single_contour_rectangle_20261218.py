"""Exact scalar checks for the single-rectangle proof, Section 7.

The deep contour estimate is an input. Only the Python standard library
is used. All decisions are made on rational numbers.
"""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled.")


def atan_bounds(x):
    lo = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(16))
    return lo, lo+x**33/33


# Machin's identity and alternating series.
P = F('3.14159265358979323846')
Q = P+F('1e-20')
a, b = atan_bounds(F(1, 5))
c, d = atan_bounds(F(1, 239))
assert P < 16*a-4*d < 16*b-4*c < Q


def exp_lower(x):
    assert 0 <= x <= 16
    return sum(x**j/factorial(j) for j in range(81))


def exp_upper(x):
    return exp_lower(x)+2*x**81/factorial(81)


# Crude bound on s >= 3.64. Put r = exp(-3.64*pi/2) rounded upwards.
L, R = F('3.64'), F('6.25')
Z = P/2
r = 1/exp_lower(L*Z)
assert L*r/(1-r*r) < F('.03')
assert F(1, 4)/F('.97') < F('.26')
assert 8 > (F('.90')*Q)**2
growth = (2*L*r*(1+F('.26')*L**2)/(1-r*r)**2
          + L*r*r/2*(L*(3-r*r)/(1-r*r)**2+1/(Z*(1-r*r))))
assert growth < F('.2') < F('1.35')*2/Q


def first(s):
    return 245-500*(s-F('4.5'))


def second(s):
    return 61-104*(s-F('5.25'))


# Section 6 checks the maximum of these two affine functions directly.
assert max(first(L), second(L)) <= 675
assert max(first(R), second(R)) <= 0


def correction(x):
    # Harmonic extension from the two vertical sides.
    total = 0
    for z, m in [(L, 675), (R, 0)]:
        v = 125000/z**2
        q = 1/exp_lower(2*P*abs(x-z))
        total += 2/P*((v+m-4*v/Q**2)*q+(v+m)*q*q/(1-q))
    return total


lo, hi, peak = F('4.6'), F('4.7'), 958
area = peak*(hi-lo)
eps = F('.00005')
assert area == F('95.8')
assert peak/(10*exp_lower(F(10))**10) < F('1e-40')
for x, line, C, fee in [(F('4.3'), first, 65, 255),
                        (F('5.3'), second, F('3.3'), 74)]:
    c = correction(x)
    assert c < C
    assert x+lo-eps > 8
    a, b = abs(x-lo)-eps, abs(x-hi)-eps
    assert min(a,b) > 0 and (x-lo)*(x-hi) > 0
    cost = area/P*(1/(a*b)+F(1,64))
    assert cost < fee and 2*line(x)-2*Q*C-fee > 15
    print('join', float(x), 'sine coefficient', float(c), 'cost/depth', float(cost))

# Lower edge, split at 5.2. The second affine lower bound is decreasing.
assert area/P*(2+F(1,128)) < 62 < second(F('5.2'))-1
gap = F('5.2')-hi-eps
assert area/P*(F(1,2)/(gap**2+F(1,4))+F(1,128)) < 32 < second(F('5.3'))-1

jlo = peak*(1/exp_upper(lo*Q/2)-1/exp_lower(hi*P/2))/10**6
jhi = peak*(1/exp_lower(lo*P/2)-1/exp_upper(hi*Q/2))/10**6
assert F('1.0133436e-7') < jlo < jhi < F('1.0133437e-7')
print('J0', float(jlo))
print('All one-rectangle checks passed.')

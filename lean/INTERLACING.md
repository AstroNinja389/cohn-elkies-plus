# An explicit interlacing sequence for the quantitative exponent

Theorem `Quantitative.Lambert.finite_choice` in
[StrongLambertFinite.lean](StrongLambertFinite.lean) supplies finite
interlacing data for every required correlation and rate.
For the final packing bound, [`Lambert.graph_grid`](StrongOrbitCertificate.lean)
chooses the truncation level to be positive and constructs the kernels
from the [matrix theorem](OpenMetric20.lean). This bypasses the
`FiniteRate` hypothesis of the intermediate theorem `finite_bound`.

## Parameters

The finite interlacing construction of Chapter 2 of
[Ten Advances in Mathematics and Theoretical Computer Science](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=60)
suggests the following parameters.

For a positive real parameter $\lambda$, take ambient parameters
$a_j=1/(\exp(2(2j+1)\lambda)-1)$ and stabilizer parameters
$b_j=1/(\exp(2(2j+2)\lambda)-1)$ for $j=0,1,\ldots$.
Put $t_i=(2i+1)\lambda$ and $u_j=(2j+2)\lambda$. Under the map
$x(a)=a(1+a)$ the nodes become $x_i=1/(4\sinh^2 t_i)$ and
$y_j=1/(4\sinh^2 u_j)$.

## Finite truncation

Write $W_i=\cosh t_i/\sinh^2 t_i$. At each $y_j$ the identity
$$
\frac{W_i}{y_j-x_i}=2\sinh u_j\left(\frac1{\sinh(t_i-u_j)}-\frac1{\sinh(t_i+u_j)}\right)
$$
gives $\sum_{i\ge0}W_i/(y_j-x_i)=0$ by cancellation. The first
$j+1$ negative terms cancel by reflection and the remaining boundary
terms tend to zero.

Keep $x_0,\ldots,x_N$ and move all the weight at $x_i$ for $i>N$
to $x_N$. Call the new weights $r_i$. For $j<N$,
$$
\sum_{i=0}^N \frac{r_i}{y_j-x_i}\ge 0,
$$
since $x_i<x_N<y_j$ for all omitted indices. Thus the rational
function $\sum_i r_i/(y-x_i)$ has a zero in $[y_j,x_j)$.
Use this zero as the new stabilizer node. The parameter $b_j$ can
only increase, so subtracting its entropy can only lower the cost.
This gives exact finite interlacing data without estimating an
infinite product of residues.

The cost is bounded above by a sequence with limit
$$
F=\sum_{j\ge0} [H((2j+1)\lambda)-H((2j+2)\lambda)],\qquad
H(t)=2t/(\exp(2t)-1)-\log(1-\exp(-2t)).
$$
Here $H$ is the usual entropy $(1+a)\log(1+a)-a\log a$
evaluated at $a=1/(\exp(2t)-1)$. The weighted average of
$2\sqrt{x_i}/(1+2a_i)=1/\cosh t_i$ tends to $1-B/A$ where
$$
A=\sum_{j\ge0}\frac{\cosh((2j+1)\lambda)}{\sinh^2((2j+1)\lambda)},\qquad
B=\sum_{j\ge0}\frac{1}{1+\cosh((2j+1)\lambda)}.
$$
The squared radius is $X=A/(2B)$.

## Lambert series

Use $V(t)=\sum_{n\ge1}n/(\exp(nt)-1)$ and
$U(t)=\sum_{n\ge1}\log(1-\exp(-nt))$. Expanding and selecting parities gives
$$
A=2(V(\lambda)-3V(2\lambda)+2V(4\lambda)),\quad
B=2(V(\lambda)-5V(2\lambda)+4V(4\lambda)),
$$
$$
F=2\lambda(V(2\lambda)-4V(4\lambda))-U(2\lambda)+2U(4\lambda).
$$
Use the transformation formulas
$$
V(t)=1/24+\pi^2/(6t^2)-1/(2t)-4\pi^2 V(4\pi^2/t)/t^2,\quad
U(t)=\tfrac12\log(2\pi/t)+t/24-\pi^2/(6t)+U(4\pi^2/t).
$$
The first follows from the transformation law for the weight-two
Eisenstein series and the second from that for the modular discriminant.
Both proofs use Mathlib.

Write $P=\pi^2/(2\lambda)$, $x=e^{-2P}$, $V_i=V(2iP)$, $U_i=U(2iP)$.
The cancellation above gives
$$
A_0=1-8(V_1-6V_2+8V_4),\quad B_0=1-8P(V_1-5V_2+4V_4),
$$
$$
A=P^2 A_0/(2\pi^2),\quad B=P B_0/\pi^2,\quad X=P A_0/(4 B_0),
$$
$$
F=\tfrac12(1+\log(P/(2\pi)))+4P(V_1-V_2)+2U_1-U_2 .
$$
Thus the excess over $\tfrac12\log(2eX/\pi)$ is
$$
g=4P(V_1-V_2)+2U_1-U_2-\tfrac12\log A_0+\tfrac12\log B_0.
$$
For $P\ge2$ target $8X\le 2P(1-7.55x)/(1-8Px)$ and
$g\le2x+(4+18P-14.5P^2)x^2$. The three starting parameters 2, 3.2 and
4.04 suffice for the thresholds 0.61, 0.83 and 1.02. Continuity and
unboundedness suffice for selecting the parameter, using the boundary
of the open set where the correlation strictly exceeds the required
value. Strict monotonicity of $X$ is unnecessary. For squared radii
below 0.61 no restriction on the excess is needed.

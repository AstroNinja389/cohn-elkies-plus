# Guide to the Lean files

The [replay instructions](../README.md#reproducing-the-checks) apply to both groups. The notation and equation numbers in the first group follow *An exponential improvement on the Cohn–Elkies bound*. The two proofs of the Gaussian energy estimate use equivalent identities. The paper uses Plancherel, and the Lean files evaluate the inner products of two families of Gaussians.

## Short paper

* [ShellChoice.lean](ShellChoice.lean), `GaussianPacking.ShellChoice.exponential_shell_choice`, selects the same observation for three bounds. Write $M$ for shell mass, $A$ for the phase modulus, and $\tau$ for the exceptional pair probability. Given $r\ge1$, if the four integrals of $M,M^2,M^2A,M^2\tau$ are respectively at most $1$, at most $e^r$, at least $e^{-r}$ and at most $e^{-(4k^2+4)r}$, then some observation has $M,A\ge e^{-4r}$ and $\tau\le e^{-r} A^{k^2}$. The integrability, range and moment assumptions are explicit. This gives a finite version of the choice in the proof of Proposition 3 with no condition on the total observation mass.

* [FiniteEnergy.lean](FiniteEnergy.lean), `PackingFinite.distance_to_energy`, proves the finite inequality underlying (5). It starts from the squared-distance phase of a finite probability distribution in a finite-dimensional real inner product space. It forms sums of $k=2m$ independent samples with balanced signs, permits an arbitrary restriction on the tuples, and retains their original weights. It uses [Amplification.lean](Amplification.lean) and [GaussianCS.lean](GaussianCS.lean). The latter constructs the two families in complex $L^2$ and evaluates their inner products using Mathlib's Gaussian Fourier integral.
* [Obstruction.lean](Obstruction.lean), `PackingFinite.cancellation_of_count`, combines this result with [ShortClosing.lean](ShortClosing.lean). Put $X=P^2$, $u=\pi/(4Xk)$, $Q=(t^2+u^2)/(2u)$ and write $n$ for the dimension. Let $A$ be the modulus of the original distance phase average, $p$ the mass discarded from one tuple law, $D\ge0$ the allowed excess of the retained squared radii over $n/(4\pi u)$, and $\mathcal E$ the retained Gaussian energy. Then

$
 A^{k^2}\le 2p+(eQ/t)^{n/2}e^{2\pi uD}\mathcal E.
$

For $C\ge0$, $X\ge\max(4,600C)$, $e^{2X}\le k\le2e^{2X}$, $b=\tanh(2Xb)>0$ and $1/2\le t\le b+e^{-4X}/4$, **assuming**

$
 \mathcal E\le\exp\left(n\left[-\tfrac12\log(e/(2u))
      +CX(e^{-16X/3}+ke^{-32X/5})\right]+B\right)
$

gives

$
 A^{k^2}\le2p+\exp(B+2\pi uD-ne^{-4X}/8).
$

Here $B$ is the total additive log error. The count assumption is (6) with explicit error parameters. Proving that estimate for the actual tuples is a separate task.
* [Classes.lean](Classes.lean), `PackingFinite.cancellation_of_cells`, replaces the full energy hypothesis by a local count. Put $g=-\frac12\log(e/(2u))+CX(e^{-16X/3}+ke^{-32X/5})$. For a fixed retained target sum $W$, partition the retained tuples with $\|U-W\|^2\le n/(\pi^2 X^2)$ into at most $J$ classes. Here $U,W$ are in the original units, before division by $R$. If every single sample has weight at most $a_*$ and every class $S$ satisfies

$
  |S| a_*^k e^{-\pi Q\|U-W\|^2}\le e^{ng+B}\quad (U\text{ from any tuple in } S),
$

then, under the frequency conditions above with $X\ge300$, $B\ge0$ and the same radius excess $D$,

$
 A^{k^2}\le 2k^2\tau+(J+1)\exp(B+2\pi u D-ne^{-4X}/8).
$

Here $|S|$ counts tuples with multiplicity, so equal sums do not merge. The additional unit covers all distant tuples. [Exceptional.lean](Exceptional.lean) proves that the loss in one tuple law is at most $k^2\tau$, even when different slots contain the same point. The argument uses any even $k$ in the interval in the proof of Proposition 3.
* [Projection.lean](Projection.lean), `GaussianPacking.final_three_projection`, handles the exact orthogonal limiting model from the last projection argument for $k\ge32$, $P\ge2$, $\|E\|\le P^{-2}$ and $\|W\|=\|\sum x_i\|$. With $A_1,A_2$ the last two projected **squared** radii, it selects the two sites and an omitted site $z$ together and proves

$
 \log\frac{\max(A_1,A_2)}{\sqrt{A_1A_2}}+
 \log\frac{\|z+E\|}{P}\le\frac{\|E\|^2}{2P^2}.
$

The projection removes the target and all earlier sites.
* [Gram.lean](Gram.lean) proves the finite determinant identities including the effect of replacing the target by the last vector plus displacement. [Ordering.lean](Ordering.lean) selects the last three indices and proves the logarithmic cost of enlarging the smaller radius is at most $v/P^2$ under the stated scalar bounds.
* [Incidence.lean](Incidence.lean) proves the finite two-list bound of Lemma 4 from the two Gram kernels, the separation inequalities and a lower bound on the expected kernel for each counted pair. It includes integration over the common random transformation.
* [DualTail.lean](DualTail.lean), `GaussianPacking.DualTail.dual_of_saddle`, proves eventual positivity of every weighted primitive in (3) from the contour bound, sign up to the endpoint, lower saddle asymptotic and endpoint derivative. It derives the interval of extra mass and an integrable tail estimate.

## What remains outside Lean in the short paper

1. Periodic approximation, normalization and the asymptotic link to the optimal density and the Cohn–Elkies bound.
2. Proposition 2 requires Fourier transformation of the perturbed integral, Poisson summation with dilation averaging, the construction of the perturbation, contour deformations and the uniform saddle estimate, including the value at the origin.
3. Lemma 4 needs the external spherical projection construction and its elliptic asymptotic, the random rotation law and the subharmonic mean calculation. The [OpenAI formalizations](https://github.com/openai/ten-proofs) are relevant prior work. These files do not import a Lean implementation of the sharper spherical input from [Salmon](https://arxiv.org/abs/2610.21263).
4. Proposition 3 still needs the periodic Gaussian moment and concentration bounds used for shell selection, the atom and radius estimates, and the derivation of the per-class cardinality bound from projected spherical incidences. In particular the limiting orthogonal model must be connected to the actual Gram classes with controlled errors. The asymptotic and uniformity arguments remain open in Lean.

## Quantitative paper

The final theorem is [`Quantitative.four_point_bound`](StrongTheorem.lean).
For a short guide to its statement and the definition of the linear program,
see [the quantitative theorem](#the-quantitative-theorem). The sections below
start with the deduction of the density bound and then give proofs of the
estimates it uses.

[Quantitative.lean](Quantitative.lean) uses the notation of *A four-point bound for high-dimensional sphere packing*. The dimension is $d$, and the logarithms are natural. Write

$$
J=1.006\cdot 10^{-7},\qquad
H_*=J\sqrt{96J/\pi^2},\qquad D=2.15\cdot10^{-11}.
$$

The first three results bound the square root and $H_*$ and prove the strict inequality

$$
2D+6.5\cdot10^{-14}
=4.3065\cdot10^{-11}
<4.318\cdot10^{-11}<0.434H_* .
$$

For the remaining statements, $X$ and $Y$ stand for the two sums in Poisson summation, $\rho$ for the number of centers per unit volume, and $W_d$ for the volume of a ball of radius $\sqrt d/(2\pi)$. The hypotheses on the two sums are written in exponential form. For every $\varepsilon>0$, eventually

$$
 |X|\le e^{(-0.434H_*+\varepsilon)d/2},\qquad
 Y\ge e^{(-6.5\cdot10^{-14}-\varepsilon)d/2}.
$$

The theorem `poisson_exponent` shows that these bounds, $X=\rho Y$ and $\rho\ge e^{-Dd}$ imply $0.434H_*\le 2D+6.5\cdot10^{-14}$, a contradiction. The theorem `conditional_bounds` then gives the two limsup conclusions stated in the [repository overview](../README.md).

The theorem above treats packings as abstract indices. The following modules specialize the argument to Euclidean space.

### The geometric reduction

[StrongVolume.lean](StrongVolume.lean) sets $R=\sqrt d/(2\pi)$, the ball radius. With $\sigma=\sqrt{e/(2\pi)}$, it proves $W_d\le\sigma^d$ in each dimension by integrating the Gaussian $e^{-2\pi^2\|x\|^2}$, which is at least $e^{-d/2}$ throughout the ball.

[StrongPacking.lean](StrongPacking.lean) and [StrongDensity.lean](StrongDensity.lean) define a packing as any set of centers in $\mathbb R^d$ at pairwise distance at least $2R$. Its density is the limsup of the fraction of $[-L,L]^d$ covered by open balls as $L\to\infty$. The quantity `optimum d` is the supremum of these densities. All balls meeting the cube have centers in $[-L-R,L+R]^d$. Lean proves that these centers form a finite set and that their translates by $(2L+4R)\mathbb Z^d$ satisfy the separation condition, including translates of the same center. If $\rho$ is their number divided by $(2L+4R)^d$, the covered fraction is at most

$$
W_d\rho(1+2R/L)^d.
$$

For fixed $d$ the last factor tends to one. Thus any strict lower bound on the optimum is exceeded by $W_d\rho$ for a cubic period. [StrongBound.lean](StrongBound.lean) combines this reduction and the Gaussian upper bound with the scalar comparison.

### Poisson summation on a periodic cell

[StrongJacobi.lean](StrongJacobi.lean) proves the shifted Gaussian identity in $d$ dimensions from Mathlib's one-dimensional Jacobi formula, with summability on both sides. [StrongTheta.lean](StrongTheta.lean) averages over all pairs of representatives. For a cubic period of side $l$ and $N$ representatives, the frequency $k\in\mathbb Z^d$ has weight

$$
\frac1{N^2}\left|\sum_{j=1}^N e^{2\pi i k\cdot x_j/l}\right|^2.
$$

The dual sum uses $a=1/(zl^2)$ and the prefactor $l^d(\sqrt a)^d$. The zero frequency and the diagonal are included. The proof of `Cell.gaussian_poisson` works for every $\Re z>0$.

[StrongCertificate.lean](StrongCertificate.lean) defines the real-line curve of §5, including its value at zero. It applies the Gaussian identity pointwise on the curve, multiplies by a common weight and integrates. This proves $X=\rho Y$ before any contour shift. Here $X,Y$ are the real parts of these two weighted integrals.

`Quantitative.strong_certificate` deduces the density estimate from `AnalyticEstimate`. This asks for one weight per dimension giving the two rates above on every sequence of cubic cells with $d\to\infty$ and $\rho\ge e^{-Dd}$. The weight is $\exp((d/2)(H+P))$. The proof below proceeds via `window_certificate`, which separates the two Fourier transforms from the estimate on the sum over centers.

### From radial inequalities to the full Fourier sum

[StrongTests.lean](StrongTests.lean) gives a second sufficient condition, `TestEstimates`. It applies to all cubic cells, without a lower bound on density. This alternative separates the Fourier estimates on the half-line from the estimates that depend on the packing. It does not assume the sign or size of the full Fourier sum.

For each dimension, let $w$ be the main weight, $v$ a comparison weight and $t\ge1$ a dilation. For a squared frequency $x\ge0$ put

$$
G_{w,t}(x)=\Re\int_{\mathbb R} w_d(s)
\left(\sqrt{1/(t^2z(s))}\right)^d
e^{-\pi x/(t^2z(s))}\,ds.
$$

[StrongRadial.lean](StrongRadial.lean) identifies each Fourier coefficient as $G_{w,t}(|k/l|^2)$ times the nonnegative weight above. [StrongCurve.lean](StrongCurve.lean), [StrongAbsolute.lean](StrongAbsolute.lean) and [StrongSpectrum.lean](StrongSpectrum.lean) justify summing the integrals for any measurable weight bounded by $M e^{-b s^2}$ with $b>0$. They give the Poisson formula for every dilation used in the comparison.

[StrongTransfer.lean](StrongTransfer.lean) and [StrongComparison.lean](StrongComparison.lean) combine countably many tests. Choose nonnegative functions $A_i(x)$, supported on $[0,R_i^2]$ and bounded by $K/R_i^d$ with $R_i\ge1$. Suppose that for nonnegative $T_{ij},c_i$,

$$
A_i(x)\le G_{v,t_i}(x)+\sum_j T_{ij}A_j(x)\quad(x\ge0),
\qquad -G_{w,1}(x)\le\sum_i c_i A_i(x)\quad(x>0).
$$

The row sums of $T$ are at most $1/2$ and $\sum_i c_i\le\exp(-2\cdot10^{-10}d/2)$. The proof bounds the supremum of the weighted sums of the $A_i$ by twice the upper bound for the comparison sums. A lattice point count proves this supremum is finite for each cell. The argument accounts for all negative contributions simultaneously.

[StrongSaddle.lean](StrongSaddle.lean) proves a uniform lower bound for the real part of a complex integral. When $-as^2\le\Re\phi(s)-A\le-bs^2$ and $|\Im\phi(s)|\le C|s|^3$, with $a,b>0$, the bound at scale $r>0$ is

$$
\Re\int e^{r^2\phi(s)}ds\ge
\frac{e^{r^2 A}}r\left(\sqrt{\frac{\pi}{a}}-
\frac Cr\int |u|^3 e^{-bu^2}du\right).
$$

[StrongOrigin.lean](StrongOrigin.lean) proves the zero-frequency estimate from these bounds on a shifted contour, the local quadratic estimate and a bound on the remainder. It also checks the normalization at frequency zero for every nonempty cell.

The dimension cutoff in `finite_gap` absorbs a constant in an exponential comparison. The packing theorem is asymptotic and gives no explicit dimension cutoff.

### Constructing the comparisons from one interval

[StrongScaling.lean](StrongScaling.lean) proves that a dilation $t\ge1$ of a cell gives another legal cell. It also proves
$$
r^d G_{v,t}(r^2)=U_v(r/t),\qquad U_v(r)=r^d G_{v,1}(r^2).
$$
Here $r$ is a radius and $G$ takes a squared radius. The factor $dV_d$ in the paper can be absorbed into the constants below.

[StrongWindows.lean](StrongWindows.lean) constructs the entire family of tests from the following scalar bounds. Set $E=\exp(-2\cdot10^{-10}d/2)$. Take $1\le l\le b$, $q>1$ and $0<m\le M$. The required signs are $G_{w,1}(r^2)\ge0$ for $0<r<l$ and $G_{v,1}(r^2)\ge0$ for $0\le r<bq$. Require

$$
\begin{aligned}
U_v(r)&\ge m &&(l\le r<bq),\\
U_v(r)&\ge M &&(b\le r<bq),\\
-U_w(r)&\le E\,2^{-n-1}m &&(r\ge lq^n),\\
-U_v(r)&\le 2^{-n-2}M &&(r\ge bq^{n+1})
\end{aligned}
$$

for every integer $n\ge0$. The two tail bounds are one-sided, so a positive value of the transform costs nothing.

Use $t_i=q^i$. On $[l,bq)$ set $A_0(r^2)=m/r^d$. For $i\ge1$ set $A_i(r^2)=M/r^d$ on $[bq^i,bq^{i+1})$. Extend each function by zero. Every $r\ge l$ belongs to exactly one of these intervals. On interval $j>i$, the negative part of the $i$th test is bounded by $2^{-(j-i+1)}A_j$. These coefficients sum to $1/2$ over $j>i$. For the main transform the coefficients are $E2^{-j-1}$, with sum $E$. This proves both infinite comparisons, including the endpoints.

The hypothesis `WindowEstimates` of `window_certificate` collects the scalar bounds, two measurable Gaussian-decaying weights, a local contour estimate at frequency zero, and

$$
\operatorname{physical}(w,p)\le e^{-4.31\cdot10^{-11}d/2},\qquad
\operatorname{physical}(v,p)\le e^{10^{-11}d/2}
$$

for every cubic cell $p$ in all sufficiently large dimensions. The dilation lemma supplies the estimate for all scales from the second inequality. [StrongAbsoluteTheorem.lean](StrongAbsoluteTheorem.lean) proves `quantitative_windows`, which supplies these estimates simultaneously.

### From four-point counts to the off-diagonal theta estimate

The theorem [Quantitative.FourPoint.off_diagonal](StrongOffDiagonal.lean) is a finite-dimensional version of the reduction in §§4 and 6. It applies to every nonempty cubic periodic cell. Take $z=a-i\omega$, $a>0$, and $t=\tau>0$. Put $\lambda=d/2$, $\alpha=\alpha(a,r)$ and $Q=(t^2+\alpha^2)/(2\alpha)$, with $\alpha(a,r)=a(2r-1)(1+r)/(r(3+r))>0$. Take $r>0$ and set

$$
V=\tfrac12\log(8a)+\tfrac12\log r-\tfrac32\log(1+r)+\tfrac72\log((3+r)/4).
$$

The partition uses $2(N+1)$ groups, including the two tails. Its retained range for $y=4\pi a\|x-s\|^2/d$ has endpoints $l=1-\mathrm{left}$ and $h=1+\mathrm{right}$. The paper uses $e^{-1/4}$ and $e^{1/4}$. Set $f(y)=y-1-\log y$. Assume the real theta estimate $(a/y)^\lambda\Re\Theta(a/y)\le S$ for $l\le y\le h$, where $S\ge1$. Under the counting hypothesis below, for any

$$
c\ge\max\left\{-f(l),-f(h),
  \tfrac14\log(Q/t)+\tfrac12\left(V+\delta+\tfrac5{2N}\right)\right\},
$$

Lean proves, for every real $H$,

$$
e^{\lambda H}|\Theta(z-it)-1|
\le 2[2(N+1)]^2 S
\exp\{\lambda[H-\log a+\log(|z|/a)+c]\}+e^{\lambda H}.
$$

**Counting hypothesis.** `Quadruples` in [StrongCounting.lean](StrongCounting.lean) is a statement about one finite set of $n$ separated centers at a time. For a retained node $y$, each scaled squared radius differs from $y$ by at most $1/N$. Assign $b$ labels to differences and $k$ labels to ordered pairs of differences. Count only pairs with the same difference label. For any one of the resulting classes $A$ and any member $(U,U')$ of it, require

$$
 b^2 k |A| \le n\exp\{d[\mathcal L(w,r,Y,Z)+4QH_0/\pi+\delta]\}.
$$

Here $Z=\pi^2(\|U\|^2+\|U'\|^2)/(8d)$, $H_0=\pi^2\|U-U'\|^2/(4d)$, $Y=\pi y/(4a)-Z$ and $w=\pi(3+r)/(16a(1+r))$. This form includes multiplicity and uses the mean of the two squared lengths. [StrongStationary.lean](StrongStationary.lean) proves the cancellation of $Y,Z$ exactly for the model $\mathcal L$ in §3. [StrongExponent.lean](StrongExponent.lean) converts the resulting exponent and the Gaussian normalization to the bound above.

**Proof in Lean.** [StrongBilinear.lean](StrongBilinear.lean) and [StrongFourPoint.lean](StrongFourPoint.lean) treat groups with different distributions, using two common library modules, [Amplification.lean](Amplification.lean) and [GaussianCS.lean](GaussianCS.lean). [StrongBlocks.lean](StrongBlocks.lean) uses the triangle inequality before squaring to avoid counting differences from distinct bands. [StrongLocal.lean](StrongLocal.lean) keeps the original Gaussian weights. [StrongMoments.lean](StrongMoments.lean) uses $x^5\le((3x+x^2)/4)^4$ for $x\ge0$ to combine interpolation with the averaging step.

[StrongLocalization.lean](StrongLocalization.lean) and [StrongGaussianMoments.lean](StrongGaussianMoments.lean) compute Gaussian integrals over all of Euclidean space for a finite set. [StrongGroups.lean](StrongGroups.lean) and [StrongThetaEstimate.lean](StrongThetaEstimate.lean) sum over the parts of the partition. [StrongMesh.lean](StrongMesh.lean), [StrongRate.lean](StrongRate.lean) and [StrongSubdivision.lean](StrongSubdivision.lean) construct the partition and prove the tail estimates. [StrongBoxes.lean](StrongBoxes.lean) and [StrongPeriodic.lean](StrongPeriodic.lean) pass to a periodic packing by taking finite boxes of translates. Each displacement has a relative multiplicity tending to one. Absolute convergence justifies the limit.

The next sections derive the counts and the real theta estimate from spherical bounds. The contour argument then turns the cancellation estimate into the physical estimate in `WindowEstimates`.

### The second count in the small-deficit range

[StrongMixed.lean](StrongMixed.lean) proves `Quantitative.Angle.mixed_count`. This is the §3 estimate

$$
 T-MH \le \mathcal L(w,r,Y,Z)+4.40\exp(-8T_*),
 \qquad T_*=w(1+2r)/(1+r).
$$

It takes the inequality from (8) with zero last projection cost as an input **only when the angular conditions hold**. It proves those conditions from the geometry, the bounds $0.92\le r\le1$, $w\ge0.75$, $M\ge1/(2w)$ and the strict deficit bound $D_0<0.021$. It also assumes the three estimates on the spherical code remainder in `Remainder`, whose argument is squared radius.

[StrongAngle.lean](StrongAngle.lean) and [StrongProjection.lean](StrongProjection.lean) prove the angle bound by scalar trace and determinant inequalities. [StrongTaylor.lean](StrongTaylor.lean) and [StrongOptimization.lean](StrongOptimization.lean) control the loss using the smaller diagonal entry of the projected Gram matrix. This avoids diagonalizing that matrix.

The first count, the alternative and (8) are treated below. The spherical kernels are constructed at the end of the proof.

### Two codes with different angular cutoffs

[StrongMixedIncidence.lean](StrongMixedIncidence.lean) proves `Quantitative.Code.two_codes`, an explicit finite version of (3) and its corollary for (8). Take dimension $d=2m+4$. Suppose two lists have sizes $N_i$, and inner products within each list are at most $a_i\in(0,1)$ off the diagonal. There is no separation requirement between lists. Let $I$ count pairs across the lists with absolute inner product at least $c$, where $0\le c\le\min_i a_i$.

For each list assume a continuous nonnegative zonal Gram kernel $B_i$ of finite rank, with spherical mean one and diagonal bounded by $D_i$. Assume $(t-a_i-\gamma_i) B_i(t)$ is positive semidefinite for some $\gamma_i>0$. Put

$$
\varepsilon=\frac{1}{10(m+1)},\qquad
R_i=\frac{1-a_i}{\gamma_i}D_i,\qquad
U_i=\frac{8R_i}{\varepsilon\gamma_i}+(1+1/a_i)D_i .
$$

Under the sphere integration hypotheses in [StrongSphere.lean](StrongSphere.lean), Lean proves

$$
\left(\frac{I\varepsilon\min_i\gamma_i}{4(1-c^2)^m}\right)^2
\le N_1 U_1 N_2 U_2,\qquad
\left(\frac{I\varepsilon\min_i\gamma_i}{4(1-c^2)^m}\right)^2
\le R_1 U_1 R_2 U_2 .
$$

The formal proof uses a polynomial in place of the unbounded inverse density. It is a positive multiple of

$$
A_n(t)=\left(\sum_{j=0}^{n-1}t^{2j}\right)^m.
$$

[StrongTruncation.lean](StrongTruncation.lean), [StrongLatitude.lean](StrongLatitude.lean) and [StrongCutoff.lean](StrongCutoff.lean) prove the pointwise upper bound and the lower bound on an interval of length $\varepsilon$, uniformly in both coordinates, provided $n\varepsilon^2(1-\max_i a_i^2)\ge1$. [StrongSlice.lean](StrongSlice.lean) integrates in the equatorial coordinate and [StrongConditional.lean](StrongConditional.lean) uses the first moment of $B_i$ to finish the comparison.

[StrongSpan.lean](StrongSpan.lean), [StrongAverage.lean](StrongAverage.lean), [StrongPolynomial.lean](StrongPolynomial.lean) and [StrongSmoothing.lean](StrongSmoothing.lean) prove the matrix inequalities for the smoothed kernel using finite-dimensional spectral theory. [StrongMean.lean](StrongMean.lean) treats the constant component. [StrongSmoothedCode.lean](StrongSmoothedCode.lean) combines the pointwise and matrix bounds. [StrongKernel.lean](StrongKernel.lean), [StrongIncidence.lean](StrongIncidence.lean) and [StrongTwoCodes.lean](StrongTwoCodes.lean) prove the two-list counting inequalities.

[StrongCodeBound.lean](StrongCodeBound.lean) proves `Quantitative.Code.sphere_incidence` for actual unit spheres in real inner product spaces of dimension $2m+4$. It discharges all sphere integration hypotheses in the preceding statement. In particular, [StrongPrefactor.lean](StrongPrefactor.lean) isolates a constant $C$ depending only on the two cutoffs and gaps such that

$$
I\le C(m+1)^2 D_1D_2(1-c^2)^m .
$$

[StrongSurface.lean](StrongSurface.lean) normalizes spherical measure and proves its invariance. [StrongFrame.lean](StrongFrame.lean) and [StrongReflections.lean](StrongReflections.lean) construct coordinates for a pair of unit vectors and show that reflection changes the sign of the necessary odd moments. [StrongMomentLaw.lean](StrongMomentLaw.lean), [StrongRotation.lean](StrongRotation.lean) and [StrongEquator.lean](StrongEquator.lean) show that the transverse moments satisfy the same recurrence as those of the density proportional to $(1-z^2)^m$. [StrongExpansion.lean](StrongExpansion.lean) and [StrongLaw.lean](StrongLaw.lean) deduce the two-coordinate integral for the smoothing polynomial, including coincident and antipodal directions.

The two kernels used here are obtained from the same family of estimates, applied at the two cutoffs.

### Counting original quadruples in a neighborhood of a Gram matrix

[StrongGramClass.lean](StrongGramClass.lean) proves `Quantitative.Code.mixed_class` for dimension $d=2m+4$. For an injectively indexed family of ordered quadruples $(a,b,c,d')$, require that the distinct values in each individual position have separation at least one. Let $G$ be a target Gram matrix. Assume the three leading squared lengths are $Y+Z$, and the entries for $(a,b),(a,c),(b,c)$ are $Z-Y,C+D,C-D$, respectively. Assume the last residual is small, in the precise sense that some real vector $u$ with $u_4=1$ satisfies $u^T G u\le1/2$. This formulation works at singular matrices.

Under the geometric hypotheses of `mixed_count` above, the spherical kernel existence assumption `SphereRates` and the scalar inequalities `Remainder`, the result is as follows. For each $\eta>0$ there is a neighborhood of $G$ such that in every sufficiently large even dimension, if **all** the Gram matrices are in that neighborhood,

$$
\#\{(a,b,c,d')\}
\le \#\{c\}\exp\!\left(d[\mathcal L+MH+4.40e^{-8T_*}+\eta]\right).
$$

[StrongCodeLimit.lean](StrongCodeLimit.lean) and [StrongMixedLimit.lean](StrongMixedLimit.lean) treat the limiting exponents. [StrongOdd.lean](StrongOdd.lean), [StrongMarginal.lean](StrongMarginal.lean) and [StrongStrip.lean](StrongStrip.lean) derive a latitude band estimate. [StrongPolarCap.lean](StrongPolarCap.lean), [StrongRightAngle.lean](StrongRightAngle.lean) and [StrongSmallBall.lean](StrongSmallBall.lean) show that the last list costs at most $e^{\eta d}$ under small errors of separation and squared radius. That step is **unconditional** and does not use external spherical code bounds.

[StrongThin.lean](StrongThin.lean), [StrongFibers.lean](StrongFibers.lean) and [StrongUniform.lean](StrongUniform.lean) combine the estimates on the projected lists. [StrongGramForms.lean](StrongGramForms.lean) and [StrongPinned.lean](StrongPinned.lean) transfer the count to the original quadruples. The two lists use fixed translations by multiples of $c$. The last list uses the linear combination specified by $u$. In each list the relevant differences are unchanged.

### Proposition 1 and Appendix A

[StrongFourCenters.lean](StrongFourCenters.lean) proves `Quantitative.Code.proposition_one`. Suppose four vectors have squared norm $x>0$, the sums of the first and last pairs both have squared norm $4Z$, and the difference of these sums has squared norm $4H$. Let $G$ be their Gram matrix. For $0.92\le r\le1$, $w\ge0.75$, $M\ge2$ and $\eta>0$, there exist a neighborhood of $G$ and a position $k$ such that in every sufficiently large even dimension $d$, every family as above in that neighborhood satisfies

$$
\#\{\text{quadruples}\} \le
\#\{\text{distinct entries in position }k\}\,
\exp\left(d\left(\mathcal L+MH+4.4e^{-8T_*}+\eta\right)\right).
$$

Here $\mathcal L$ uses $Y=x-Z$ and $T_*=w(1+2r)/(1+r)$. In particular $M=4Q/\pi$ is covered when $Q\ge1.6$. The center of the neighborhood may be singular. The argument uses three spherical estimates.

* `KLRate` asks for the Kabatiansky–Levenshtein bound only for squared radii $1/2<x\le0.75$. Its parameter is $t$ with $x=1/2+t/(1-t)^2$.
* `SphereRates g` asks for positive definite kernels as in §2.
* `Remainder g` asks for the first, second and fourth exponential bounds in (5).

[StrongShellRate.lean](StrongShellRate.lean), [StrongSuccessive.lean](StrongSuccessive.lean) and [StrongFirstClass.lean](StrongFirstClass.lean) prove the first count by choosing successive entries. [StrongOrthogonal.lean](StrongOrthogonal.lean), [StrongArea.lean](StrongArea.lean), [StrongResiduals.lean](StrongResiduals.lean) and [StrongOrdered.lean](StrongOrdered.lean) justify the projections and the estimates on the last two squared residuals $B,C$, including $BC\le4HY$. [StrongBalance.lean](StrongBalance.lean) gives the ordering needed for the second count.

[StrongScalar.lean](StrongScalar.lean) proves the alternative of Appendix A from the six one-variable bounds in [StrongEnvelope.lean](StrongEnvelope.lean). Two simplifications avoid a minimization and the numerical subdivision of the interval $[0.5,0.62]$.

* [StrongTangent.lean](StrongTangent.lean) and [StrongSecondLength.lean](StrongSecondLength.lean) give $D_0\ge f(B/0.75)+0.04875-0.055(B/0.75)$ for $0.5\le B\le0.75$. [StrongHarmonicMean.lean](StrongHarmonicMean.lean) proves $f(y)+f(z)\ge 2f(1/k)$ when $1\le k\le2$ and $2kyz\le y+z$. The proof applies $\log u\le u-1$ to $ky,kz$ if $y+z\le2/k$ and to their product otherwise.
* [StrongKLLine.lean](StrongKLLine.lean) applies a single tangent to $\log(1/t)$ at $10.24$. It gives the upper bounds $0.4545(x-0.5)$ up to $0.62$ and $0.05517+0.72(x-0.62)$ from $0.62$ to $0.75$ for the KL formula. [StrongRateConstants.lean](StrongRateConstants.lean) and [StrongRates.lean](StrongRates.lean) derive the six bounds. In particular the proof uses $0.0008$ at $x\ge1$ and $0.020$ at $x\ge0.62$, whose sum is still strictly less than $0.021$.

[StrongModel.lean](StrongModel.lean), [StrongFirstLength.lean](StrongFirstLength.lean), [StrongFirstPayment.lean](StrongFirstPayment.lean), [StrongLastResidual.lean](StrongLastResidual.lean) and [StrongLargeResidual.lean](StrongLargeResidual.lean) give the model estimates used by the alternative. [StrongAlternative.lean](StrongAlternative.lean) and [StrongProposition.lean](StrongProposition.lean) combine both counts.

### Uniformity and the theta estimate

[StrongCompression.lean](StrongCompression.lean) represents any four vectors by four vectors in $\mathbb R^4$ with the same Gram matrix. [StrongGramTarget.lean](StrongGramTarget.lean), [StrongGramLocal.lean](StrongGramLocal.lean) and [StrongGramCover.lean](StrongGramCover.lean) give a finite cover on compact parameter ranges, with one tolerance and one dimension threshold. There is no need to choose the representatives continuously.

[StrongLabels.lean](StrongLabels.lean), [StrongSigned.lean](StrongSigned.lean), [StrongSamples.lean](StrongSamples.lean) and [StrongUniformClasses.lean](StrongUniformClasses.lean) assign the labels and bound every class using the actual finite-dimensional exponent of any of its members. [StrongPadding.lean](StrongPadding.lean) and [StrongQuadruples.lean](StrongQuadruples.lean) transfer the result to the original normalization. Odd dimensions use one extra coordinate, whose cost is absorbed in the error.

[StrongGeometricTheta.lean](StrongGeometricTheta.lean) proves `geometric_theta`. Take any compact set of admissible $(x,w,r,M)$ and any $\eta>0$. For every sufficiently fine subdivision and all sufficiently large dimensions, the off-diagonal theta estimate above holds with
$$
\delta=4.4\exp(-8T_*)+\eta
$$
whenever the parameters along the retained range belong to that compact set. This uses exactly the three spherical hypotheses listed above, the real theta bound and the stated scalar conditions on the contour. The labels and the counts are conclusions here.

### Real theta and the combined cancellation estimate

[StrongMeanPairs.lean](StrongMeanPairs.lean) and [StrongPhysicalPairs.lean](StrongPhysicalPairs.lean) prove the mean pair bound from `Remainder` and `SphereRates`. For fixed $T\ge1$ and $\eta>0$, all sufficiently large $d$, every finite separated list of $N$ points in the original normalization and all $1\le t\le T$, the number of ordered pairs at squared distance at most $td/\pi^2$ is at most $N\exp(d(L(t)+\eta))$. This includes identical indices.

[StrongOneList.lean](StrongOneList.lean) and [StrongAnnular.lean](StrongAnnular.lean) retain the actual list size in (3). [StrongLens.lean](StrongLens.lean), [StrongLensVolume.lean](StrongLensVolume.lean) and [StrongObservation.lean](StrongObservation.lean) use two displaced smaller balls to bound the part of a midpoint ball outside the intersection of two thin annuli. [StrongHitCount.lean](StrongHitCount.lean) and [StrongTranslateCount.lean](StrongTranslateCount.lean) integrate the pair count over translations.

[StrongRealTheta.lean](StrongRealTheta.lean) proves (4) uniformly on every compact subinterval of $(0,\infty)$ under the same two spherical hypotheses. [StrongThetaOrder.lean](StrongThetaOrder.lean) writes the normalized finite theta sum as an integral against a squared Fourier modulus, proving monotonicity on the positive real axis. [StrongRadialWeight.lean](StrongRadialWeight.lean), [StrongRadialBins.lean](StrongRadialBins.lean) and [StrongRadialSum.lean](StrongRadialSum.lean) combine the bounded distance counts with a comparison at half the Gaussian parameter. Monotonicity absorbs the tail before passing to the periodic limit.

[StrongCancellation.lean](StrongCancellation.lean) proves `Quantitative.FourPoint.cancellation_bound` from the three spherical hypotheses listed under Proposition 1. For fixed bounds $0<l\le a=\Re z\le1-L$, $0<L<1$, $0<R\le1$, and admissible parameters in a compact set, put $Q=\operatorname{width}(\alpha,\tau)$ and choose $c$ at least as large as each of
$$
-f(1-L),\qquad -f(1+R),\qquad
\frac14\log(Q/\tau)+\frac12\left(V+4.4e^{-8T_*}\right).
$$
For each $\eta>0$, uniformly for all nonempty cubic periodic packings in sufficiently high dimension,
$$
e^{\lambda H}|\Theta(z-i\tau)-1|\le
\exp\left(\lambda\left[
\max\{H-\log a+\log(|z|/a)+c,H\}+\eta\right]\right).
$$
Here $H$ is real and $\lambda=d/2$. [StrongThetaLoss.lean](StrongThetaLoss.lean) chooses the mesh and absorbs all its costs.

### From theta cancellation to the shifted integral

[StrongPanel.lean](StrongPanel.lean) proves `Quantitative.Rectangle.Curve.panel_bound`. Under the three spherical hypotheses, the scalar hypotheses `Curve H Z` in [StrongThetaCurve.lean](StrongThetaCurve.lean), and the bounds `Perturbation U P` on the strip perturbation $U=P_B$ and full perturbation $P$, every nonempty cubic periodic packing in sufficiently large dimension satisfies
$$
\left|\int_{4.3}^{5.3} e^{\lambda(H(s)+P(s))}
 (\Theta(Z(s))-1)\,ds\right|\le e^{-4.39\cdot10^{-11}\lambda}.
$$
The scalar hypotheses include the analytic continuations of $H,Z$, the lower-edge inequalities of §6, (28), the strip potential estimates and the real-part gap on the three segments. The theorem does not assume any estimate on the integral.

[StrongHolomorphicTheta.lean](StrongHolomorphicTheta.lean) proves holomorphicity in the open right half-plane and the triangle inequality after removal of identical pairs. [StrongDeepCurve.lean](StrongDeepCurve.lean) gives compactness of the lower-edge parameter set. [StrongThetaEdges.lean](StrongThetaEdges.lean) applies the two estimates above uniformly on the rectangle and its lower edge.

The comparison uses an explicit holomorphic function in place of the half-strip sine series. In the units of §7, for an edge at $t$, put $q=e^{-6.283|s-t|}$ and $\theta=6.283y$. Use
$$
0.637(v+m)\arg(1+qe^{i\theta})-\tfrac14 vq\sin\theta
$$
with $(v,m)=(9435,675)$ at the left and $(3200,0)$ at the right. Since $6.283<2\pi$, the logarithm is regular even at the corners. The sum is at most $418y$ on the new left segment and $21y$ on the right. [StrongParabola.lean](StrongParabola.lean), [StrongArgument.lean](StrongArgument.lean), [StrongBarrier.lean](StrongBarrier.lean), [StrongBarrierNumbers.lean](StrongBarrierNumbers.lean), [StrongBarrierAnalytic.lean](StrongBarrierAnalytic.lean) and [StrongBarrierSides.lean](StrongBarrierSides.lean) prove the comparison properties. [StrongRectangle.lean](StrongRectangle.lean) applies the maximum modulus principle after multiplication by a nonvanishing analytic factor. [StrongDeformation.lean](StrongDeformation.lean) proves the segment bounds in (26), and [StrongShiftIntegral.lean](StrongShiftIntegral.lean) uses Cauchy's theorem on the closed rectangle.

### Central estimates and the real parameter at infinity

[StrongThetaComparison.lean](StrongThetaComparison.lean) gives two inequalities for each cubic periodic packing. If $0<a\le b$, then
$$
a^\lambda \Theta(a)\le b^\lambda\Theta(b),\qquad
\Theta(b)-1\le e^{d(a-b)/\pi}(\Theta(a)-1).
$$
The first follows from positivity on the Fourier side. The second uses minimum separation. [StrongGlobalTheta.lean](StrongGlobalTheta.lean) uses the first to extend the real bound to all $0<a\le\pi/2$, with no lower cutoff. It uses the second at $a=\pi/2$ for the central arc. Under the two spherical hypotheses for the real estimate, uniformly for **all** $z$ with $\Re z>0$, all real $h$ and all nonempty cubic periodic packings in sufficiently high dimension,
$$
e^{\lambda h}|\Theta(z)-1|\le
\exp\left(\lambda[h-\log(\pi/2)+1-u+E(u)+\eta]\right),\quad u=2\Re z/\pi
$$
for each $\eta>0$. Here $E(u)=u-1-\log u$ for $u<1$ and zero otherwise. This proves the envelope used in (33) without a second optimization over the distance distribution.

[StrongArcLoss.lean](StrongArcLoss.lean), [StrongArcPhase.lean](StrongArcPhase.lean), [StrongCentralScale.lean](StrongCentralScale.lean) and [StrongLimitingArc.lean](StrongLimitingArc.lean) prove the exact cubic and quartic cancellation and the numerical estimate on the limiting arc. [StrongCentralCurve.lean](StrongCentralCurve.lean) and [StrongArcSlope.lean](StrongArcSlope.lean) use the vertical derivative and a real hyperbolic tangent inequality to localize any positive $E(u)$ near the two endpoints.

[StrongHyperbolicSeries.lean](StrongHyperbolicSeries.lean), [StrongCentralQuotient.lean](StrongCentralQuotient.lean) and [StrongCentralDerivative.lean](StrongCentralDerivative.lean) work with $F(x)=x\coth x$ and $B(x)=1/F(x)$, both defined to be one at zero. They use the order-four exponential expansion to prove
$$
|F(x)-1-x^2/3|\le0.026|x|^4,\qquad
|B'(x)+2x/3|\le0.84|x|^3
$$
on $|x|\le0.004$.

[StrongLocalCurve.lean](StrongLocalCurve.lean), [StrongZExpansion.lean](StrongZExpansion.lean), [StrongPhaseDerivative.lean](StrongPhaseDerivative.lean) and [StrongRadialRemainder.lean](StrongRadialRemainder.lean) give the one-sided fifth-order Taylor estimate for $H-(2/\pi)Z$ on $|w|\le0.005$. In particular the error in the expansion of $r$ can be taken to be $0.007|w|^4$. [StrongCentralTaylor.lean](StrongCentralTaylor.lean) proves the resulting $-0.4352H_*$ upper bound for the limiting rate, given the circle and phase data and the strip potential estimate. The passage to a fixed positive displacement is proved below in [the central perturbation](#the-central-perturbation).

### The analytic involution

[StrongPrimitiveDomain.lean](StrongPrimitiveDomain.lean) and [StrongPathPrimitive.lean](StrongPathPrimitive.lean) construct a primitive by integrating along the imaginary axis and then horizontally. The open domain may include horizontal slits, provided each nonempty horizontal section is an interval containing the axis and the axis section is an interval containing zero.

[StrongOpenStrip.lean](StrongOpenStrip.lean) and [StrongStripPrimitive.lean](StrongStripPrimitive.lean) construct $H$ and $Z$ on $|\Im w|<2$ with $H'=rZ'$ and $\Re H(s)=\log\Re Z(s)$ for real $s$. [StrongHyperbolicParts.lean](StrongHyperbolicParts.lean) and [StrongStripPositive.lean](StrongStripPositive.lean) prove $\Re Z>0$ directly from the hyperbolic formula. [StrongInvolution.lean](StrongInvolution.lean), [StrongDualPrimitive.lean](StrongDualPrimitive.lean) and [StrongClosedStrip.lean](StrongClosedStrip.lean) prove $Z(w^*)=1/Z(w)$ and $H(w^*)=H(w)-\log Z(w)$ and continue the functions across the lower boundary using these identities.

### From the two horizontal lines to the density argument

[StrongHFormula.lean](StrongHFormula.lean), [StrongHBounds.lean](StrongHBounds.lean), [StrongStripVariation.lean](StrongStripVariation.lean) and [StrongStripBound.lean](StrongStripBound.lean) bound $\Re H$ above throughout the closed lower strip. [StrongLineDecay.lean](StrongLineDecay.lean), [StrongLineShift.lean](StrongLineShift.lean), [StrongWeightFamily.lean](StrongWeightFamily.lean) and [StrongFourierFamily.lean](StrongFourierFamily.lean) give the Fourier transform on every horizontal line at depth between zero and two. The input is a holomorphic perturbation $P$ with a quadratic upper bound for its real part.

[StrongThetaOnLine.lean](StrongThetaOnLine.lean), [StrongLineEstimate.lean](StrongLineEstimate.lean) and [StrongTestPhysical.lean](StrongTestPhysical.lean) treat the auxiliary weight $-\delta w^2-2i\delta w$, including the bound in physical space. [StrongTailTangent.lean](StrongTailTangent.lean) uses the tangent to $1+\log x-x$ at $1+4\delta$ to prove the Gaussian tail estimate for the entire range $T\ge 1+4\delta$. [StrongProfileFormula.lean](StrongProfileFormula.lean), [StrongGeometricTail.lean](StrongGeometricTail.lean), [StrongBothTails.lean](StrongBothTails.lean), [StrongShapeWindows.lean](StrongShapeWindows.lean) and [StrongMakeWindows.lean](StrongMakeWindows.lean) sum the resulting tails, given the bounds on the finite interval of frequencies and the lower boundary of the strip.

[StrongConnectedDeformation.lean](StrongConnectedDeformation.lean), [StrongRateDomain.lean](StrongRateDomain.lean) and [StrongCentralIntegral.lean](StrongCentralIntegral.lean) replace an explicit length estimate by connectedness. For two fixed points in one connected component of an open set, the change in a primitive is at most a fixed constant times the uniform derivative bound. [StrongLineSymmetry.lean](StrongLineSymmetry.lean), [StrongSplitIntervals.lean](StrongSplitIntervals.lean) and [StrongPhysicalIntegral.lean](StrongPhysicalIntegral.lean) combine the central interval, the two reflected intervals, the rest of the real line and the diagonal.

[StrongAssembly.lean](StrongAssembly.lean) combines the spherical estimates, the scalar bounds on the rectangle, a perturbation with the required boundary values and the saddle estimates at zero and at the positive frequencies.

### The central perturbation

[StrongCircularArc.lean](StrongCircularArc.lean), [StrongCutAvoidance.lean](StrongCutAvoidance.lean) and [StrongMovingContour.lean](StrongMovingContour.lean) use the horizontal deformation
$$
x+iy \longmapsto (1-2\min(\sigma,y))x+iy .
$$
It fixes both endpoints and avoids the two displaced cuts. Compactness transfers the strict estimate on the limiting arc to all sufficiently small fixed $\sigma>0$.

[StrongSlitRatio.lean](StrongSlitRatio.lean) and [StrongSlitTips.lean](StrongSlitTips.lean) construct the branch of $\zeta$ in (29) and prove continuity at both tips. [StrongSlitAngles.lean](StrongSlitAngles.lean), [StrongSlitArc.lean](StrongSlitArc.lean) and [StrongSlitOrigin.lean](StrongSlitOrigin.lean) give the angle bounds, reality on the arc and $\Re Q(0)\ge 0.45348$. [StrongConformal.lean](StrongConformal.lean) proves the central crossing with rate $-4.32\cdot 10^{-11}$ for the explicit perturbation (30), assuming holomorphy of the background potential and the local upper bound from (32).

### Exterior control and a concrete background potential

[StrongSlitModulus.lean](StrongSlitModulus.lean) bounds the perturbation on the disk $|v|\le R$. In the exterior use $t=R/v$ and $d(t)=\tanh(\alpha\operatorname{arctanh} t)$. [StrongExteriorRatio.lean](StrongExteriorRatio.lean), [StrongExteriorODE.lean](StrongExteriorODE.lean) and [StrongExteriorParity.lean](StrongExteriorParity.lean) construct the branch on the closed unit disk, with $(1-t^2)d'=\alpha(1-d^2)$. [StrongExteriorSlope.lean](StrongExteriorSlope.lean) and [StrongExteriorCoeff.lean](StrongExteriorCoeff.lean) divide twice by $t^2$ after subtracting the constant terms of even functions. The differential equation determines the cubic coefficient of $d$, so [StrongExteriorExtension.lean](StrongExteriorExtension.lean) gives an analytic formula for $vH_c(v)$ at infinity. [StrongExteriorMaximum.lean](StrongExteriorMaximum.lean), [StrongExteriorBranch.lean](StrongExteriorBranch.lean) and [StrongQBound.lean](StrongQBound.lean) prove the bounds $|vH_c(v)|\le 7.5$, $|Q-H_c|\le .0046$ and $|Q|\le5.3$ for $\Im v<0$ or $|v|\le R$.

[StrongExteriorRays.lean](StrongExteriorRays.lean), [StrongQReflection.lean](StrongQReflection.lean), [StrongQMargin.lean](StrongQMargin.lean) and [StrongBackground.lean](StrongBackground.lean) use uniform continuity on the inverted disk to handle both unbounded rays simultaneously. They also give the required reflection and boundary inequalities for $P$.

The formalization uses a different background potential for the same exponent. With $\kappa=\pi/2$, $\tau=10^{-50}$, $a=4.645$, $b=4.655$, $m=0.0000967$, it is
$$
k(z)=-\frac{i}{4}\frac{e^{\kappa z}+1}{e^{\kappa z}-1},\qquad
U(w)=\frac{m}{b-a}\int_a^b \big(k(w-t-i\tau)+k(w+t-i\tau)\big)\,dt.
$$
This avoids the Gaussian mollification. The central deformation stays in $|\Re w|<1$, where no pole is present. The potential is also holomorphic in a neighborhood of each point of the closed lower strip. [StrongExplicitBackground.lean](StrongExplicitBackground.lean) proves the full statement of `PhysicalData` for this choice and all sufficiently small fixed $\sigma>0$. This discharges that input of [StrongAssembly.lean](StrongAssembly.lean).

The positive interval used to cover the tail in [StrongMakeWindows.lean](StrongMakeWindows.lean) ends strictly before $1+4\delta$ in squared radius. The Fourier transform is required to be nonnegative up to that endpoint $1+4\delta$. The strict improvement over the tail exponent is required only on the interior interval. A fixed index shift accommodates the gap, and its cost is absorbed by the strict exponential improvement.

### Uniform estimates for the auxiliary Fourier transform

The peak in the weighted profile is used only on a compact interval
strictly below the cutoff. The old condition extending a strict gain to
the cutoff itself would contradict the value at the endpoint.
`StrongShapeWindows` and `StrongMakeWindows` shift the geometric tail
estimate across the intervening interval. This costs a fixed factor,
which disappears on the exponential scale.

`StrongLocalSaddle`, `StrongSaddleTail` and `StrongSaddlePhase` prove a
uniform lower bound for the real part of an oscillatory Gaussian integral.
Only the upper bound is needed globally. The quadratic lower bound and
the cubic bound on the imaginary part are local. `StrongVerticalTaylor`
and `StrongVerticalPeak` supply the local estimates for a stationary
linear combination of two analytic functions real on the imaginary axis.

`StrongAxisSlope` proves that the derivative of the real value of
`fullZ` at depth y is at most −0.15 throughout [0,2].
`StrongTestCut` checks the range of the auxiliary saddle parameters,
`StrongEarlyValue` the weighted lower bound, and `StrongTestGain` the
strict interior improvement. `StrongTestSaddle` selects a common interval
by continuity and compactness, without requiring an inverse function.

The horizontal comparison is proved, including the boundary of the strip.
`StrongPairedCot` pairs terms in Mathlib's partial fraction expansion of
the cotangent. For `fullZ`, the upper pole with index n and the lower pole
with index n+1 have ordered numerators and oppositely ordered denominators
in the real-part difference. This gives horizontal monotonicity in
`StrongZOrder`. The cubic reciprocal sum in `StrongPoleSum` telescopes
after a majorization, giving the constant 0.34 in `StrongZGap`.
`StrongZSpeed` passes a slope inequality to the limit before differentiating.
`StrongZSign` uses the maximum principle on expanding rectangles for the
sign of the imaginary part of the derivative. `StrongROrder` handles
the companion function r.

`StrongGlobalDrop` proves (17) of the quantitative paper. For the real
part of H − r(−iy)Z the drop from the axis is at least
0.008 y min(s²,1), for 0 ≤ y ≤ 2 and every real s.
`Quantitative.Saddle.test_complete` in `StrongTestDecay` combines these
estimates with `StrongVerticalTest`, proving the auxiliary Fourier
estimate for every 0 < δ ≤ 10⁻¹⁰.

`Quantitative.Saddle.main_bound` in `StrongMainReduction` proves the
eventual quantitative bound under five hypotheses.
These are `Code.KLRate`, `Angle.Remainder g`, `Angle.SphereRates g`,
`Rectangle.Curve H Z`, and `Saddle.MainEstimates`. The last asks for
positivity and a zero-mode estimate for the explicit main transform.
The auxiliary test no longer appears among the assumptions.

### Main Fourier transform

[StrongMainComplete.lean](StrongMainComplete.lean) proves
`Quantitative.Saddle.main_estimates` without hypotheses. For all
sufficiently small positive offsets the main radial transform has the
required sign through the threshold in all sufficiently large dimensions.
Its zero mode satisfies the local contour estimate, hence the lower bound
exp(−7·10⁻¹⁴ d/2) by `Quantitative.origin_rate`.

* `StrongCauchyPair`, `StrongScaledDisk` and `StrongScaledBounds` bound
  the change of the scaled central perturbation near the vertical axis.
  `StrongKernelAxis`, `StrongPoissonMajorant` and `StrongPoissonMass`
  control the background by comparison with the half-plane kernel.
  `StrongDualDrop` combines these estimates with the global drop.
  `StrongMainPositive` proves positivity wherever the coefficient
  2·shape/π lies between the endpoint coefficient and the threshold
  in coefficient units.
* `StrongQDerivative` and `StrongOriginSpeed` bound the absolute slope
  at depth 2 by 1.6·10⁻⁷ at frequency zero.
  `StrongLocalCurvature` controls the second and third derivatives.
  `StrongVerticalMinimum` and `StrongVerticalLoss` locate a stationary
  depth within 10⁻⁶ of 2 and bound the loss by 6.4·10⁻¹⁴.
* `StrongLocalShape`, `StrongVerticalJoins`, `StrongLocalTail` and
  `StrongSmallShift` justify moving just the central segment.
  `StrongShiftComparison` bounds the combined integral error, including
  both joining segments. `StrongSmallModes` and `StrongZeroSaddle`
  give the small positive frequencies and the zero mode respectively.

`Quantitative.Saddle.curve_bound` uses four hypotheses,
`Code.KLRate`, `Angle.Remainder g`, `Angle.SphereRates g` and
`Rectangle.Curve H Z`. Its conclusion is the eventual upper bound
$(\mathrm{base}\,e^{-D})^d$ for arbitrary packings.

### The rectangle and the numerical inequalities

[StrongCurveComplete.lean](StrongCurveComplete.lean) proves
`Quantitative.rectangle_curve` with no hypotheses. This finishes the
contour estimates used by the quantitative bound.

The proof avoids the infinite series for the primitive in Sections 6–7.
Write K = π/2, S = sinh(Ks), C = cosh(Ks), u = sin(Ky), v = cos(Ky).
For w = s − iy put G = Re H(w) + log(s²+y²)/2 + log(C+v).
Differentiating in y gives

    G′ = K (uv − yCu/2 − sSv/2)/(S²+u²).

On the whole rectangle this is bounded above by the derivative of

    u²/S² − ((s+1/K)u − yv)/(2S).

Both expressions before differentiation have explicit values at zero.
`StrongBoxIntegral` and `StrongBoxEstimate` integrate this comparison.
`StrongBoxLoss` gives (28). `StrongBoxShift`, `StrongBoxProduct` and
`StrongBoxChecks` replace the remaining logarithmic inequality by two
inequalities using 1 + p + p²/2 ≤ exp(p) for nonnegative p.

`StrongJet` through `StrongJetExp` implement and prove bounds for
quadratic polynomials on [−1,1] with integer coefficients scaled by
10¹⁵ and an absolute error. Division uses a residual check. Exponentials
use a Taylor remainder after division of the argument by 16.
`StrongJetRows` uses `decide +kernel` on 85 intervals with shared
endpoints. `StrongJetCover` checks coverage. `StrongJetChecks` proves
that successful checks imply the exact real inequalities.

The intermediate result `Quantitative.sphere_bound` uses
`Code.KLRate`, `Angle.Remainder g` and `Angle.SphereRates g`.
`Quantitative.sphere_windows` proves `WindowEstimates` from the same
inputs.

### The single-code Kabatiansky–Levenshtein estimate

[StrongZonalKL.lean](StrongZonalKL.lean) proves `Code.kl_rate`.
The argument gives the classical exponent directly. It does not import
a theorem on spherical harmonics.

* `StrongZonalField` through `StrongZonalGram` give finite Gram
  representations of the normalized Gegenbauer kernels. The induction
  replaces a smooth feature f of degree k by the coordinates
  xᵢ f(x) − ‖x‖² ∂ᵢf(x)/(n+2k−2), followed by rescaling. The first
  and mixed derivatives are proved along with the recurrence.
* `StrongZonalQ` uses monic polynomials Q with recurrence
  t Qₖ = Qₖ₊₁ + bₖ Qₖ₋₁. The coefficients bₖ increase for n ≥ 4.
  On any list of N unit vectors, all sums of Qᵢ Qⱼ over ordered pairs
  are nonnegative. `StrongZonalDiagonal` uses the recurrence to bound
  the sum of Qₖ² below by N² times the product of b₁ through bₖ.
* `StrongZonalTent` through `StrongZonalFinite` use a finite weighted
  sum of consecutive Qₖ. `StrongZonalDimension` bounds the ratio of
  its constituent diagonal and mass factors by a binomial coefficient.
  `StrongZonalDegree` and `StrongZonalEntropy` choose the integer degree
  and prove the entropy bound. `StrongZonalMargin` makes the separation
  strict before transfer to thin shells.

[StrongSphereReduction.lean](StrongSphereReduction.lean) proves
`Quantitative.kernel_certificate` from `Angle.Remainder g` and
`Angle.SphereRates g` alone. These hypotheses must hold for the same
function $g$. Its relative bound applies to any nonnegative sequence
with the stated limiting root.

### Selecting the parameters of the interlacing sequence

[StrongLambertKernel.lean](StrongLambertKernel.lean) proves
`Lambert.grid_bound` under one hypothesis, `Lambert.GridRate`.
For every P ≥ 2 and every 0 < a < 1 − 1/(2 X(P)), this asks for
`Code.KernelRate a (L (X P) + G P)`. See [the calculation](INTERLACING.md)
for the parameters. `Lambert.graph_grid` below constructs the kernels.

* `StrongLambertSeries`, `StrongLambertV` and `StrongLambertU` bound the
  tails of the two series for 0 ≤ q ≤ 0.0184.
* `StrongLambertLog` through `StrongLambertStarts` give the numerical
  inequalities at P = 2, 3.2 and 4.04 and throughout the corresponding
  half-lines. `StrongLambertRadius` proves positivity of the denominator,
  the lower bound X(P) ≥ P/5, and the estimates on G(P).
* In `StrongLambertSelect`, continuity and the intermediate value theorem
  give parameters for all required radii. `StrongRateClosure` allows the
  target correlation to be approached from above. This removes any need
  to show that X is monotone. The choice of a particular error function
  in `StrongLambertKernel` gives all three bounds in `Angle.Remainder`.

### From finite interlacing data to the density bound

[StrongLambertFinite.lean](StrongLambertFinite.lean) proves
`Lambert.finite_choice` and `Lambert.finite_bound`. The latter replaces
`GridRate` by `FiniteRate`. The final proof uses the same approximation
with the extra condition that the truncation level be positive.
This avoids a separate construction at level zero.

* `StrongLambertAxis` through `StrongLambertMatch` use the transformation
  laws of the weight-two Eisenstein series and modular discriminant.
  They identify the squared radius and entropy in the two coordinates.
* `StrongLambertSwap` through `StrongLambertSums` sum the elementary
  series for the weights, losses and entropies, using parity to separate
  the two sets of nodes.
* `StrongLambertNodes` through `StrongLambertZeros` prove the rational
  identities for the infinite sequence by telescoping. Moving the tail
  weight to the last retained node makes the rational sum nonnegative
  at every retained intermediate point. `StrongLambertCompress` proves
  this inequality. `StrongLambertRoot` removes one pole before applying
  the intermediate value theorem.
* `StrongLambertWeights` through `StrongLambertSpeed` construct the
  intermediate parameters, compare their entropies and prove convergence
  of the correlation. See [the calculation](INTERLACING.md) for details.

### From projection matrices to spherical kernels

The graph theorem in [OpenMetric20.lean](OpenMetric20.lean) supplies
a matrix $T$ with $T^T T=I$, a family $B_x$ with
$B_x^T B_y=\langle x,y\rangle I$ and projections $Q_x$ of rank $d_0$
satisfying $T^TB_x Q_x=\sqrt{\Lambda} Q_x$. The projections need
not depend measurably on $x$. To use the estimate for two codes,
we construct a continuous rotation-invariant kernel on the entire sphere.

1. Call a continuous function regular if its rotations span a finite-dimensional
   space. [StrongOrbitGeneric.lean](StrongOrbitGeneric.lean) proves that a
   regular function on a connected sphere that is nonzero somewhere is
   nonzero almost everywhere. The entries of $B_x$ are regular.
2. [StrongOrbitSelection.lean](StrongOrbitSelection.lean) constructs regular
   scaled projections $P_x$ with $P_x^2=c_x P_x$ and
   $\operatorname{tr}P_x=k c_x$, where $k\ge d_0$, $0\le c_x\le 1$ and
   $\mathbb E c_x\ge 4/5$. Their ranges lie in the kernel of
   $T^TB_x-\sqrt{\Lambda}I$. For each row $w^T$ of that matrix, put
   $u=Pw$ and $b=u^T w$. If $u$ is nonzero somewhere, replace
   $P$ by $bP-uu^T$ and $c$ by $bc$. This removes a direction
   without dividing by a function that might vanish.
3. Average $\operatorname{tr}(P_x P_y)$ over simultaneous rotations
   and divide by its mean. [StrongOrbitFeatures.lean](StrongOrbitFeatures.lean)
   proves the average still has a finite-dimensional Gram representation.
   For $s+\gamma\le\Lambda$ choose $r$ with
   $2r\sqrt{\Lambda}-r^2=s+\gamma$. The matrices $(B_x-rT)P_x$
   give a Gram representation after multiplication of the overlap
   by $\langle x,y\rangle-s-\gamma$.
   [StrongOrbitInput.lean](StrongOrbitInput.lean) proves the resulting
   normalized kernel satisfies all the conditions used for two codes.

[StrongOrbitWeights.lean](StrongOrbitWeights.lean) identifies the weights
in the rational equations with the Lagrange weights in the graph theorem.
[StrongOrbitCertificate.lean](StrongOrbitCertificate.lean) selects a
positive truncation level with the required gap and rate. Applying the
graph theorem gives `Quantitative.quantitative_windows` in
[StrongAbsoluteTheorem.lean](StrongAbsoluteTheorem.lean). This proves
both the eventual density bound and the bound on its limiting upper root.
See [UPSTREAM.md](UPSTREAM.md) for the source and scope of the graph theorem.

### The quantitative theorem

[StrongTheorem.lean](StrongTheorem.lean) contains the final statements
in the namespace `Quantitative`. In [OpenCEFull.lean](OpenCEFull.lean),
`PackingBounds.fullLinearProgram d` is the volume of the unit ball
divided by $2^d$, multiplied by the infimum of $f(0)/\widehat f(0)$.
The infimum ranges over real Schwartz functions with real nonnegative
Fourier transform, $\widehat f(0)>0$, and $f(x)\le 0$ for $\|x\|\ge 1$.
Averaging over the orthogonal group preserves the quotient and all the
constraints. The radial root limit in [OpenCE09.lean](OpenCE09.lean)
therefore gives `lp_limit` for the unrestricted program.

* `four_point_bound` proves both inequalities in (1). The saving in
  the exponent is the exact real number $2.15\cdot 10^{-11}$.
* `exponential_improvement` proves the comparison
  $\Delta_d\le e^{-cd}\mathrm{LP}_d$ for every fixed $c<2.15\cdot 10^{-11}$
  and all sufficiently large $d$. No dimension threshold is specified.

The [replay report](../reports/lean-quantitative.txt) includes the
axiom dependencies of the final statements. The comparison and the
packing estimate are proved in the same Lean environment.

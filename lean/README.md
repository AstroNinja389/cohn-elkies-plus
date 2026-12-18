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

The objects representing periodic packings in this theorem form an abstract type. The hypotheses include periodic approximation, Poisson summation, the two analytic estimates and the asymptotic formula for $W_d^{1/d}$. The relative conclusion also assumes the asymptotic formula for $\mathrm{LP}_d^{1/d}$. Constructing the packing measures, the contour and the spherical kernels, and proving the analytic hypotheses for them, remain outside this formalization.

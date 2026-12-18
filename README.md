# An exponential improvement on the Cohn–Elkies bound

Let $\Delta_n$ be the supremal density of packings of congruent balls in $\mathbb R^n$ and let $\mathrm{LP}_n$ be the optimal Cohn–Elkies linear programming bound. The short paper proposes that for some $c>0$ and all sufficiently large $n$,

$$
\Delta_n \le e^{-cn}\,\mathrm{LP}_n .
$$

The strongest version of the argument, in *A four-point bound for high-dimensional sphere packing*, gives the proposed estimate

$$
\limsup_{n\to\infty}\left(\frac{\Delta_n}{\mathrm{LP}_n}\right)^{1/n}
\le e^{-D},\qquad D=2.15\cdot10^{-11}.
$$

This implies the first inequality for every fixed $0<c<D$. By [OpenAI, Chapter 1, Theorem 1.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=6), $\mathrm{LP}_n^{1/n}\to\sqrt{e/(2\pi)}$, so the corresponding bound on $\limsup\Delta_n^{1/n}$ is $\sqrt{e/(2\pi)}\,e^{-D}$.

## What is verified

**The formalization is partial.** The repository contains machine-checked parts of two research drafts. Neither full packing theorem has been formalized.

| Material | Scope | Replay |
| --- | --- | --- |
| [Short paper](lean/README.md) | Finite inequalities concerning the oscillatory sum, Gaussian integrals, projections, counting and the Fourier tail | [58 axiom reports](reports/lean-short.txt) |
| [Quantitative argument](lean/Quantitative.lean) | The strict numerical comparison and the deduction of both asymptotic bounds from explicit hypotheses | [9 axiom reports](reports/lean-quantitative.txt) |
| [Numerical checks](numerical/README.md) | Rational interval estimates for the four-point comparison, contour deformation and density bound | [Geometry](reports/geometry.txt), [rectangle](reports/rectangle.txt), [density](reports/density.txt) |

The main Lean statement for the quantitative paper is `Quantitative.conditional_bounds`. In particular, it takes the two asymptotic estimates for the Fourier integral and its transform as hypotheses. The numerical scripts check scalar inequalities used to derive those estimates. They do not establish the contour arguments, the external spherical code estimates or the limits over packings.

## Reproducing the checks

Use Python 3.10 or later with assertions enabled. Only the standard library is needed for the numerical calculations. Run from the repository root.

~~~sh
python -B numerical/single_contour_geometry_20261218.py
python -B numerical/single_contour_rectangle_20261218.py
python -B numerical/single_contour_density_20261218.py
~~~

For the Lean replay, use Lean 4.37.0-rc2, Git and an existing Lake project with [Mathlib at revision 0c200c9](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) built in its `.lake/packages/mathlib` directory. Supply the absolute paths to that project and the matching Lean executable.

~~~sh
python -B check_lean.py --lean /path/to/bin/lean --mathlib-project /path/to/project
~~~

Pass `--part short` or `--part quantitative` to check either group separately. The script checks the toolchain version and Mathlib revision, rebuilds the local modules in an empty temporary directory, and examines the axiom reports. It does not fetch dependencies. All reported dependencies in the recorded runs belong to the standard Lean axioms of propositional extensionality, classical choice and soundness of quotients.

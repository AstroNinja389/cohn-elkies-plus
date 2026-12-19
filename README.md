# An exponential improvement on the Cohn–Elkies bound

Let $\Delta_n$ be the supremal density of packings of congruent balls in $\mathbb R^n$ and let $\mathrm{LP}_n$ be the optimal Cohn–Elkies linear programming bound. The short paper proposes that for some $c>0$ and all sufficiently large $n$,

$$
\Delta_n \le e^{-cn}\,\mathrm{LP}_n .
$$

The quantitative paper, *A four-point bound for high-dimensional sphere packing*, proves the estimate

$$
\limsup_{n\to\infty}\left(\frac{\Delta_n}{\mathrm{LP}_n}\right)^{1/n}
\le e^{-D},\qquad D=2.15\cdot10^{-11}.
$$

This implies the first inequality for every fixed $0<c<D$. By [OpenAI, Chapter 1, Theorem 1.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=6), $\mathrm{LP}_n^{1/n}\to\sqrt{e/(2\pi)}$, so the corresponding bound on $\limsup\Delta_n^{1/n}$ is $\sqrt{e/(2\pi)}\,e^{-D}$.

## What is verified

**Lean verifies the full quantitative theorem.** [Quantitative.four_point_bound](lean/StrongTheorem.lean) gives both limiting inequalities. The same file proves the eventual exponential improvement for every fixed $0<c<D$. The separate argument in the short paper is partially formalized.

| Material | Scope | Replay |
| --- | --- | --- |
| [Short paper](lean/README.md) | Finite inequalities concerning the oscillatory sum, Gaussian integrals, projections, counting and the Fourier tail | [58 axiom reports](reports/lean-short.txt) |
| [Quantitative argument](lean/README.md#quantitative-paper) | Both bounds for arbitrary packings, including the comparison with the unrestricted Cohn–Elkies program | [903 axiom reports across 472 modules](reports/lean-quantitative.txt) |
| [Numerical checks](numerical/README.md) | Rational interval estimates for the four-point comparison, contour deformation and density bound | [Geometry](reports/geometry.txt), [rectangle](reports/rectangle.txt), [density](reports/density.txt) |

[StrongAbsoluteTheorem.lean](lean/StrongAbsoluteTheorem.lean) proves the density bound using the four-point estimate, the contour argument and the spherical kernels. [StrongTheorem.lean](lean/StrongTheorem.lean) combines it with the root limit of the Cohn–Elkies program. The [source notes](lean/UPSTREAM.md) describe the adaptations of OpenAI’s proofs of the spherical matrix construction and the linear programming asymptotic. The Lean proof checks the numerical inequalities internally. It does not depend on the Python calculations.

## Reproducing the checks

Use Python 3.10 or later with assertions enabled. Only the standard library is needed for the numerical calculations. Run from the repository root.

~~~sh
python -B numerical/single_contour_geometry_20261218.py
python -B numerical/single_contour_rectangle_20261218.py
python -B numerical/single_contour_density_20261218.py
~~~

For the Lean replay, use Lean 4.37.0-rc2, Git and an existing Lake project with [Mathlib at revision 0c200c9](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) built in its `.lake/packages/mathlib` directory. Supply the absolute paths to that project and the matching Lean executable.

~~~sh
python -B check_lean.py --part quantitative --jobs 4 --lean /path/to/bin/lean --mathlib-project /path/to/project
~~~

Omit `--jobs 4` to run serially. Use `--part short` to check the separate modules for the short paper or omit `--part` to run both groups. The script checks the toolchain version and Mathlib revision, rebuilds the local modules in an empty temporary directory, and examines the axiom reports. It does not fetch dependencies. All reported dependencies in the recorded runs belong to the standard Lean axioms of propositional extensionality, classical choice and soundness of quotients.

The SHA-256 digests in the quantitative report refer to the committed files with LF line endings. On the verification machine 38 files used CRLF. We checked the raw digests against the build, compared the inputs using Lean’s `Parser.mkInputContext`, and recorded the LF digests after confirming identical parser inputs.

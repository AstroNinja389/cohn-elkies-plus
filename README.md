# A four-point bound for high-dimensional sphere packing

[Paper (PDF, 18 December 2026)](four-point-bound.pdf) · [Lean statement](lean/PaperStatement.lean) · [Proof](lean/StrongTheorem.lean) · [Guide](lean/README.md)

Let $\Delta_d$ be the supremum of the upper densities of packings of congruent balls in $\mathbb R^d$, and let $\mathrm{LP}_d$ be the optimal Cohn–Elkies linear programming bound. For $D=2.15\cdot10^{-11}$, the theorem gives

$$
\limsup_{d\to\infty}\left(\frac{\Delta_d}{\mathrm{LP}_d}\right)^{1/d}\le e^{-D},
\qquad
\limsup_{d\to\infty}\Delta_d^{1/d}\le \sqrt{\frac{e}{2\pi}}\,e^{-D}.
$$

In particular, $\Delta_d\le e^{-cd}\mathrm{LP}_d$ for every fixed $0<c<D$ and all sufficiently large $d$.

The PDF predates the completed formalization. Lean now proves both inequalities in (1) and the corollary. [PaperStatement.lean](lean/PaperStatement.lean) states them using only Mathlib. [PaperAudit.lean](lean/PaperAudit.lean) proves that statement from the [main theorem](lean/StrongTheorem.lean), including the equivalence of the density and Fourier conventions.

## Checking the proof

With Lean and Lake available through Elan, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake build
```

The [toolchain](lean/lean-toolchain) and [dependency versions](lean/lake-manifest.json) are pinned. The final axiom checks report only `propext`, `Classical.choice` and `Quot.sound`. The [source notes](lean/UPSTREAM.md) describe the two arguments adapted from OpenAI's Lean proofs.

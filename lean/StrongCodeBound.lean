import StrongLaw
import StrongSurface
import StrongPrefactor

/-! Explicit bounds on the actual unit sphere. The hypotheses here are
only on the two input code kernels and on the two finite lists. -/
noncomputable section
open Real Set MeasureTheory Submodule Metric Module
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  {m : ℕ} {f g : ℝ → ℝ} {a b γ δ D E c : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → UnitSphere V} {y : κ → UnitSphere V}

theorem sphere_incidence (hdim : finrank ℝ V = 2*m+4)
    (p : Input (probability V) dot f a γ D) (q : Input (probability V) dot g b δ E)
    (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (hx : Separated dot a x) (hy : Separated dot b y) :
    let I : ℝ := incidences dot x y c
    (I * threshold m c (coeff m) (min γ δ))^2 ≤
        (Fintype.card ι * loss m a γ D) * (Fintype.card κ * loss m b δ E) ∧
    I ≤ prefactor a b γ δ * (m+1 : ℝ)^2 * D * E * (1-c^2)^m := by
  let e : Frame m V := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let z : UnitSphere V := ⟨e 0,mem_sphere_zero_iff_norm.mpr (e.norm_eq_one 0)⟩
  let _ : Nonempty (UnitSphere V) := ⟨z⟩
  have law := invariant_probability.law e
  have hD := (p.bound.nn z z).trans (p.bound.diag z)
  have hE := (q.bound.nn z z).trans (q.bound.diag z)
  obtain ⟨h₁,h₂⟩ := two_codes law p q hc hca hcb hx hy
  exact ⟨h₁, poly_bound m p.positive p.strict q.positive q.strict
    p.bound.gap q.bound.gap hD hE hc hca h₂⟩

end Quantitative.Code
#print axioms Quantitative.Code.sphere_incidence

import StrongCodeBound

/-! Absorbing the explicit quadratic factor in the dimension.
No rate of convergence of the two code constructions is needed. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace Quantitative.Code

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin (2*m+4))
abbrev Directions (m : ℕ) := UnitSphere (Space m)
def dim (m : ℕ) : ℝ := 2*m+4

theorem dim_pos (m : ℕ) : 0 < dim m := by unfold dim; positivity

theorem absorb (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, C * (m+1 : ℝ)^2 ≤ exp (dim m * η) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hs := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (ht.const_mul_atTop hη)).const_mul (C/η^2)
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with m hm
  change C/η^2 * ((η*(m+1 : ℝ))^2 * exp (-(η*(m+1 : ℝ)))) < 1 at hm
  rw [exp_neg, ← mul_assoc, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity),
    ← div_eq_mul_inv, div_lt_one (exp_pos _)] at hm
  exact hm.le.trans (exp_le_exp.mpr (by unfold dim; nlinarith [Nat.cast_nonneg (α := ℝ) m]))

/-- Existence of input kernels, with arbitrarily small losses and a
fixed positive separation margin for each loss. -/
def KernelRate (a F : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A γ : ℝ, a < A ∧ 0 < γ ∧
    ∀ᶠ m : ℕ in atTop, ∃ f : ℝ → ℝ,
      Input (probability (Space m)) dot f A γ (exp (dim m * (F+η)))

def UniformCount (m : ℕ) (a b c T : ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Directions m) (y : κ → Directions m),
    Separated dot a x → Separated dot b y →
      (incidences dot x y c : ℝ) ≤ exp (dim m*T)

theorem rate_incidence {a b c F G η : ℝ}
    (p : KernelRate a F) (q : KernelRate b G)
    (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (ha : a < 1) (hη : 0 < η) :
    ∃ A B, a < A ∧ b < B ∧ ∀ᶠ m : ℕ in atTop,
      UniformCount m A B c (F+G+log (1-c^2)/2+η) := by
  have h₀ : 0 < 1-c^2 := by nlinarith
  obtain ⟨A,γ,hA,_,hp⟩ := p (η/3) (by positivity)
  obtain ⟨B,δ,hB,_,hq⟩ := q (η/3) (by positivity)
  let C := prefactor A B γ δ
  let L := log (1-c^2)
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hp,hq,absorb (C * exp (-(2*L))) (show 0 < η/3 by positivity)]
    with m hm hn hv
  obtain ⟨f,hf⟩ := hm
  obtain ⟨g,hg⟩ := hn
  intro ι κ _ _ x y hx hy
  have hi := (sphere_incidence (m := m) finrank_euclideanSpace_fin hf hg hc
    (hca.trans hA.le) (hcb.trans hB.le) hx hy).2
  refine hi.trans ?_
  have h₁ : (1-c^2)^m = exp (-(2*L)) * exp (dim m*(L/2)) := by
    rw [← exp_add, show -(2*L)+dim m*(L/2) = m*L by unfold dim; ring,
      exp_natCast_mul, show exp L = 1-c^2 from exp_log h₀]
  rw [h₁]
  calc
    _ = (C * exp (-(2*L)) * (m+1 : ℝ)^2) *
        (exp (dim m*(F+η/3))*exp (dim m*(G+η/3))*exp (dim m*(L/2))) := by
      unfold C; ring
    _ ≤ exp (dim m*(η/3)) *
        (exp (dim m*(F+η/3))*exp (dim m*(G+η/3))*exp (dim m*(L/2))) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by
      simp only [← exp_add]
      unfold L
      congr 1
      ring

end Quantitative.Code
#print axioms Quantitative.Code.absorb
#print axioms Quantitative.Code.rate_incidence

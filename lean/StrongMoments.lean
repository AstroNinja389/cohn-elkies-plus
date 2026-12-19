import StrongLocal

/-! The integration step of §4. A polynomial majorant proves both
interpolation and the final Cauchy–Schwarz estimate at once. -/
noncomputable section
open Real MeasureTheory
namespace Quantitative.FourPoint

def majorant (x : ℝ) := (3 * x + x ^ 2) / 4

theorem majorant_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ majorant x := by
  unfold majorant; positivity

theorem majorant_fourth {x : ℝ} (hx : 0 ≤ x) : x ^ 5 ≤ majorant x ^ 4 := by
  rw [← sub_nonneg]
  have h : majorant x ^ 4 - x ^ 5 =
      x^4 * (x-1)^2 * (x^2 + 14*x + 81) / 256 := by unfold majorant; ring
  rw [h]
  positivity

theorem interpolate {x y z R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ R)
    (hz : z ^ 8 ≤ R ^ 8 * (x ^ 5 * y ^ 5)) :
    z ≤ R * ((majorant x + majorant y) / 2) := by
  have ha := majorant_nonneg hx
  have hb := majorant_nonneg hy
  have h : majorant x * majorant y ≤ ((majorant x + majorant y) / 2) ^ 2 := by
    nlinarith [sq_nonneg (majorant x - majorant y)]
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  rw [mul_pow]
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (mul_le_mul (majorant_fourth hx) (majorant_fourth hy)
    (by positivity) (by positivity)).trans ?_
  rw [← mul_pow, show (8 : ℕ) = 2*4 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
structure Moments (μ : Measure Ω) (x : Ω → ℝ) (S : ℝ) : Prop where
  nn : ∀ s, 0 ≤ x s
  integrable : Integrable x μ
  square : Integrable (fun s => x s ^ 2) μ
  first : (∫ s, x s ∂μ) ≤ S
  second : (∫ s, x s ^ 2 ∂μ) ≤ S

variable {x y : Ω → ℝ} {S : ℝ}

theorem Moments.control (h : Moments μ x S) :
    Integrable (fun s => majorant (x s)) μ ∧ (∫ s, majorant (x s) ∂μ) ≤ S := by
  have hi := (h.integrable.const_mul (3 : ℝ)).add h.square
  refine ⟨hi.div_const (4 : ℝ), ?_⟩
  unfold majorant
  rw [integral_div, integral_add (h.integrable.const_mul (3 : ℝ)) h.square,
    integral_const_mul]
  linarith [h.first, h.second]

theorem averaged (hx : Moments μ x S) (hy : Moments μ y S)
    {R : ℝ} (hr : 0 ≤ R) {Z : Ω → ℂ}
    (hZ : ∀ᵐ s ∂μ, ‖Z s‖ ^ 8 ≤ R ^ 8 * (x s ^ 5 * y s ^ 5)) :
    (∫ s, ‖Z s‖ ∂μ) ≤ R * S ∧ ‖∫ s, Z s ∂μ‖ ≤ R * S := by
  obtain ⟨hi, ha⟩ := hx.control
  obtain ⟨hj, hb⟩ := hy.control
  have hg := ((hi.add hj).div_const (2 : ℝ)).const_mul R
  have hm : ∀ᵐ s ∂μ, ‖Z s‖ ≤ R * ((majorant (x s) + majorant (y s)) / 2) := by
    filter_upwards [hZ] with s h using interpolate (hx.nn s) (hy.nn s) hr h
  have bound : (∫ s, R * ((majorant (x s) + majorant (y s)) / 2) ∂μ) ≤ R * S := by
    rw [integral_const_mul, integral_div, integral_add hi hj]
    exact mul_le_mul_of_nonneg_left (by linarith) hr
  exact ⟨(integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hg hm).trans bound, (norm_integral_le_of_norm_le hg hm).trans bound⟩

/-- The cardinalities of both groups can vary with the observation. -/
structure Shell (V : Type*) where
  size : ℕ
  site : Fin size → V
  weight : Fin size → ℝ
  angle : Fin size → ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

def interaction (t : ℝ) (P Q : Shell V) :=
  localSum P.site Q.site P.weight Q.weight P.angle Q.angle t

theorem averaged_groups (P Q : Ω → Shell V)
    {u t B C D E R : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hr : 0 ≤ R)
    (hx : Moments μ x S) (hy : Moments μ y S)
    (hp : ∀ s, mass (P s).weight = D * x s) (hq : ∀ s, mass (Q s).weight = E * y s)
    (hp' : ∀ s, GroupBound (P s).site (P s).weight u t B)
    (hq' : ∀ s, GroupBound (Q s).site (Q s).weight u t C)
    (gap : (GaussianCS.width u t / t) ^ Module.finrank ℝ V *
      (D ^ 5 * B) * (E ^ 5 * C) ≤ R ^ 8) :
    (∫ s, ‖interaction t (P s) (Q s)‖ ∂μ) ≤ R * S ∧
      ‖∫ s, interaction t (P s) (Q s) ∂μ‖ ≤ R * S := by
  apply averaged hx hy hr
  refine Filter.Eventually.of_forall fun s => ?_
  have h := local_bound hu ht (hp' s) (hq' s) (P s).angle (Q s).angle
  rw [hp s, hq s] at h
  have hx' := hx.nn s
  have hy' := hy.nn s
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right gap
    (by positivity : 0 ≤ x s ^ 5 * y s ^ 5)))
  ring

#print axioms majorant_fourth
#print axioms averaged
#print axioms averaged_groups
end Quantitative.FourPoint

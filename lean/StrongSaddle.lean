import StrongVolume

/-! A quantitative saddle estimate. The sign follows from the imaginary
part being cubic. No asymptotic expansion under the integral is needed. -/
noncomputable section
open Real MeasureTheory Filter
namespace Quantitative.Saddle

def moment (b : ℝ) : ℝ := ∫ u : ℝ, |u| ^ 3 * exp (-b * u ^ 2)

theorem moment_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ => |u| ^ 3 * exp (-b * u ^ 2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb
    (show (-1 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)).abs
  simpa only [Real.rpow_natCast, abs_mul, abs_pow, abs_of_pos (exp_pos _)] using h

/-- Uniform in the phase Z. Here u is the rescaled variable, and
the real and imaginary parts are measured relative to the saddle. -/
theorem scaled {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ e)
    (Z : ℝ → ℂ) (cont : Continuous Z)
    (lo : ∀ u, -a * u ^ 2 ≤ (Z u).re)
    (hi : ∀ u, (Z u).re ≤ -b * u ^ 2)
    (osc : ∀ u, |(Z u).im| ≤ e * |u| ^ 3) :
    √(π / a) - e * moment b ≤ (∫ u, Complex.exp (Z u)).re := by
  have hf : Integrable (fun u => Complex.exp (Z u)) := by
    refine (integrable_exp_neg_mul_sq hb).mono'
      (Complex.continuous_exp.comp cont).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [Complex.norm_exp]
      exact exp_le_exp.mpr (hi u)
  have bound (u : ℝ) :
      exp (-a * u ^ 2) - e * (|u| ^ 3 * exp (-b * u ^ 2)) ≤ (Complex.exp (Z u)).re := by
    rw [Complex.exp_re]
    have hc : 1 - cos (Z u).im ≤ e * |u| ^ 3 := by
      have hh := Real.abs_cos_sub_cos_le (Z u).im 0
      rw [cos_zero, sub_zero] at hh
      linarith [(abs_le.mp (hh.trans (osc u))).1]
    have he₁ := mul_le_mul_of_nonneg_left hc (exp_pos (Z u).re).le
    have he₂ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hi u))
      (show 0 ≤ e * |u| ^ 3 by positivity)
    linarith only [he₁, he₂, exp_le_exp.mpr (lo u)]
  have h₁ := integrable_exp_neg_mul_sq ha
  have h₂ := (moment_integrable hb).const_mul e
  have h := integral_mono (h₁.sub h₂) hf.re bound
  simp only [Pi.sub_apply] at h
  rw [integral_sub h₁ h₂, integral_const_mul, integral_gaussian] at h
  have hr : (∫ u, (Complex.exp (Z u)).re) = (∫ u, Complex.exp (Z u)).re :=
    integral_re hf
  rw [← hr]
  exact h

/-- Bounds for the phase on a horizontal integration line.
The coefficient of the linear term in the imaginary part must vanish. -/
structure Shape (φ : ℝ → ℂ) (A a b C : ℝ) : Prop where
  cont : Continuous φ
  lo : ∀ s, -a * s ^ 2 ≤ (φ s).re - A
  hi : ∀ s, (φ s).re - A ≤ -b * s ^ 2
  osc : ∀ s, |(φ s).im| ≤ C * |s| ^ 3

theorem lower {a b C A r : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hr : 0 < r) {φ : ℝ → ℂ} (h : Shape φ A a b C) :
    (√(π / a) - C / r * moment b) * exp (r ^ 2 * A) / r ≤
      (∫ s : ℝ, Complex.exp (((r ^ 2 : ℝ) : ℂ) * φ s)).re := by
  let Z : ℝ → ℂ := fun u => (↑(r ^ 2 : ℝ) : ℂ) * (φ (u / r) - A)
  have cont : Continuous Z :=
    continuous_const.mul ((h.cont.comp (continuous_id.div_const r)).sub continuous_const)
  have re (u : ℝ) : (Z u).re = r ^ 2 * ((φ (u / r)).re - A) := by
    simp only [Z, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have lo (u : ℝ) : -a * u ^ 2 ≤ (Z u).re := by
    rw [re]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.lo (u/r)) (sq_nonneg r))
    field_simp
  have hi (u : ℝ) : (Z u).re ≤ -b * u ^ 2 := by
    rw [re]
    refine (mul_le_mul_of_nonneg_left (h.hi (u/r)) (sq_nonneg r)).trans_eq ?_
    field_simp
  have osc (u : ℝ) : |(Z u).im| ≤ C / r * |u| ^ 3 := by
    simp only [Z, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero,
      abs_mul, abs_of_nonneg (sq_nonneg r)]
    refine (mul_le_mul_of_nonneg_left (h.osc (u/r)) (sq_nonneg r)).trans_eq ?_
    rw [abs_div, abs_of_pos hr]
    field_simp
  have aux := scaled ha hb (div_nonneg hC hr.le) Z cont lo hi osc
  let f (s : ℝ) := Complex.exp (((r ^ 2 : ℝ) : ℂ) * φ s)
  have formula (u : ℝ) :
      Complex.exp (Z u) = (exp (r ^ 2 * A) : ℂ)⁻¹ * f (u / r) := by
    unfold f Z
    rw [Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [formula] at aux
  rw [integral_const_mul, Measure.integral_comp_div f, abs_of_pos hr,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.real_smul, Complex.re_ofReal_mul,
    inv_mul_eq_div] at aux
  rw [div_le_iff₀ hr, mul_comm _ r]
  exact (le_div_iff₀ (exp_pos _)).mp aux

/-- Exponential lower bound, uniform in every phase with these constants.
The bound is positive and loses arbitrarily little in the exponent. -/
theorem uniform {a b C ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ (φ : ℝ → ℂ) (A : ℝ), Shape φ A a b C →
      exp (r ^ 2 * (A - ε)) ≤
        (∫ s : ℝ, Complex.exp (((r ^ 2 : ℝ) : ℂ) * φ s)).re := by
  let m := √(π / a) / 2
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (C * moment b / m),
    eventually_ge_atTop (1 / (m * ε))] with r hr h₁ h₂
  intro φ A hs
  have loss : C / r * moment b ≤ m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    exact (div_le_iff₀ hm |>.mp h₁).trans_eq (mul_comm r m)
  have hc : m ≤ √(π / a) - C / r * moment b := by
    unfold m at *
    linarith
  have he : r ≤ m * exp (r ^ 2 * ε) := by
    have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hm hε)).mp h₂) hr.le
    have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r ^ 2 * ε)) hm.le
    linarith only [hu, hv, hm]
  apply le_trans _ (lower ha hb hC hr hs)
  rw [mul_sub, Real.exp_sub, div_le_div_iff₀ (exp_pos _) hr]
  calc
    _ ≤ exp (r ^ 2 * A) * (m * exp (r ^ 2 * ε)) :=
      mul_le_mul_of_nonneg_left he (exp_pos _).le
    _ = m * exp (r ^ 2 * A) * exp (r ^ 2 * ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (exp_pos _).le) (exp_pos _).le

#print axioms uniform
#print axioms lower
#print axioms scaled
end Quantitative.Saddle

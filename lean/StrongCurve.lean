import StrongAbsolute

/-! Explicit bounds on the real-line curve used to majorize the
transformed Gaussians. -/
noncomputable section
open Real MeasureTheory
namespace Quantitative

private theorem tanh_bounds {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ Real.tanh x ∧ Real.tanh x ≤ 2 * x := by
  rw [Real.tanh_eq]
  have h : 0 < exp x + exp (-x) := by positivity
  have he : exp (2 * x) * exp (-x) = exp x := by
    rw [← exp_add]; congr 1; ring
  have he' : exp (-2 * x) * exp x = exp (-x) := by
    rw [← exp_add]; congr 1; ring
  constructor
  · rw [div_le_div_iff₀ (by positivity) h]
    nlinarith only [he, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (exp_pos (-x)).le]
  · rw [div_le_iff₀ h]
    nlinarith only [he', mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2*x)) (exp_pos x).le,
      mul_nonneg hx (exp_pos (-x)).le]

private theorem re_bounds_pos {s : ℝ} (hs : 0 < s) :
    (curve s).re ≤ π ∧ 1 ≤ (curve s).re * (1 + s ^ 2) * 2 := by
  simp only [curve, ite_eq_right hs.ne', Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
  obtain ⟨hl, hu⟩ := tanh_bounds (show 0 ≤ π*s/4 by positivity)
  constructor
  · rw [div_le_iff₀ hs]
    linarith
  · have h₀ : 1 + π * s / 4 ≤ π * (1 + s ^ 2) := by
      nlinarith [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (sq_nonneg (s - 1/8))]
    have h₁ : π / (2 * (1 + π * s / 4)) ≤ 2 * tanh (π*s/4) / s := by
      rw [div_le_div_iff₀ (by positivity) hs]
      rw [div_le_iff₀ (by positivity)] at hl
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1 + s^2)) (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    linarith

theorem curve_re_bounds (s : ℝ) :
    (curve s).re ≤ π ∧ 1 ≤ (curve s).re * (1 + s ^ 2) * 2 := by
  rcases lt_trichotomy s 0 with hn | hz | hp
  · have hh := re_bounds_pos (neg_pos.mpr hn)
    simpa only [curve, ite_eq_right hn.ne, ite_eq_right (neg_pos.mpr hn).ne',
      Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, mul_neg, neg_div, Real.tanh_neg,
      div_neg, neg_neg, neg_zero, neg_sq] using hh
  · subst s
    simp [curve]
    constructor <;> linarith [Real.pi_gt_three]
  · exact re_bounds_pos hp

theorem inv_curve_bounds (s : ℝ) :
    ‖(curve s)⁻¹‖ ≤ 2 * (1 + s ^ 2) ∧
    1 ≤ π * (curve s)⁻¹.re * (1 + s ^ 2) := by
  have h := curve_pos s
  have hn : curve s ≠ 0 := by intro he; simp [he] at h
  obtain ⟨hu, hl⟩ := curve_re_bounds s
  have hr : -(curve s).re * s / 2 = (curve s).im := by
    by_cases hz : s = 0
    · simp [curve, hz]
    · simp only [curve, ite_eq_right hz, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_im, Complex.mul_im, zero_add, one_mul, zero_sub]
      field_simp
  constructor
  · rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)]
    have h₁ := Complex.re_le_norm (curve s)
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg s)]
  · rw [Complex.inv_re, ← mul_div_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (Complex.normSq_pos.mpr hn), one_mul]
    rw [Complex.normSq_apply, ← hr]
    nlinarith only [mul_le_mul_of_nonneg_left hu h.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu h.le) (sq_nonneg s),
      sq_nonneg ((curve s).re * s)]

theorem measurable_curve : Measurable curve := by
  unfold curve
  simp_rw [Real.tanh_eq]
  apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
  fun_prop

theorem radial_measurable {w : Weight} {d : ℕ} (hw : Measurable (w d))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    AEStronglyMeasurable (radialIntegrand w d t x) volume := by
  let z := fun s => (t : ℂ) ^ 2 * curve s
  have hm : Measurable z := measurable_const.mul measurable_curve
  have hn (s : ℝ) : (z s)⁻¹ ≠ 0 := by
    have hc : curve s ≠ 0 := by
      intro he
      have := curve_pos s
      simp [he] at this
    exact inv_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')) hc)
  have hc : Measurable fun s => (z s)⁻¹ ^ (1 / 2 : ℂ) := by
    simp_rw [fun s => Complex.cpow_def_of_ne_zero (hn s)]
    exact Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp hm.inv).mul_const _)
  exact ((hw.mul (hc.pow_const d)).mul (Complex.continuous_exp.measurable.comp
    ((measurable_const.mul hm.inv).mul_const (x : ℂ)))).aestronglyMeasurable

private theorem decay {d : ℕ} (hd : 0 < d) {x b m : ℝ} (hx : 0 ≤ x)
    (hb : 0 < b) (hm : 0 ≤ m) (hbm : 1 ≤ b * m) :
    exp (-b * x) ≤ (1 + d * m) ^ d * (1 / (1 + x)) ^ d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let u := b * x / d
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : x ≤ d * m * u := by
    refine (show x ≤ b * m * x by nlinarith [mul_le_mul_of_nonneg_right hbm hx]).trans_eq ?_
    unfold u
    field_simp
  have h : 1 + x ≤ (1 + d * m) * exp u := by
    have h₁ := Real.one_le_exp_iff.mpr hu
    have h₂ := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp u)) (show 0 ≤ (d : ℝ) * m by positivity)
    linarith
  have hh := pow_le_pow_left₀ (by positivity) h d
  rw [mul_pow, ← Real.exp_natCast_mul, show (d : ℝ) * u = b * x by unfold u; field_simp] at hh
  rw [neg_mul, Real.exp_neg, div_pow, one_pow, ← div_eq_mul_one_div, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hh

/-- Only one polynomial moment of the weight is needed, even for
arbitrarily large (fixed) dilations. -/
def WeightMoment (w : Weight) (d : ℕ) : Prop :=
  Measurable (w d) ∧ Integrable (fun s : ℝ => ‖w d s‖ * (1 + s ^ 2) ^ (2*d))

theorem regular_of_moment {w : Weight} {d : ℕ} (hw : WeightMoment w d)
    (hd : 0 < d) {t : ℝ} (ht : 1 ≤ t) : Regular w d t := by
  have ht' : 0 < t := by linarith
  refine ⟨fun x _ => radial_measurable hw.1 ht' x,
    _, hw.2.mul_const ((2 * (1 + (d : ℝ) * t ^ 2)) ^ d), ?_⟩
  intro x hx s
  let z := (t : ℂ) ^ 2 * curve s
  let B := 1 + s ^ 2
  have hB : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg _)
  have hB' : 0 < B := by linarith
  have h₁ : 1 ≤ π * z⁻¹.re * (t ^ 2 * B) := by
    have hz : z⁻¹ = ((t ^ 2 : ℝ) : ℂ)⁻¹ * (curve s)⁻¹ := by
      unfold z
      rw [Complex.ofReal_pow, mul_inv]
    rw [hz, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    refine (inv_curve_bounds s).2.trans_eq ?_
    unfold B
    field_simp
  have hb : 0 < π * z⁻¹.re := pos_of_mul_pos_left (zero_lt_one.trans_le h₁)
    (by positivity)
  have h₂ : ‖z⁻¹ ^ (1 / 2 : ℂ)‖ ≤ 2 * B := by
    rw [show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by push_cast; rfl,
      Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    have hl : ‖curve s‖ ≤ ‖z‖ := by
      unfold z
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht)
    rw [norm_inv]
    have hn : 0 < ‖curve s‖ := (curve_pos s).trans_le (Complex.re_le_norm _)
    have h := (inv_curve_bounds s).1
    rw [norm_inv] at h
    have hq : ‖z‖⁻¹ ≤ ‖curve s‖⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hn hl
    refine (hq.trans h).trans ?_
    unfold B
    nlinarith [sq_nonneg (s^2)]
  have h₃ : ‖Complex.exp (-π * z⁻¹ * x)‖ ≤
      ((1 + d * t ^ 2) * B) ^ d * (1 / (1 + x)) ^ d := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    refine (decay hd hx hb (by positivity) h₁).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) d)
      (by positivity)
  change ‖w d s * (z⁻¹ ^ (1 / 2 : ℂ)) ^ d * Complex.exp (-π * z⁻¹ * x)‖ ≤
    ‖w d s‖ * B ^ (2*d) * (2 * (1 + (d : ℝ) * t ^ 2)) ^ d * (1 / (1 + x)) ^ d
  rw [norm_mul, norm_mul, norm_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ d)
    (norm_nonneg _)) h₃ (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_mul]
  simp only [mul_pow, pow_right_comm B 2 d]
  ring

def GaussianWeight (w : Weight) (d : ℕ) : Prop :=
  Measurable (w d) ∧ ∃ M b : ℝ, 0 ≤ M ∧ 0 < b ∧
    ∀ s, ‖w d s‖ ≤ M * exp (-b * s ^ 2)

theorem moment_of_gaussian {w : Weight} {d : ℕ} (hw : GaussianWeight w d)
    (hd : 0 < d) : WeightMoment w d := by
  obtain ⟨hw, M, b, hm, hb, h⟩ := hw
  let c := b / 2
  have hc : 0 < c := by unfold c; positivity
  let P := (1 + ((2 * d : ℕ) : ℝ) * c⁻¹) ^ (2*d)
  refine ⟨hw, ((integrable_exp_neg_mul_sq hc).const_mul (M * P)).mono'
    (hw.norm.mul (by fun_prop : Measurable (fun s : ℝ => (1 + s ^ 2) ^ (2*d)))).aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)⟩
  intro s
  rw [Real.norm_of_nonneg (by positivity)]
  have he := decay (show 0 < 2 * d by positivity) (sq_nonneg s) hc (inv_pos.mpr hc).le
    (mul_inv_cancel₀ hc.ne').ge
  rw [div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)] at he
  refine (mul_le_mul_of_nonneg_right (h s) (by positivity : 0 ≤ (1 + s ^ 2) ^ (2*d))).trans ?_
  rw [show -b * s ^ 2 = -c * s ^ 2 + -c * s ^ 2 by unfold c; ring, exp_add]
  calc
    _ = M * (exp (-c * s ^ 2) * (1 + s ^ 2) ^ (2*d)) * exp (-c * s ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hm) (exp_pos _).le

#print axioms moment_of_gaussian
#print axioms regular_of_moment
#print axioms inv_curve_bounds
end Quantitative

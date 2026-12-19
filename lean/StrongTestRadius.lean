import StrongAxisValue

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

def radius (δ y : ℝ) :=
  π/2*(axisR y + 2*δ*(y-1)/(deriv fullZ (axis y)).im)

theorem radius_local {y : ℝ} (hy : |y| < 2) (δ : ℝ) :
    radius δ y = π/2*(axisR y + 2*δ*(y-1)/speed y) := by
  have he : fullZ =ᶠ[𝓝 (axis y)] Z :=
    (strip_domain.isOpen.eventually_mem (axis_strip hy)).mono fun _ hz => (upper_eq hz).1
  rw [radius,he.deriv_eq]
  rfl

theorem radius_zero (δ : ℝ) : radius δ 0 = 1+4*δ := by
  rw [radius_local (by norm_num),speed_zero,axisR_zero]
  field_simp
  ring

theorem from_error {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ y, 0 < y → y ≤ 0.005 → |f y-f 0-a*y| ≤ y^2) :
    HasDerivWithinAt f a (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh : ∀ᶠ x : ℝ in 𝓝 0, x < min ε 0.005 := gt_mem_nhds (lt_min he (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with x hx h'
  have hp : 0 < x := hx
  obtain ⟨hl,hu⟩ := lt_min_iff.mp h'
  rw [Real.dist_eq,slope_def_field,sub_zero,div_sub' hp.ne',mul_comm x a,abs_div,abs_of_pos hp,
    div_lt_iff₀ hp]
  exact (h x hp hu.le).trans_lt (by nlinarith)

theorem axisR_diff : HasDerivWithinAt axisR 0 (Ioi 0) 0 := by
  apply from_error
  intro y hy hu
  rw [axisR_zero,zero_mul,sub_zero,abs_le]
  have hh := abs_le.mp (r_axis hy.le hu)
  have he : y^4 ≤ 0.005^2*y^2 := by
    rw [show y^4 = y^2*y^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hu 2) (sq_nonneg _)
  unfold axisR
  constructor <;> linarith only [hh.1,hh.2,he,mul_le_mul_of_nonneg_right pi_lt_d6.le
    (sq_nonneg y),mul_nonneg pi_pos.le (sq_nonneg y),sq_nonneg y]

theorem speed_diff : HasDerivWithinAt speed (π^3/48) (Ioi 0) 0 := by
  apply from_error
  intro y hy hu
  rw [speed_zero,neg_div,sub_neg_eq_add]
  exact (Z_axis hy.le hu).trans (by nlinarith [sq_nonneg y])

theorem radius_diff (δ : ℝ) :
    HasDerivWithinAt (radius δ) (δ*(-4+π^2/3)) (Ioi 0) 0 := by
  have hn : speed 0 ≠ 0 := by rw [speed_zero]; exact div_ne_zero (neg_ne_zero.mpr pi_pos.ne') (by norm_num)
  have h₁ := (((hasDerivAt_id' (0:ℝ)).sub_const 1).const_mul (2*δ)).hasDerivWithinAt (s := Ioi 0)
  have h₂ := (axisR_diff.add (h₁.div speed_diff hn)).const_mul (π/2)
  have he : radius δ =ᶠ[𝓝[>] 0] (fun y => π/2*(axisR y+2*δ*(y-1)/speed y)) := by
    have hh : ∀ᶠ x : ℝ in 𝓝 0, |x| < 2 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 2))
    exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hx => radius_local hx δ
  convert h₂.congr_of_eventuallyEq he (radius_local (by norm_num) δ) using 1
  rw [speed_zero]
  field_simp
  ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.radius_diff

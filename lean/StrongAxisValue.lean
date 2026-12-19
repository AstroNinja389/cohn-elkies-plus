import StrongLowerAxis
import StrongTestSaddle

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
open Complex (I)
namespace Quantitative.Saddle

def axisZ (y : ℝ) := (Z (axis y)).re
def axisH (y : ℝ) := (H (axis y)).re
def axisR (y : ℝ) := (r (axis y)).re
def speed (y : ℝ) := (deriv Z (axis y)).im

theorem axis_diff {f : ℂ → ℂ} {y : ℝ} {a : ℂ} (h : HasDerivAt f a (axis y)) :
    HasDerivAt (fun t => (f (axis t)).re) a.im y := by
  have hh : HasDerivAt (fun z : ℂ => -I*z) (-I) (↑y) := by
    simpa using (hasDerivAt_id' (↑y:ℂ)).const_mul (-I)
  have he := (h.comp (↑y:ℂ) hh).real_of_complex
  rw [mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg] at he
  exact he

theorem axis_strip {y : ℝ} (hy : |y| < 2) : axis y ∈ strip := by
  change |(axis y).im| < 2
  rwa [axis_im,abs_neg]

theorem axisZ_deriv {y : ℝ} (hy : |y| < 2) : HasDerivAt axisZ (speed y) y :=
  axis_diff (Z_diff (axis_strip hy)).hasDerivAt

@[simp] theorem axisZ_zero : axisZ 0 = π/2 := by
  simpa [axisZ,axis,curve,Complex.div_ofNat_re] using congrArg Complex.re (Z_line 0)

@[simp] theorem axisH_zero : axisH 0 = log (π/2) := by simp [axisH,axis]

@[simp] theorem speed_zero : speed 0 = -π/4 := by
  have hh := abs_le.mp (Z_axis (y := 0) le_rfl (by norm_num))
  unfold speed
  linarith

@[simp] theorem axisR_zero : axisR 0 = 2/π := by
  have hh := abs_le.mp (r_axis (y := 0) le_rfl (by norm_num))
  unfold axisR
  linarith

theorem axisH_deriv : HasDerivAt axisH (-1/2) 0 := by
  have hh := axis_diff (H_deriv (axis_strip (y := 0) (by norm_num)))
  have he : r (axis 0) = ↑(2/π:ℝ) := by simp [axis,r,F]
  rw [he,Complex.im_ofReal_mul,show (deriv Z (axis 0)).im = -π/4 from speed_zero,
    show 2/π*(-π/4) = -(1:ℝ)/2 by field_simp; norm_num] at hh
  exact hh

theorem speed_near {y : ℝ} (hy : y ∈ Icc (0:ℝ) 0.005) :
    -0.8 ≤ speed y ∧ speed y ≤ -0.78 := by
  have he := abs_le.mp (Z_axis hy.1 hy.2)
  have hl := pow_le_pow_left₀ hy.1 hy.2 2
  have hh := mul_le_mul (pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 3) hy.2 hy.1 (by norm_num)
  unfold speed
  constructor <;> linarith only [he.1,he.2,hl,hh,pi_gt_d6,pi_lt_d6,
    mul_nonneg (pow_nonneg pi_pos.le 3) hy.1]

theorem axisZ_near {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.002) :
    π/2-0.8*y ≤ axisZ y ∧ axisZ y ≤ π/2 := by
  rcases hy.eq_or_lt with h | h
  · subst y; simp
  have hh (t : ℝ) (ht : t ∈ Icc 0 y) : HasDerivAt axisZ (speed t) t := by
    apply axisZ_deriv
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope axisZ speed h
    (fun z hz => (hh z hz).continuousAt.continuousWithinAt)
    (fun z hz => hh z (Ioo_subset_Icc_self hz))
  rw [axisZ_zero,sub_zero,eq_div_iff h.ne'] at he
  obtain ⟨hl,hr⟩ := speed_near (y := t) ⟨ht.1.le,by linarith [ht.2]⟩
  constructor <;> nlinarith

theorem value_eq {δ : ℝ} {T : ℝ → ℝ} {y : ℝ} (hy : |y| < 2) :
    value (test δ) T y = weightShift (T y)+axisH y+δ*y*(y-2)-(2*T y/π)*axisZ y := by
  have hw : Path.xy 0 (-y) = axis y := by simp [Path.xy,axis,mul_comm]
  unfold value phase axisH axisZ
  dsimp only
  rw [hw,(upper_eq (axis_strip hy)).1,(upper_eq (axis_strip hy)).2,
    show test δ (dual (axis y)) = test δ (axis y) from congrFun (self_dual δ) _,
    Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,test_re,axis_im,
    show (axis y).re = 0 by simp [axis]]
  ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.axisH_deriv
#print axioms Quantitative.Saddle.axisZ_near
#print axioms Quantitative.Saddle.value_eq

import StrongMainReduction

noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem exp_split (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : n+x ≤ |z|) :
    2.71828^n*(1+x+x^2/2+x^3/6+x^4/24+x^5/120) ≤ exp |z| := by
  refine le_trans ?_ (exp_le_exp.mpr hz)
  rw [Real.exp_add,show exp (n:ℝ) = exp 1 ^ n by simp]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
    (exp_floor hx) (by positivity) (by positivity)

theorem gap_exp (z : ℂ) : exp |κ*z.re|/2-1 ≤ gap z := by
  have he : exp |κ*z.re|/2 ≤ cosh (κ*z.re) := by
    rw [← cosh_abs,cosh_eq]
    linarith only [exp_pos (-|κ*z.re|)]
  exact sub_le_sub he (cos_le_one _)

theorem gap_center {z : ℂ} (h : 4.645 ≤ |z.re|) : 731 ≤ gap z := by
  have he := exp_split 7 (x := 0.29) (z := κ*z.re) (by norm_num)
    (le_trans (by norm_num) (dist_scale h (by norm_num)))
  linarith only [he,gap_exp z]

theorem gap_tube {z : ℂ} (h : 3.145 ≤ |z.re|) : 68 ≤ gap z := by
  have he := exp_split 4 (x := 0.93) (z := κ*z.re) (by norm_num)
    (le_trans (by norm_num) (dist_scale h (by norm_num)))
  linarith only [he,gap_exp z]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.gap_center
#print axioms Quantitative.Central.Kernel.gap_tube

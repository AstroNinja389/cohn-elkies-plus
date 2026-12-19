import StrongKernelDistances

noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem exp_7313 : exp 7.313 ≤ 1500 := by
  have he := Real.exp_bound' (x := 0.313) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [show (7.313:ℝ) = (7:ℕ)*1+313/1000 by norm_num,Real.exp_add,Real.exp_natCast_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 7)
    he (exp_pos _).le (by norm_num)).trans ?_
  norm_num

theorem exp_support {t : ℝ} (ht : t ∈ Icc a b) : 1/1500 ≤ exp (-(κ*t)) := by
  have he : exp (κ*t) ≤ 1500 := by
    refine le_trans (exp_le_exp.mpr ?_) exp_7313
    have hh := mul_le_mul_of_nonneg_left (show t ≤ 4.655 from ht.2) κ_pos.le
    unfold κ at *
    linarith only [hh,pi_lt_d6]
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) he

theorem angle_small {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.005) :
    1.57*y ≤ sin (κ*y) ∧ 0.5 ≤ cos (κ*y) := by
  have hl := mul_nonneg κ_pos.le hy
  have hh : κ*y ≤ 0.008 := by
    have he := mul_le_mul (show κ ≤ 1.571 by unfold κ; linarith [pi_lt_d6]) hu hy (by norm_num)
    linarith
  have hx : |κ*y| ≤ 1 := by rw [abs_of_nonneg hl]; linarith
  have hs := abs_le.mp (sin_bound hx)
  have hc := abs_le.mp (cos_bound hx)
  rw [abs_of_nonneg hl] at hs hc
  have he (n : ℕ) : (κ*y)^(n+1) ≤ 0.008^n*(κ*y) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hh _) hl
  have hk : 1.570796*y ≤ κ*y :=
    mul_le_mul_of_nonneg_right (by unfold κ; linarith [pi_gt_d6]) hy
  constructor
  · linarith only [hk,hs.1,he 2,he 4,hy]
  linarith only [hh,hc.1,pow_le_pow_left₀ hl hh 2,pow_le_pow_left₀ hl hh 4]

theorem k_negative {z : ℂ} (h : admissible z) (hy : 0 ≤ z.im) (hu : z.im ≤ 0.005) :
    (k z).re ≤ -(0.785*z.im)*exp (-(κ*|z.re|)) := by
  obtain ⟨hl,hc⟩ := angle_small hy hu
  have hh : 4*gap z ≤ 2*exp (κ*|z.re|) := by
    have he : cosh (κ*z.re) = cosh (κ*|z.re|) := by
      rw [← cosh_abs (κ*z.re),abs_mul,abs_of_pos κ_pos]
    have hn : exp (-(κ*|z.re|)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg κ_pos.le (abs_nonneg _)))
    rw [gap,he,Real.cosh_eq]
    linarith
  rw [k_re h,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀
    (mul_pos (by norm_num) (gap_pos h)) (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hl (exp_pos (κ*|z.re|)).le,
    mul_le_mul_of_nonneg_left hh hy]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.exp_support
#print axioms Quantitative.Central.Kernel.k_negative

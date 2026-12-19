import StrongKernelLower

noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem k_nonneg {z : ℂ} {d : ℝ} (hd : 0 < d) (hu : d < 2)
    (hz : z.im = -d) : 0 ≤ (k z).re := by
  have h : admissible z := .inr ⟨by linarith,by linarith⟩
  have ht : κ*d < π := by unfold κ; nlinarith [pi_pos]
  rw [k_re h,hz,mul_neg,sin_neg,neg_neg]
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_pos κ_pos hd).le ht.le)
    (mul_pos (by norm_num) (gap_pos h)).le

theorem k_shallow {z : ℂ} {d : ℝ} (hd : 0.45 ≤ d) (hu : d < 2)
    (hz : z.im = -d) : (k z).re ≤ 2*(2-d) := by
  have h : admissible z := .inr ⟨by linarith,by linarith⟩
  have ht : κ*d < π := by unfold κ; nlinarith [pi_pos]
  have hl : 0.7 ≤ κ*d := by
    have hh := mul_le_mul_of_nonneg_left hd κ_pos.le
    unfold κ at *
    linarith [pi_gt_d6]
  have hc : cos (κ*d) ≤ 0.8 := by
    refine (cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0.7) ht.le hl).trans ?_
    have he := (abs_le.mp (cos_bound (by norm_num : |(0.7:ℝ)| ≤ 1))).2
    norm_num at he
    linarith
  have hg : 0.2 ≤ gap z := by
    rw [gap,hz,mul_neg,cos_neg]
    linarith [one_le_cosh (κ*z.re)]
  have hs : sin (κ*d) ≤ 1.6*(2-d) := by
    rw [← sin_pi_sub]
    refine (sin_le (by linarith : 0 ≤ π-κ*d)).trans ?_
    have hh := mul_le_mul_of_nonneg_right (show κ ≤ 1.6 by unfold κ; linarith [pi_lt_d6])
      (sub_nonneg.mpr hu.le)
    unfold κ at *
    linarith
  rw [k_re h,hz,mul_neg,sin_neg,neg_neg,div_le_iff₀ (mul_pos (by norm_num) (gap_pos h))]
  linarith only [hs,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hu.le)]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.k_shallow

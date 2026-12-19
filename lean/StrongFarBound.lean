import StrongZFar

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem Z_far_bound {w : ℂ} (hw : w ∈ strip) (hs : 4 ≤ |w.re|) :
    ‖deriv fullZ w‖ ≤ 12/|w.re|^2 := by
  obtain ⟨hl,ht⟩ := cosh_far hs
  have hp := Complex.abs_re_le_norm w
  have hn : 0 < ‖w‖ := by linarith
  have ha : 0 < |w.re| := by linarith
  have he : ‖2/w-I‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,Complex.norm_ofNat,Complex.norm_I]
    have hx : 2/‖w‖ ≤ 1 := (div_le_one hn).mpr (by linarith)
    linarith
  rw [Z_far_formula hw (norm_pos_iff.mp hn)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_div,norm_neg,Complex.norm_ofNat,norm_pow,norm_mul,norm_mul,
    norm_div,norm_one,norm_pow,Complex.norm_of_nonneg k_pos.le]
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (pow_pos ha 2) (pow_le_pow_left₀ ha.le hp 2)
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by positivity : 0 < |w.re|^2/4) hl
  refine (add_le_add (mul_le_mul h₁ ht (norm_nonneg _) (by positivity))
    (mul_le_mul he (mul_le_mul h₂ (show k ≤ 1 by linarith [k_bound])
      k_pos.le (by positivity)) (by have := k_pos; positivity) (by norm_num))).trans ?_
  field_simp
  norm_num

end Quantitative.Saddle
#print axioms Quantitative.Saddle.Z_far_bound

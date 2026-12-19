import StrongHFormula

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

theorem sinh_norm (x : ℂ) : |x.re| ≤ ‖Complex.sinh x‖ := by
  have hh := Real.self_le_sinh_iff.mpr (abs_nonneg x.re)
  refine hh.trans ?_
  rw [Complex.sinh,norm_div,Complex.norm_ofNat,Real.sinh_eq]
  rcases le_total 0 x.re with hp | hn
  · rw [abs_of_nonneg hp]
    have he := norm_sub_norm_le (Complex.exp x) (Complex.exp (-x))
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at he
    linarith
  rw [abs_of_nonpos hn,neg_neg]
  have he := norm_sub_norm_le (Complex.exp (-x)) (Complex.exp x)
  rw [norm_sub_rev,Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at he
  linarith

theorem hsinh_lower (w : ℂ) : 2*(k*|w.re|) ≤ ‖Complex.sinh (2*((k:ℂ)*w))‖ := by
  refine le_trans (le_of_eq ?_) (sinh_norm _)
  rw [two_mul ((k:ℂ)*w),Complex.add_re,Complex.re_ofReal_mul,← two_mul,
    abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_mul,abs_of_pos k_pos]

theorem H_far {w : ℂ} (hw : |w.im| ≤ 1) (hs : 1 ≤ |w.re|) :
    ‖deriv H w‖ ≤ 3 := by
  have h₀ : w ∈ strip := show |w.im| < 2 by linarith
  have hp : 1 ≤ ‖w‖ := hs.trans (Complex.abs_re_le_norm _)
  have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh : ‖h w‖ ≤ 2*|w.re| := by
    have hu : ‖w‖ ≤ |w.re|+|w.im| := by
      have he := norm_add_le (w.re:ℂ) ((w.im:ℂ)*I)
      rwa [Complex.re_add_im,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs] at he
    unfold h
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_I]
    linarith
  have hm := hsinh_lower w
  have hk := k_pos
  have ha : 0 < |w.re| := by linarith
  have hl : 0 < ‖Complex.sinh (2*((k:ℂ)*w))‖ := lt_of_lt_of_le (by positivity) hm
  rw [H_formula h₀ hn]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,norm_one,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg hk.le]
  have ht : 2*k*‖h w‖/‖Complex.sinh (2*((k:ℂ)*w))‖ ≤ 2 := (div_le_iff₀ hl).mpr (show 2*k*‖h w‖ ≤ 2*‖Complex.sinh (2*((k:ℂ)*w))‖ by
    linarith only [hm,mul_le_mul_of_nonneg_left hh hk.le])
  have hu : 1/‖w‖ ≤ 1 := (div_le_iff₀ (by linarith : 0 < ‖w‖)).mpr (by linarith)
  linarith only [ht,hu]

end Quantitative.Central
#print axioms Quantitative.Central.sinh_norm
#print axioms Quantitative.Central.H_far

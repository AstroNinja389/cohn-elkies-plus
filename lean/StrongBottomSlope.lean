import StrongZSpeed

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem cosh_minor (x : ℝ) : 1+x^2/2 ≤ cosh x := by
  have hh := self_le_sinh_iff.mpr (abs_nonneg (x/2))
  rw [← Real.abs_sinh] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,sq_abs] at he
  have hu := Real.cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cosh_sq] at hu
  linarith

theorem sinh_minor (s : ℝ) : k*s^2 ≤ s*sinh (k*s) := by
  rcases le_total 0 s with hs | hs
  · linarith only [mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr
      (mul_nonneg k_pos.le hs)) hs]
  linarith only [mul_le_mul_of_nonpos_left (Real.sinh_le_self_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos k_pos.le hs)) hs]

theorem bottom_sign (s : ℝ) :
    k*s^2*(s^2+4) ≤ 8*s*cosh (k*s)*sinh (k*s) := by
  have hk : 1 ≤ 4*k^2 := by unfold k; nlinarith [pi_gt_three]
  have hp := k_pos
  have hh := mul_le_mul (sinh_minor s) (cosh_minor (k*s))
    (by positivity) ((by positivity : 0 ≤ k*s^2).trans (sinh_minor s))
  linarith only [hh,mul_le_mul_of_nonneg_right hk (show 0 ≤ k*s^4 by positivity),
    mul_nonneg hp.le (sq_nonneg s)]

theorem bottom_ratio {s : ℝ} (hn : s ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ HasDerivAt
      (fun t : ℝ => t^2/(t^2+4)*(cosh (k*t)/sinh (k*t))) a s := by
  have hi := hasDerivAt_id' s
  have h₁ := (hi.fun_pow 2).fun_div ((hi.fun_pow 2).add_const 4) (by positivity)
  have hl := Real.sinh_ne_zero.mpr (mul_ne_zero k_pos.ne' hn)
  have h₂ := (hasDerivAt_cosh (k*s)).fun_div (hasDerivAt_sinh (k*s)) hl
  rw [← pow_two,← pow_two,show sinh (k*s)^2-cosh (k*s)^2 = -1 by rw [Real.cosh_sq]; ring] at h₂
  have hh := h₁.fun_mul (h₂.comp s (hi.const_mul k))
  refine ⟨_,?_,hh⟩
  simp only [Function.comp_apply]
  have hp : 0 < sinh (k*s)^2 := sq_pos_of_ne_zero hl
  have ht := bottom_sign s
  rw [mul_comm k s] at hp hl ht
  norm_num
  field_simp
  rw [zero_mul,le_div_iff₀ hp]
  linarith only [ht]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.bottom_ratio

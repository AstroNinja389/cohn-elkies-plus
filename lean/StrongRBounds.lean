import StrongRParts

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem r_weight {a : ℝ} (ha : 0 < a) (s y : ℝ) :
    (s^2+a)/((s^2+a)^2+(2*s*y)^2) ≤ a/(a^2+0) := by
  rw [add_zero,sq a,div_mul_eq_div_div,div_self ha.ne',div_le_div_iff₀ (by positivity) ha]
  linarith only [mul_nonneg ha.le (sq_nonneg s),sq_nonneg (s^2),sq_nonneg (2*s*y)]

theorem r_term_re {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) (n : ℕ) :
    (rTerm (line y 0) n).re ≤ (rTerm (line y s) n).re := by
  rw [(r_parts hy 0 n).1,(r_parts hy s n).1,sub_le_sub_iff_left,
    mul_div_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := r_weight (show 0 < height n^2-y^2 by nlinarith [height_min n,hy.1,hy.2]) s y
  simpa [rDen] using he

theorem r_term_im {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ -(rTerm (line y s) n).im := by
  rw [(r_parts hy s n).2]
  have := hy.1
  exact div_nonneg (by positivity) (rDen_pos hy s n).le

theorem r_term_first {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    0.13*s*y ≤ 4/π * -(rTerm (line y s) 0).im := by
  have hh : rDen s y (height 0) ≤ 305 := by
    have h₁ : s^2+(height 0^2-y^2) ≤ 17 := by norm_num [height]; nlinarith
    have h₂ : 0 ≤ s^2+(height 0^2-y^2) := by norm_num [height]; nlinarith [hy.1,hy.2]
    have h₃ : 2*s*y ≤ 4 := by nlinarith [hy.1,hy.2]
    unfold rDen
    linarith only [pow_le_pow_left₀ h₂ h₁ 2,
      pow_le_pow_left₀ (mul_nonneg (by positivity) hy.1.le) h₃ 2]
  rw [(r_parts hy s 0).2,div_mul_div_comm,le_div_iff₀ (mul_pos pi_pos (rDen_pos hy s 0))]
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul pi_lt_d6.le hh (rDen_pos hy s 0).le
    (by norm_num)) (mul_nonneg (by positivity : 0 ≤ 0.13*s) hy.1.le)
  refine hl.trans ?_
  norm_num [height]
  linarith only [mul_nonneg hs hy.1.le]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.r_term_re
#print axioms Quantitative.Saddle.r_term_first

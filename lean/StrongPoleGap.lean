import StrongPoleParts
import StrongPoleSum

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem Rdiff {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (s : ℝ) :
    0 ≤ Rpart a 0 - Rpart a s ∧ Rpart a 0 - Rpart a s ≤ s^2*(1/b^3) := by
  have hp := hb.trans_le ha
  have he : Rpart a 0 - Rpart a s = s^2/(a*(a^2+s^2)) := by
    unfold Rpart
    field_simp
    ring
  rw [he,mul_one_div]
  refine ⟨by positivity,div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_⟩
  linarith only [pow_le_pow_left₀ hb.le ha 3,mul_nonneg hp.le (sq_nonneg s)]

theorem pole_weights (n : ℕ) :
    0 ≤ 1-2/pole n ∧ 0 ≤ 1+2/pole n ∧ 1+2/pole n ≤ 2 := by
  have hp : 0 < pole n := by linarith [pole_min n]
  have hh : 2/pole n ≤ 1 := (div_le_one hp).mpr (pole_min _)
  exact ⟨by linarith,by positivity,by linarith⟩

theorem term_gap {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) (n : ℕ) :
    (term (line y 0) n).re - (term (line y s) n).re ≤ 8/π*s^2*(1/(pole n)^3) := by
  have hb : 0 < pole n := by linarith [pole_min n]
  have hu := Rdiff hb (show pole n ≤ pole n+y by linarith [hy.1]) s
  have hl := Rdiff (show 0 < pole n-y by linarith [hy.2,pole_min n]) le_rfl s
  obtain ⟨hn,_,hp⟩ := pole_weights n
  have ht := mul_le_mul hp hu.2 hu.1 (by norm_num)
  rw [term_re,term_re,← mul_sub,show 8/π*s^2*(1/(pole n)^3) =
    4/π*(2*(s^2*(1/(pole n)^3))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [ht,mul_nonneg hn hl.1]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.term_gap

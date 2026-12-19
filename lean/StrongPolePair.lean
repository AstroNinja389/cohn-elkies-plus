import StrongZSpeed

/-! Pair the upper pole of index n with the lower pole of index n+1.
The former has the larger numerator and the smaller denominators. -/
noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

def changeR (s t a : ℝ) := Rpart a s - Rpart a t

theorem change_eq {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    changeR s t a = a*(t^2-s^2)/((a^2+s^2)*(a^2+t^2)) := by
  unfold changeR Rpart
  field_simp
  ring

theorem change_pos {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (ht : s ≤ t) :
    0 ≤ changeR s t a := by
  rw [change_eq ha]
  exact div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (pow_le_pow_left₀ hs ht 2)))
    (by positivity)

theorem cross_num {b y : ℝ} (hb : 2 ≤ b) (hy : 0 ≤ y) :
    (1-2/(b+4))*(b+4-y) ≤ (1+2/b)*(b+y) := by
  have hp : 0 < b := by linarith
  have hl : 0 ≤ 1-2/(b+4) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have he : (1-2/(b+4))*(b+4) = (1+2/b)*b := by field_simp; ring
  linarith only [he,mul_nonneg hl hy,mul_nonneg (show 0 ≤ 1+2/b by positivity) hy]

theorem cross_pair {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (n : ℕ) :
    (1-2/pole (n+1))*changeR s t (pole (n+1)-y) ≤
    (1+2/pole n)*changeR s t (pole n+y) := by
  have he : pole (n+1) = pole n + 4 := by unfold pole; push_cast; ring
  have hn := pole_min n
  have hl : 0 < pole n+y := by linarith [hy.1]
  have hu : pole n+y ≤ pole (n+1)-y := by linarith [hy.2]
  have hh := cross_num hn hy.1.le
  rw [← he] at hh
  have hq := sub_nonneg.mpr (pow_le_pow_left₀ hs ht 2)
  rw [change_eq (hl.trans_le hu),change_eq hl,← mul_div_assoc,← mul_div_assoc,
    ← mul_assoc,← mul_assoc]
  refine div_le_div₀ (mul_nonneg (mul_nonneg (pole_weights _).2.1 hl.le) hq)
    (mul_le_mul_of_nonneg_right hh hq) (by positivity) ?_
  have hd := pow_le_pow_left₀ hl.le hu 2
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.cross_pair

import StrongAxisValue

/-! A logarithmic derivative bound for Z on the imaginary axis.
Reflection in depth one reduces the sine estimate to [0,π/2]. -/
noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

def ratioSlope (y : ℝ) := 2/(y*(2-y))-2*k/sin (2*(k*y))

theorem sine_floor {y : ℝ} (hy : 0 < y) (_hu : y ≤ 1) :
    2*k*y*(1-0.412*y^2) ≤ sin (2*(k*y)) := by
  refine le_trans ?_ (sin_ge_sub_cube (by have := k_pos; positivity))
  have hh : (2*k)^2 ≤ 6*0.412 := by
    unfold k
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ k*y^3 by have := k_pos; positivity)]

theorem rational_floor {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    0.25 ≤ 2/(y*(2-y))-1/(y*(1-0.412*y^2)) := by
  have hh : 0 < 1-0.412*y^2 := by nlinarith
  have ht : 0 < 2-y := by linarith
  have hc : y^3 ≤ y^2 := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg y)]
  have ha : 0 < 1-y^2*0.412 := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hc hy.le,mul_le_mul_of_nonneg_left
    (sq_nonneg (1-y)) hy.le,mul_le_mul_of_nonneg_left hu hy.le,hy]

theorem ratio_left {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) : 0.25 ≤ ratioSlope y := by
  have hh : 0 < 1-0.412*y^2 := by nlinarith
  have he : 0 < 2*k := mul_pos two_pos k_pos
  refine (rational_floor hy hu).trans (sub_le_sub_left ?_ _)
  have hl := sine_floor hy hu
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hl) (by positivity)]
  linarith only [hl]

theorem ratio_bound {y : ℝ} (hy : 0 < y) (hu : y < 2) : 0.25 ≤ ratioSlope y := by
  rcases le_total y 1 with h | h
  · exact ratio_left hy h
  have hh := ratio_left (y := 2-y) (by linarith) (by linarith)
  rwa [ratioSlope,sub_sub_cancel,mul_comm (2-y),
    show 2*(k*(2-y)) = π-2*(k*y) by unfold k; ring,sin_pi_sub] at hh

end Quantitative.Saddle
#print axioms Quantitative.Saddle.ratio_bound

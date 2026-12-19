import StrongHyperbolicParts
import StrongStripPrimitive

/-! Strict positivity on the whole open strip follows directly
from the hyperbolic formula, including both sides of the real line. -/
noncomputable section
open Real
namespace Quantitative.Central

theorem hsinh (s : ℝ) : π*s^2 ≤ 2*s*sinh (2*(k*s)) := by
  rcases le_total 0 s with hp | hn
  · have hh := self_le_sinh_iff.mpr (mul_nonneg two_pos.le (mul_nonneg k_pos.le hp))
    have ht := mul_le_mul_of_nonneg_left hh hp
    unfold k at *
    linarith only [ht]
  · have hh := self_le_sinh_iff.mpr
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos two_pos.le
        (mul_nonpos_of_nonneg_of_nonpos k_pos.le hn)))
    rw [sinh_neg] at hh
    have ht := mul_le_mul_of_nonpos_left hh hn
    unfold k at *
    linarith only [ht]

theorem vsin {t : ℝ} (ht : |t| < 2) (hn : t ≠ 0) :
    0 < t*(2+t)*sin (2*(k*t)) := by
  have hh : |2*(k*t)| < π := by
    rw [abs_mul,abs_mul,abs_of_pos two_pos,abs_of_pos k_pos]
    have he := mul_lt_mul_of_pos_left ht k_pos
    unfold k at *
    linarith
  have hu : 0 < 2+t := by linarith [(abs_lt.mp ht).1]
  rcases lt_or_gt_of_ne hn with h | h
  · have he := sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg k_pos h)) (abs_lt.mp hh).1
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h hu) he
  exact mul_pos (mul_pos h hu) (sin_pos_of_pos_of_lt_pi (by have := k_pos; positivity)
    (abs_lt.mp hh).2)

theorem Z_pos {w : ℂ} (hw : w ∈ strip) : 0 < (Z w).re := by
  by_cases hn : w = 0
  · rw [hn,← Complex.ofReal_zero,Z_line]
    exact curve_pos _
  rw [real_Z hw hn]
  apply div_pos _ (mul_pos (Complex.normSq_pos.mpr hn) (denom_pos (kw_im hw)))
  rw [Complex.normSq_apply]
  have hs := hsinh w.re
  have ht := mul_le_mul_of_nonneg_left (neg_one_le_sin (2*(k*w.im))) (sq_nonneg w.re)
  have he := mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg w.re)
  by_cases hy : w.im = 0
  · have hx : w.re ≠ 0 := fun h => hn (Complex.ext h hy)
    simp only [hy,mul_zero,sin_zero]
    linarith only [hs,he,sq_pos_of_ne_zero hx]
  linarith only [hs,ht,he,vsin (t := w.im) hw hy,sq_nonneg w.re]

end Quantitative.Central
#print axioms Quantitative.Central.Z_pos

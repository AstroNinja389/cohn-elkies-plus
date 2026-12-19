import StrongCentralScale
import StrongCertificate

noncomputable section
open Real
namespace Quantitative.Central

theorem tanh_lower {x : ℝ} (hx : 0 ≤ x) :
    x-x^3/3 ≤ tanh x := by
  have he := sum_le_exp_of_nonneg (show 0 ≤ 2*x by positivity) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hm := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 1-x+x^3/3 by
      linarith only [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by positivity)])
  have hs : 1 + x-x^3/3 ≤ exp (2*x)*(1-x+x^3/3) := by
    linarith only [hm,show 0 ≤ x^6 by positivity,show 0 ≤ x^7 by positivity]
  rw [tanh_eq,exp_neg]
  have hp := exp_pos x
  rw [le_div_iff₀ (by positivity)]
  rw [two_mul,exp_add] at hs
  field_simp
  linarith only [hs]

theorem curve_even (s : ℝ) : (curve (-s)).re = (curve s).re := by
  by_cases hn : s = 0
  · simp [hn]
  simp only [curve,ite_eq_right hn,ite_eq_right (neg_ne_zero.mpr hn),Complex.sub_re,
    Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,mul_neg,neg_div,Real.tanh_neg,
    div_neg,neg_neg]

theorem curve_cubic_pos {s : ℝ} (hs : 0 < s) :
    1-2*(curve s).re/π ≤ 0.206*s^2 := by
  have hh := tanh_lower (show 0 ≤ π*s/4 by positivity)
  simp only [curve,ite_eq_right hs.ne',Complex.sub_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,
    neg_zero,sub_zero]
  have hq : π^2/48 ≤ 0.206 := by simpa [q,C,show 2*(π^2/96)=π^2/48 by ring] using q_bounds.2
  refine le_trans (b := π^2/48*s^2) ?_ (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
  field_simp
  linarith only [hh]

theorem curve_cubic (s : ℝ) :
    1-2*(curve s).re/π ≤ 0.206*s^2 := by
  rcases lt_trichotomy s 0 with hn | hz | hp
  · simpa only [curve_even,neg_sq] using
      curve_cubic_pos (neg_pos.mpr hn)
  · subst s
    simp [curve,Complex.div_ofNat_re]
    field_simp
    linarith
  exact curve_cubic_pos hp

end Quantitative.Central
#print axioms Quantitative.Central.tanh_lower
#print axioms Quantitative.Central.curve_cubic

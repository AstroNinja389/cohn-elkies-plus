import StrongExteriorRatio
import StrongSlitTips

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central.Exterior

theorem inverted_p {v : ℂ} (hv : v ≠ 0) : p (R/v) = -ratio v := by
  rw [p,ratio,show 1+(R:ℂ)/v = (R+v)/v by rw [add_div,div_self hv,add_comm],
    show 1-(R:ℂ)/v = (v-R)/v by rw [sub_div,div_self hv],div_div_div_cancel_right₀ hv,
    ← neg_sub (R:ℂ) v,div_neg_eq_neg_div]

theorem log_turn {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + ↑π*I := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have ha : z.arg < 0 := not_le.mp (fun h => hz.not_ge (Complex.arg_nonneg_iff.mp h))
  have he : Complex.exp (Complex.log z + ↑π*I) = -z := by
    rw [Complex.exp_add,Complex.exp_log hn,Complex.exp_pi_mul_I,mul_neg_one]
  rw [← he]
  apply Complex.log_exp
  · rw [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.log_im]
    linarith [Complex.neg_pi_lt_arg z,pi_pos]
  rw [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.log_im]
  linarith

theorem inverted_W {v : ℂ} (hy : v.im < 0) : u (R/v) = W v := by
  have hv : v ≠ 0 := by rintro rfl; simp at hy
  have hn : (R:ℂ)-v ≠ 0 := (ratio_domain (.inl hy.ne)).1
  have hi : (ratio v).im < 0 := by
    rw [ratio_im]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos R_pos) hy)
      (Complex.normSq_pos.mpr hn)
  have he := Complex.slitPlane_ne_zero (ratio_domain (.inl hy.ne)).2
  rw [u,inverted_p hv,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr he),
    log_turn hi,W_exp he,Complex.ofReal_mul]
  congr 1
  ring

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.inverted_W

import StrongPoissonMajorant

noncomputable section
open Real Set MeasureTheory
namespace Quantitative.Central.Kernel

def segment (d x t : ℝ) := (arctan ((x+t)/d)-arctan ((x-t)/d))/π

theorem segment_deriv {d : ℝ} (hd : 0 < d) (x t : ℝ) :
    HasDerivAt (segment d x) (P d (x-t)/π+P d (x+t)/π) t := by
  have hi := hasDerivAt_id' t
  have hp := (hasDerivAt_arctan _).comp t ((hi.const_add x).div_const d)
  have hn := (hasDerivAt_arctan _).comp t ((hi.const_sub x).div_const d)
  convert (hp.fun_sub hn).div_const π using 1
  · rfl
  unfold P
  field_simp
  ring

theorem segment_total {d : ℝ} (hd : 0 < d) (x : ℝ) :
    segment d x b-segment d x a ≤ 1 := by
  have hl : 0 ≤ segment d x a := by
    unfold segment
    exact div_nonneg (sub_nonneg.mpr (arctan_strictMono.monotone
      (div_le_div_of_nonneg_right (by unfold a; linarith) hd.le))) pi_pos.le
  have hu : segment d x b ≤ 1 := by
    unfold segment
    rw [div_le_one pi_pos]
    linarith [arctan_lt_pi_div_two ((x+b)/d),neg_pi_div_two_lt_arctan ((x-b)/d)]
  linarith

theorem U_total {w : ℂ} {d : ℝ} (hw : regular w)
    (hd : 0 < d) (hu : d < 2) (he : w.im-τ = -d) : (U w).re ≤ 0.00967 := by
  let f (t : ℝ) := P d (w.re-t)/π+P d (w.re+t)/π
  have hf : Continuous f := by
    unfold f P
    fun_prop (disch := intros; positivity)
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hh (t : ℝ) (_ : t ∈ Icc a b) : (both k w t).re ≤ f t := by
    have hl := half_plane (z := shift w t) hd hu (by rw [shift_im,he])
    have hr := half_plane (z := shift w (-t)) hd hu (by rw [shift_im,he])
    rw [shift_re] at hl hr
    rw [sub_neg_eq_add] at hr
    rw [both,Complex.add_re]
    exact add_le_add hl hr
  have ht := intervalIntegral.integral_mono_on ab.le (re_int hw) hi hh
  have hx : (∫ t in a..b, f t) = segment d w.re b-segment d w.re a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => segment_deriv hd _ t) hi
  rw [U_re hw]
  refine (mul_le_mul_of_nonneg_left (ht.trans (hx.le.trans (segment_total hd w.re)))
    (div_pos mass_pos (sub_pos.mpr ab)).le).trans ?_
  norm_num [mass,a,b]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.U_total

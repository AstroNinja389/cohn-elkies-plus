import StrongCentralCurve

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

theorem vertical_slope {Z : ℂ → ℂ} {w : ℂ} (hy : 0 ≤ w.im)
    (hu : ‖w‖ ≤ 0.005)
    (hd : ∀ z, ‖z‖ ≤ 0.005 → DifferentiableAt ℂ Z z ∧ 0.78 ≤ -(deriv Z z).im) :
    (Z w.re).re+0.78*w.im ≤ (Z w).re := by
  let f (z : ℂ) := (w.re:ℂ)+z*I
  let g (t : ℝ) := (Z (f t)).re
  let g' (t : ℝ) := -(deriv Z (f t)).im
  have he : f w.im = w := Complex.re_add_im w
  have hh (t : ℝ) (ht : t ∈ Icc 0 w.im) : ‖f t‖ ≤ 0.005 := by
    refine le_trans (b := ‖w‖) ?_ hu
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [f]
    nlinarith [ht.1,ht.2]
  have hg (t : ℝ) (ht : t ∈ Icc 0 w.im) : HasDerivAt g (g' t) t := by
    have hf : HasDerivAt f I (t:ℂ) := by
      simpa only [one_mul,f] using (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (w.re:ℂ))
    have hj := (((hd _ (hh t ht)).1.hasDerivAt).comp (t:ℂ) hf).real_of_complex
    rw [Complex.mul_I_re] at hj
    exact hj
  have hs : g 0+0.78*w.im ≤ g w.im := by
    rcases hy.eq_or_lt with hz | hp
    · rw [← hz]; simp
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope g g' hp
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => hg x (Ioo_subset_Icc_self hx))
    have h₀ : 0.78 ≤ g' t := (hd _ (hh t (Ioo_subset_Icc_self ht))).2
    rw [ht',sub_zero,le_div_iff₀ hp] at h₀
    linarith
  unfold g at hs
  rw [he] at hs
  simpa [f] using hs

theorem vertical_gain {Z : ℂ → ℂ} (hr : ∀ s : ℝ, Z s = curve s)
    (hd : ∀ z, ‖z‖ ≤ 0.005 → DifferentiableAt ℂ Z z ∧ 0.78 ≤ -(deriv Z z).im)
    {w : ℂ} (hy : 0 ≤ w.im) (hu : ‖w‖ ≤ 0.005) :
    1-2*(Z w).re/π+0.495*w.im ≤ 0.206*w.re^2 := by
  have he := vertical_slope hy hu hd
  rw [hr] at he
  refine le_trans ?_ (curve_cubic w.re)
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_right pi_lt_d2.le hy,hy]

theorem slope_from_expansion {w z' : ℂ} (hw : ‖w‖ ≤ 0.005)
    (hz : ‖z'+I*(π/4:ℝ)+(↑(π^3/48:ℝ):ℂ)*w‖ ≤ 0.50*‖w‖^2) :
    0.78 ≤ -z'.im := by
  have hm := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hz)
  rw [Complex.add_im,Complex.add_im,Complex.I_mul_im,Complex.ofReal_re,Complex.im_ofReal_mul] at hm
  have hi := (neg_le_abs _).trans ((Complex.abs_im_le_norm w).trans hw)
  have hc : π^3/48 ≤ 0.65 := by linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 3]
  have hh := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ π^3/48)
  linarith only [hh,hm,hc,pi_gt_d6,pow_le_pow_left₀ (norm_nonneg _) hw 2]

end Quantitative.Central
#print axioms Quantitative.Central.vertical_gain
#print axioms Quantitative.Central.slope_from_expansion

import StrongVerticalZ

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem H_deriv_re {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) :
    (deriv fullH (axis y)).re = 0 := by
  rw [H_axis_slope hy,Complex.mul_re,real_r hy,verticalZ.first (Ioo_subset_Icc_self hy)]
  ring

theorem H_deriv_im {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) :
    (deriv fullH (axis y)).im = axisR y*dz y := by
  refine axis_extend (f := fun t => (deriv fullH (axis t)).im) ?_
    (axisR_cont.mul dz_cont) ?_ hy
  · intro x hx
    exact (Complex.continuous_im.continuousAt.comp
      ((full_analytic (axis_wall hx)).2.deriv.continuousAt.comp
        axis_cont.continuousAt)).continuousWithinAt
  intro x hx
  rw [H_axis_slope hx,Complex.mul_im,real_r hx,zero_mul,add_zero]
  rfl

theorem verticalH : Vertical fullH := by
  refine ⟨fun _ hw => (full_analytic hw).2,?_⟩
  let g (t : ℝ) := (I*fullH (axis t)).re
  have he : fullH (axis 0) = ↑(log (π/2)) := by
    rw [(upper_eq (axis_strip (by norm_num : |(0:ℝ)| < 2))).2]; simp [axis]
  intro y hy
  rcases hy.1.eq_or_lt with h | h
  · subst y; rw [he,Complex.ofReal_im]
  have hc : ContinuousOn g (Icc 0 y) := by
    intro x hx
    have hu := axis_wall (y := x) ⟨hx.1,hx.2.trans hy.2⟩
    exact (axis_diff ((full_diff hu).2.1.hasDerivAt.const_mul I)).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Ioo 0 y) : HasDerivAt g 0 x := by
    have ht : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1,hx.2.trans_le hy.2⟩
    have hh := axis_diff ((full_diff (axis_wall (Ioo_subset_Icc_self ht))).2.1.hasDerivAt.const_mul I)
    rwa [Complex.I_mul_im,H_deriv_re ht] at hh
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h hc hd
  rw [sub_zero,eq_div_iff h.ne'] at hx
  simpa [g,he] using hx.symm

end Quantitative.Saddle
#print axioms Quantitative.Saddle.verticalH
#print axioms Quantitative.Saddle.H_deriv_im

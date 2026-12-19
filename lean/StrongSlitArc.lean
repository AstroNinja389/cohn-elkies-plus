import StrongSlitAngles
import StrongSlitTips

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

theorem ratio_polar {v : ℂ} (hy : 0 < v.im) (he : ‖v‖^2 = R^2+2*center*v.im) :
    (ratio v).arg = π-ang := by
  have hn := (ratio_domain (.inl hy.ne')).1
  let t := 2*R*v.im/Complex.normSq (R-v)/sin ang
  have ht : 0 < t := div_pos (div_pos (mul_pos (mul_pos two_pos R_pos) hy)
    (Complex.normSq_pos.mpr hn)) ang_pos
  have hp : ratio v = t * Complex.exp (↑(π-ang)*I) := by
    apply Complex.ext
    · rw [ratio_re,he,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,cos_pi_sub]
      unfold t center
      ring
    rw [ratio_im,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im,sin_pi_sub]
    exact (div_mul_cancel₀ _ ang_pos.ne').symm
  rw [hp,Complex.arg_ofReal_mul ht,Complex.arg_exp_mul_I]
  apply (toIocMod_eq_self _).mpr
  constructor <;> unfold ang <;> linarith [pi_pos]

theorem W_on_circle {v : ℂ} (hy : 0 < v.im) (he : ‖v‖^2 = R^2+2*center*v.im) :
    ∃ t : ℝ, 0 ≤ t ∧ W v = -(t:ℂ) := by
  have hn := Complex.slitPlane_ne_zero (ratio_domain (.inl hy.ne')).2
  let u := Complex.log (ratio v) * α + ↑(α*π)*I
  have hi : u.im = π := by
    unfold u
    rw [Complex.add_im,Complex.im_mul_ofReal,Complex.log_im,ratio_polar hy he,
      Complex.mul_I_im,Complex.ofReal_re]
    unfold α ang
    ring
  refine ⟨exp u.re,(exp_pos _).le,?_⟩
  rw [W_exp hn]
  change Complex.exp u = _
  apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,hi]

theorem circle_end {v : ℂ} (hy : v.im = 0) (he : ‖v‖^2 = R^2+2*center*v.im) :
    v = (R:ℂ) ∨ v = -(R:ℂ) := by
  rw [Complex.sq_norm,Complex.normSq_apply,hy] at he
  have hh : v.re^2 = R^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
  · left; exact Complex.ext h hy
  right
  exact Complex.ext (by simpa using h) (by simpa using hy)

theorem zeta_arc {v : ℂ} (hv : v ∈ arc center) :
    ContinuousAt zeta v ∧ ∃ x : ℝ, zeta v = ↑x ∧ |x| ≤ α*R := by
  obtain ⟨hy,he,_⟩ := arc_geom center_bounds.1 center_bounds.2 hv
  have hp := mul_pos α_pos R_pos
  rcases hy.eq_or_lt with h | h
  · rcases circle_end h.symm he with rfl | rfl
    · exact ⟨zeta_tips.2,α*R,by simp [zeta],(abs_of_pos hp).le⟩
    refine ⟨zeta_tips.1,-(α*R),?_,by rw [abs_neg,abs_of_pos hp]⟩
    have hn : -(R:ℂ) ≠ R := by
      intro hx
      have hh := congrArg Complex.re hx
      rw [Complex.neg_re,Complex.ofReal_re] at hh
      linarith [R_pos]
    simp [zeta,hn,W_zero.2,div_neg_eq_neg_div]
  obtain ⟨t,ht,hw⟩ := W_on_circle h he
  have hn : v ≠ R := by rintro rfl; simp at h
  refine ⟨(zeta_diff (.inl h.ne')).continuousAt,α*R*(-t+1)/(-t-1),?_,?_⟩
  · simp [zeta,hn,hw]
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_neg (show -t-1 < 0 by linarith),
    div_le_iff₀ (by linarith : 0 < -(-t-1))]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le

end Quantitative.Central
#print axioms Quantitative.Central.zeta_arc

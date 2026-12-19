import StrongKernelPanel

noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem k_bottom {z : ℂ} (h : admissible z) (hy : z.im = -2-τ) : (k z).re ≤ 0 := by
  rw [k_re h,hy,show κ*(-2-τ) = κ*(-τ)-π by unfold κ; ring,sin_sub_pi,neg_neg]
  refine div_nonpos_of_nonpos_of_nonneg (sin_neg_of_neg_of_neg_pi_lt ?_ ?_).le
    (by have := gap_pos h; positivity)
  · exact mul_neg_of_pos_of_neg κ_pos (neg_neg_of_pos τ_pos)
  unfold κ τ
  linarith [pi_pos]

theorem U_bottom (s : ℝ) : (U (Path.xy s (-2))).re ≤ 0 := by
  have hw : Path.xy s (-2) ∈ wall := by norm_num [wall]
  refine (U_le (C := 0) (regular_wall hw) ?_).trans (by norm_num)
  intro t ht
  obtain ⟨hl,hr⟩ := regular_wall hw t ht
  rw [both,Complex.add_re]
  exact add_nonpos (k_bottom hl (by rw [shift_im,Path.xy_im]))
    (k_bottom hr (by rw [shift_im,Path.xy_im]))

theorem small_tilt : 0 < κ*τ ∧ κ*τ < π/2 := by
  exact ⟨mul_pos κ_pos τ_pos,by unfold κ τ; linarith [pi_pos]⟩

theorem U_origin : 0 ≤ (U 0).re := by
  have hw : (0:ℂ) ∈ wall := by norm_num [wall]
  refine le_trans (by norm_num : (0:ℝ) ≤ mass*0) (U_ge (regular_wall hw) ?_)
  intro t ht
  obtain ⟨hl,hr⟩ := regular_wall hw t ht
  have he (x : ℝ) (h : admissible (shift 0 x)) : 0 ≤ (k (shift 0 x)).re := by
    rw [k_re h,shift_im,Complex.zero_im,zero_sub,mul_neg,sin_neg,neg_neg]
    exact (div_pos (sin_pos_of_pos_of_lt_pi small_tilt.1 (by linarith [small_tilt.2,pi_pos]))
      (mul_pos (by norm_num) (gap_pos h))).le
  rw [both,Complex.add_re]
  exact add_nonneg (he _ hl) (he _ hr)

theorem tilt_pos : 0 < 1-cos (κ*τ) := by
  have hh := sin_pos_of_pos_of_lt_pi small_tilt.1 (by linarith [small_tilt.2,pi_pos])
  nlinarith [sin_sq_add_cos_sq (κ*τ),cos_le_one (κ*τ)]

theorem gap_wall {w : ℂ} (hw : w ∈ wall) (t : ℝ) : 1-cos (κ*τ) ≤ gap (shift w t) := by
  unfold gap
  refine sub_le_sub (one_le_cosh _) ?_
  rw [shift_im,← cos_neg (κ*(w.im-τ))]
  have hh : κ*τ ≤ -(κ*(w.im-τ)) := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos κ_pos.le hw.2]
  rcases le_total (-(κ*(w.im-τ))) π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi small_tilt.1.le h hh
  have hu : -(κ*(w.im-τ)) ≤ π+π/2 := by
    have := mul_le_mul_of_nonneg_left hw.1 κ_pos.le
    linarith only [this,small_tilt.2,show 2*κ = π by unfold κ; ring]
  exact (cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) hu).trans
    (cos_nonneg_of_mem_Icc ⟨by linarith [small_tilt.1,pi_pos],small_tilt.2.le⟩)

theorem U_bounded : ∃ K : ℝ, ∀ w ∈ wall, (U w).re ≤ K := by
  let c := 1/(4*(1-cos (κ*τ)))
  refine ⟨mass*(c+c),?_⟩
  intro w hw
  refine U_le (regular_wall hw) ?_
  intro t ht
  obtain ⟨hl,hr⟩ := regular_wall hw t ht
  have he (x : ℝ) (h : admissible (shift w x)) : (k (shift w x)).re ≤ c := by
    rw [k_re h,← sin_neg]
    refine (div_le_div_of_nonneg_right (sin_le_one _) (mul_pos (by norm_num) (gap_pos h)).le).trans ?_
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) tilt_pos)
      (mul_le_mul_of_nonneg_left (gap_wall hw x) (by norm_num))
  rw [both,Complex.add_re]
  exact add_le_add (he _ hl) (he _ hr)

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.U_bounded
#print axioms Quantitative.Central.Kernel.U_bottom

import StrongMainStation

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem coeff_start {σ : ℝ} (hσ : 0 < σ) :
    2*threshold/π ≤ coeff σ 0.0006 := by
  have hh := (abs_le.mp (r_axis (y := 0.0006) (by norm_num) (by norm_num))).1
  have hs : dz 0.0006 ≤ -0.78 := by
    rw [speed_eq (by norm_num)]
    exact (speed_near (by norm_num)).2
  have hr := (abs_le.mp ((vSpeed hσ (y := 0.0006) (by norm_num)).2 (by norm_num))).2
  have hu : -1.36e-7 ≤ vSlope σ 0.0006/dz 0.0006 := by
    rw [le_div_iff_of_neg (by linarith : dz 0.0006 < 0)]
    linarith
  have he : 2*threshold/π ≤ 2/π-2.5e-7 := by
    rw [le_sub_comm,← sub_div,le_div_iff₀ pi_pos]
    unfold threshold
    linarith [pi_lt_d6]
  unfold coeff axisR
  linarith only [he,hh,hu,pi_lt_d6]

theorem coeff_stop {σ : ℝ} (hσ : 0 < σ) : |coeff σ 2| ≤ 5e-6 := by
  have hh := (coeff_change hσ (y := 2) (by norm_num)).1
  rwa [axisR_two,sub_zero] at hh

theorem coeff_hit {σ x : ℝ} (hσ : 0 < σ) (hx : x ≤ threshold)
    (hl : coeff σ 2 ≤ 2*x/π) : ∃ y ∈ depths, coeff σ y = 2*x/π := by
  apply intermediate_value_Icc' (by norm_num : (0.0006:ℝ) ≤ 2)
    ((coeff_cont hσ).mono (Icc_subset_Icc (by norm_num) le_rfl))
  exact ⟨hl,le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by norm_num)) pi_pos.le) (coeff_start hσ)⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.coeff_hit
#print axioms Quantitative.Saddle.coeff_stop

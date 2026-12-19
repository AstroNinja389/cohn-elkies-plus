import StrongSmallModes

noncomputable section
open Real Set Filter Topology MeasureTheory Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem origin_energy (σ : ℝ) : energy σ 0 2 = 0 := by
  have he : dual (axis 2) = 0 := by rw [dual_axis,sub_self]; simp [axis]
  have hw : dual (axis 2) ∈ strip := by rw [he]; norm_num [strip]
  have hh := (lower_eq hw).2
  rw [he,H_zero,Z_origin,Complex.ofReal_log (by positivity),sub_self] at hh
  simp [energy,action,hh,dual_split,quad,he]

theorem origin_wave {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd : 0 < d) :
    zeroMode (family (mainP Kernel.U σ)) d = (∫ s, wave d (portion σ 0 2) s).re := by
  have he := radial_eq (Kernel.background.potential hσ) hd 0
    (by norm_num : (-2:ℝ) ∈ Icc (-2:ℝ) 0)
  rw [show shape d 0 = 0 by simp [shape]] at he
  have hf : phase (mainP Kernel.U σ) 0 (-2) = portion σ 0 2 := by
    funext s
    simp [phase,portion,action,line,mainDual]
  rw [← hf,← he]
  simp [zeroMode,radial,radialIntegrand]

theorem origin_local {σ : ℝ} (hσ : 0 < σ) (hb : |vSlope σ 2| ≤ 1.6e-7) :
    ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode (family (mainP Kernel.U σ)) d) 0.15 0.1 33 := by
  have hc : |(0:ℝ)| ≤ 5e-6 := by norm_num
  have hv : |slopeA σ 0 2| ≤ 1.6e-7 := by
    rwa [slopeA,action_slope hσ,zero_mul,sub_zero]
  obtain ⟨y,hy,hs⟩ := saddle_exists hσ hc hv
  have ha := support hσ hc hy level_two
  rw [hs,origin_energy] at ha
  have hn : energy σ 0 y ≤ 0 := by linarith only [ha,sq_nonneg (2-y)]
  have hl := support hσ hc level_two hy
  rw [origin_energy] at hl
  filter_upwards [shift_comparison,eventually_gt_atTop 0] with d hh hd
  refine ⟨shifted σ 0 y,energy σ 0 y,y-2,slopeA σ 0 2,shift_shape hσ hc hy hs,hv,?_,?_⟩
  · linarith only [hl]
  rw [origin_wave hσ hd]
  refine (hh σ 0 y hσ hc hy hs hv).trans (add_le_add le_rfl (exp_le_exp.mpr ?_))
  rw [mul_comm (-1e-12:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hn]) (by positivity)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.origin_energy
#print axioms Quantitative.Saddle.origin_wave
#print axioms Quantitative.Saddle.origin_local

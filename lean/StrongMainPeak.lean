import StrongMainStation
import StrongDualDrop

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

theorem rate_station {σ y : ℝ} (hσ : 0 < σ) (hy : y ∈ depths) (s : ℝ) :
    rate σ (coeff σ y) y s-rate σ (coeff σ y) y 0 ≤ -γ*s^2 := by
  obtain ⟨hl,hh⟩ := coeff_change hσ (depth_mem hy)
  have he : 0 ≤ min (s^2) 1 := le_min (sq_nonneg _) zero_le_one
  rcases le_total y 1 with h | h
  · linarith only [he,rate_short hσ hy h (abs_le.mp (hh h)).2 s]
  linarith only [he,rate_deep hσ hy h (abs_le.mp hl).2 s]

theorem rate_bottom {σ c : ℝ} (hσ : 0 < σ) (hc : c ≤ 5e-6) (s : ℝ) :
    rate σ c 2 s-rate σ c 2 0 ≤ -γ*s^2-0.003*min (s^2) 1 := by
  have hx : (2:ℝ) ∈ Icc 0 2 := by norm_num
  have hh := rate_bound (σ := σ) hx (show c-axisR 2 ≤ 5e-6 by rwa [axisR_two,sub_zero])
    (by norm_num) s
  rcases le_total |s| 1 with h | h
  · rw [min_eq_left (by simpa using pow_le_pow_left₀ (abs_nonneg s) h 2 : s^2 ≤ 1)] at hh ⊢
    linarith only [hh,(abs_le.mp (dual_change hx h)).2,
      (abs_le.mp (scaled_change hσ hx s)).2,sq_nonneg s]
  rw [min_eq_right (by nlinarith [sq_abs s] : 1 ≤ s^2)] at hh ⊢
  linarith only [hh,(dual_outer (y := 2) (by norm_num [depths]) s).1,
    (abs_le.mp (scaled_small hσ hx s)).2]

theorem main_peaks {σ : ℝ} (hσ : 0 < σ) :
    ∃ p : Bounds, ∀ y ∈ depths, Peak p
      (horizontal (fullH+mainDual σ) (coeff σ y) y) (rate σ (coeff σ y) y 0) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (coeff_cont hσ)
  obtain ⟨p,hp⟩ := (verticalH.add (main_vertical hσ)).peaks γ_pos
    (M := max M 0) (le_max_right _ _)
  refine ⟨p,fun y hy => hp _ (depth_mem hy) _ ?_ (main_station hσ (depth_mem hy))
    (rate_station hσ hy)⟩
  rw [← Real.norm_eq_abs]
  exact (hM y (depth_mem hy)).trans (le_max_left _ _)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.main_peaks
#print axioms Quantitative.Saddle.rate_bottom

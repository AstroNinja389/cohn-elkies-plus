import StrongSmallShift
import StrongLocalTail

noncomputable section
open Real Set Filter MeasureTheory Quantitative.Central Quantitative.FourPoint
namespace Quantitative.Saddle

theorem core_shifted (d : ℕ) (σ c y : ℝ) :
    core d (shifted σ c y) = core d (portion σ c y) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num [width] : -width ≤ width)] at hs
  rw [wave,wave,shifted,extend_eq (abs_le.mpr hs)]

theorem shift_comparison :
    ∀ᶠ d : ℕ in atTop, ∀ σ c y : ℝ, 0 < σ → |c| ≤ 5e-6 → y ∈ levels →
      slopeA σ c y = 0 → |slopeA σ c 2| ≤ 1.6e-7 →
      (∫ s, wave d (shifted σ c y) s).re ≤
        (∫ s, wave d (portion σ c 2) s).re+exp ((d/2:ℝ)*(energy σ c y-1e-12)) := by
  filter_upwards [core_error,eventually_gt_atTop 0,
    const_absorb 4 (show (0:ℝ) < 4.5e-12 by norm_num)] with d he hd hk
  intro σ c y hσ hc hy hs hb
  have hh := shift_shape hσ hc hy hs
  have hl := he _ _ (wave_integrable hd (by norm_num) hh.cont hh.hi)
    (fun _ hr => shift_tail hσ hc hy hs hr)
  have hr := he _ _ (original_integrable hσ hc hd) (fun _ ht => original_tail hσ hc hy hb ht)
  have hu := shift_core hσ hc hy hs hb d
  rw [core_shifted] at hl
  have h₁ := (Complex.re_le_norm _).trans hl
  have h₂ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hr)).1
  rw [Complex.sub_re] at h₁ h₂
  have ht := mul_le_mul_of_nonneg_right hk
    (exp_pos ((d/2:ℝ)*(energy σ c y-1e-11))).le
  rw [← exp_add,show (d:ℝ)*4.5e-12+d/2*(energy σ c y-1e-11) =
    d/2*(energy σ c y-1e-12) by ring] at ht
  linarith only [h₁,h₂,hu,ht]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.shift_comparison

import StrongLocalShape
import StrongVerticalLoss
import StrongCutIntegral

noncomputable section
open Real Set Filter MeasureTheory Quantitative.Central
namespace Quantitative.Saddle

def shifted (σ c y : ℝ) := extend (portion σ c y) 0.1 width

variable {σ c y : ℝ} (hσ : 0 < σ) (hc : |c| ≤ 5e-6) (hy : y ∈ levels)
    (hs : slopeA σ c y = 0)
include hσ hc hy hs

theorem shift_shape : Shape (shifted σ c y) (energy σ c y) 0.15 0.1 33 := by
  have hh := (local_shape hσ hc hy hs).shape (by norm_num) (by norm_num)
  rw [max_eq_left (by norm_num : (0.1:ℝ) ≤ 0.15)] at hh
  exact hh

theorem shift_tail {s : ℝ} (hr : width ≤ |s|) :
    (shifted σ c y s).re ≤ energy σ c y-2e-11-γ*s^2 := by
  have he := (shift_shape hσ hc hy hs).hi s
  have hl := pow_le_pow_left₀ (show 0 ≤ width by norm_num [width]) hr 2
  rw [sq_abs] at hl
  unfold width at hl
  unfold γ
  linarith only [he,hl]

omit hs in
theorem original_tail (hb : |slopeA σ c 2| ≤ 1.6e-7) {s : ℝ} (hr : width ≤ |s|) :
    (portion σ c 2 s).re ≤ energy σ c y-2e-11-γ*s^2 := by
  have he := rate_bottom hσ (abs_le.mp hc).2 s
  change (portion σ c 2 s).re - (portion σ c 2 0).re ≤ _ at he
  have h₀ : portion σ c 2 0 = action σ c (axis 2) := by rw [portion,line_zero]
  rw [h₀] at he
  have hl : width^2 ≤ min (s^2) 1 :=
    le_min (by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num [width]) hr 2)
      (by norm_num [width])
  unfold width at hl
  have hh := loss hσ hc hy hb
  unfold energy at *
  linarith only [he,hl,hh]

omit hy hs in
theorem original_integrable {d : ℕ} (hd : 0 < d) :
    Integrable (wave d (portion σ c 2)) := by
  have hh : Continuous (portion σ c 2) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact ((action_vertical hσ c).analytic _ (line_wall (by norm_num : (2:ℝ) ∈ Icc 0 2) s)
      ).continuousAt.comp (line_cont 2).continuousAt
  refine wave_integrable hd γ_pos hh (A := rate σ c 2 0) ?_
  intro s
  have he := rate_bottom hσ (abs_le.mp hc).2 s
  exact he.trans (sub_le_self _ (mul_nonneg (by norm_num) (le_min (sq_nonneg _) zero_le_one)))

end Quantitative.Saddle
#print axioms Quantitative.Saddle.original_integrable
#print axioms Quantitative.Saddle.shift_shape
#print axioms Quantitative.Saddle.original_tail

import StrongMainPositive
import StrongShiftComparison
import StrongOriginSpeed

noncomputable section
open Real Set Filter Topology MeasureTheory Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem small_positive :
    ∀ᶠ d : ℕ in atTop, ∀ σ c : ℝ, 0 < σ → |c| ≤ 5e-6 → |slopeA σ c 2| ≤ 1.6e-7 →
      0 < (∫ s, wave d (portion σ c 2) s).re := by
  filter_upwards [shift_comparison,uniform_error (by norm_num : (0:ℝ) < 0.15)
    (by norm_num : (0:ℝ) < 0.1) (by norm_num : (0:ℝ) ≤ 33)
    (by norm_num : (0:ℝ) < 1e-12) (by norm_num : (0:ℝ) < 1e-12)] with d hh he
  intro σ c hσ hc hb
  obtain ⟨y,hy,hs⟩ := saddle_exists hσ hc hb
  exact (exp_pos _).trans_le (he _ _ _ (shift_shape hσ hc hy hs) (hh σ c y hσ hc hy hs hb))

theorem small_radial {σ : ℝ} (hσ : 0 < σ) (hb : |vSlope σ 2| ≤ 1.6e-7) :
    ∀ᶠ d : ℕ in atTop, ∀ r : ℝ, 0 < r → 2*shape d r/π < coeff σ 2 →
      0 ≤ radial (family (mainP Kernel.U σ)) d 1 (r^2) := by
  filter_upwards [small_positive,eventually_gt_atTop 0] with d hh hd
  intro r _ hl
  let c := 2*shape d r/π
  have hp : 0 ≤ c := by unfold c shape; positivity
  have hc : |c| ≤ 5e-6 := by
    rw [abs_of_nonneg hp]
    exact hl.le.trans ((le_abs_self _).trans (coeff_stop hσ))
  have hs : |slopeA σ c 2| ≤ 1.6e-7 := by
    have hz : dz 2 < 0 := (dz_bound (by norm_num)).trans_lt (by norm_num)
    rw [coeff,axisR_two,zero_add,lt_div_iff_of_neg hz] at hl
    change vSlope σ 2 < c * dz 2 at hl
    rw [slopeA,action_slope hσ]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hb).1,mul_nonpos_of_nonneg_of_nonpos hp hz.le],
      by linarith only [hl]⟩
  rw [radial_eq (Kernel.background.potential hσ) hd r (by norm_num : (-2:ℝ) ∈ Icc (-2:ℝ) 0)]
  exact (hh σ c hσ hc hs).le

end Quantitative.Saddle
#print axioms Quantitative.Saddle.small_positive
#print axioms Quantitative.Saddle.small_radial

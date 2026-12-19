import StrongZeroSaddle

/-! The two Fourier estimates for the quantitative exponent. -/
noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem main_estimates : MainEstimates := by
  apply main_of_small
  filter_upwards [self_mem_nhdsWithin,origin_speed] with σ hσ hh
  exact ⟨small_radial hσ hh,0.15,0.1,33,by norm_num,by norm_num,by norm_num,origin_local hσ hh⟩

open Quantitative.Angle in
theorem curve_windows {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (hc : Rectangle.Curve H Z) : WindowEstimates :=
  main_windows hk hg hs hc main_estimates

open Quantitative.Angle in
theorem curve_bound {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (hc : Rectangle.Curve H Z) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d :=
  main_bound hk hg hs hc main_estimates

end Quantitative.Saddle
#print axioms Quantitative.Saddle.main_estimates
#print axioms Quantitative.Saddle.curve_windows
#print axioms Quantitative.Saddle.curve_bound

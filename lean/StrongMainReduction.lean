import StrongTestWindows
import StrongTestDecay

/-! No assumption on the auxiliary transform remains. -/
noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

def MainEstimates : Prop :=
  ∀ᶠ σ : ℝ in 𝓝[>] 0,
    (∀ᶠ d : ℕ in atTop, MainSign (mainP Kernel.U σ) threshold d) ∧
    ∃ u v E : ℝ, 0 < u ∧ 0 < v ∧ 0 ≤ E ∧
      ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode (family (mainP Kernel.U σ)) d) u v E

open Quantitative.Angle in
theorem main_windows {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (hc : Rectangle.Curve H Z) (hm : MainEstimates) :
    WindowEstimates := by
  obtain ⟨p,hp⟩ := test_complete (by norm_num : (0:ℝ) < 1e-10) le_rfl
  exact explicit_windows hk hg hs hc hp hm

open Quantitative.Angle in
theorem main_bound {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (hc : Rectangle.Curve H Z) (hm : MainEstimates) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d :=
  (window_certificate (main_windows hk hg hs hc hm)).1

end Quantitative.Saddle
#print axioms Quantitative.Saddle.main_windows
#print axioms Quantitative.Saddle.main_bound

import StrongJetChecks
import StrongJetCover
import StrongMainComplete

/-! No assumptions on the contour or the Fourier transforms remain. -/
noncomputable section
open Real Set Filter Quantitative.Central Quantitative.Angle
namespace Quantitative

theorem rectangle_curve : Rectangle.Curve H Z := by
  apply Rectangle.curve_of_checks
  intro w hw
  have hs : w.re ∈ Rectangle.span := hw.1.1
  obtain ⟨p,z,hz,hp,h⟩ := Model.cover w.re
    (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])
  have ht := Model.verify_ok hs hz hp h
  have he : Rectangle.point w.re (1/2) = w := by
    apply Complex.ext <;> norm_num [Rectangle.point,hw.2]
  rwa [he] at ht

theorem sphere_windows {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) : WindowEstimates :=
  Saddle.curve_windows hk hg hs rectangle_curve

theorem sphere_bound {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d :=
  Saddle.curve_bound hk hg hs rectangle_curve

end Quantitative
#print axioms Quantitative.rectangle_curve
#print axioms Quantitative.sphere_windows
#print axioms Quantitative.sphere_bound

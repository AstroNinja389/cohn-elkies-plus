import StrongZonalKL
import StrongCurveComplete

/-! The density bound with just the spherical kernel hypothesis and
its scalar remainder. -/
noncomputable section
open Real Filter Topology Quantitative.Angle
namespace Quantitative

theorem kernel_windows {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g) :
    WindowEstimates := sphere_windows Code.kl_rate hg hs

theorem kernel_certificate {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g) :
    (∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d => LP d ^ (1 / (d : ℝ))) atTop (𝓝 base) →
      limsup (fun d => (optimum d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) :=
  window_certificate (kernel_windows hg hs)

end Quantitative
#print axioms Quantitative.kernel_windows
#print axioms Quantitative.kernel_certificate

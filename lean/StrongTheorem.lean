import StrongAbsoluteTheorem
import StrongOrbitComparison
import OpenCE09

/-! The quantitative theorem for all sphere packings and the unrestricted
Cohn–Elkies program. The proof uses the sharp linear programming root
limit in addition to the absolute density bound. -/
noncomputable section
open Real Filter Topology PackingBounds
namespace Quantitative

theorem lp_nonnegative (d : ℕ) : 0 ≤ fullLinearProgram d := by
  rw [fullLinearProgram_eq_radial]
  exact CohnElkies.linearProgram_nonneg d

theorem lp_limit :
    Tendsto (fun d => fullLinearProgram d ^ (1 / (d : ℝ))) atTop (𝓝 base) := by
  simp only [one_div,fullLinearProgram_eq_radial]
  exact CohnElkies.sharpPackingRootAsymptotic

/-- Both inequalities in (1), with the numerical saving written out. -/
theorem four_point_bound :
    limsup (fun d => (optimum d / fullLinearProgram d) ^ (1 / (d : ℝ))) atTop ≤
        exp (-(2.15e-11 : ℝ)) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤
        √(exp 1 / (2 * π)) * exp (-(2.15e-11 : ℝ)) :=
  ⟨(window_certificate quantitative_windows).2.2 _ lp_nonnegative lp_limit,
    quantitative_root⟩

theorem exponential_improvement {c : ℝ} (hc : c < 2.15e-11) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ exp (-c * d) * fullLinearProgram d :=
  eventual_comparison quantitative_density lp_nonnegative lp_limit hc

end Quantitative
#print axioms Quantitative.lp_limit
#print axioms Quantitative.four_point_bound
#print axioms Quantitative.exponential_improvement

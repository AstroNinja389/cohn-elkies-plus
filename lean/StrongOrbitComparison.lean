import StrongOrbitCertificate
import OpenCEFull

noncomputable section
open Real Filter Topology PackingBounds
namespace Quantitative

/-- Conversion from the absolute rate to a strict exponential saving
against the unrestricted Cohn–Elkies program. -/
theorem eventual_comparison
    (upper : ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d)
    (hn : ∀ d, 0 ≤ fullLinearProgram d)
    (ht : Tendsto (fun d => fullLinearProgram d ^ (1 / (d:ℝ))) atTop (𝓝 base))
    {c : ℝ} (hc : c < D) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ exp (-c * d) * fullLinearProgram d := by
  have hh : base * exp (-D) < exp (-c) * base := by
    rw [mul_comm base]
    exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (neg_lt_neg hc)) base_pos
  filter_upwards [upper,eventually_gt_atTop 0,
    (ht.const_mul (exp (-c))).eventually (lt_mem_nhds hh)] with d h h₀ hu
  have h₁ := pow_le_pow_left₀ (mul_nonneg base_pos.le (exp_pos _).le) hu.le d
  change _ ≤ (exp (-c) * fullLinearProgram d ^ (1 / (d:ℝ))) ^ d at h₁
  rw [mul_pow (exp (-c)),← Real.exp_natCast_mul,mul_comm (d:ℝ),one_div,
    Real.rpow_inv_natCast_pow (hn d) h₀.ne'] at h₁
  exact h.trans h₁

end Quantitative
#print axioms Quantitative.eventual_comparison

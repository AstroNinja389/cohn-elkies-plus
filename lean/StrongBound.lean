import StrongDensity
import Quantitative

/-! Reduction to the two analytic rates on cubic cells, for the actual
supremum of upper packing densities in normalized Euclidean space. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Quantitative

def DenseRates (X Y : Cell → ℝ) : Prop :=
  ∀ p : ℕ → Cell, Tendsto (Cell.dim ∘ p) atTop atTop →
    (∀ i, exp (-D * (p i).dim) ≤ (p i).intensity) →
    Rates (Cell.dim ∘ p) (X ∘ p) (Y ∘ p) (0.434 * Hstar) 6.5e-14

private theorem base_eq : √(2 * exp 1 / π) / 2 = base := by
  unfold base
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √(2 * exp 1 / π) / 2), div_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

private theorem majorant_roots :
    Tendsto (fun d : ℕ => (base ^ d) ^ (1 / (d : ℝ))) atTop (𝓝 (√(2 * exp 1 / π) / 2)) := by
  rw [base_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast_mul base_pos.le, mul_one_div_cancel hd', Real.rpow_one]

theorem density_conclusions
    (h : ∀ᶠ d : ℕ in atTop, optimum d ≤ ballVolume d * exp (-D * d)) :
    (∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d => LP d ^ (1 / (d : ℝ))) atTop (𝓝 base) →
      limsup (fun d => (optimum d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) := by
  have hw (d : ℕ) : 0 ≤ base ^ d := pow_nonneg base_pos.le d
  have b : ∀ᶠ d : ℕ in atTop, optimum d ≤ base ^ d * exp (-D * d) := by
    filter_upwards [h] with d hd
    exact hd.trans (mul_le_mul_of_nonneg_right (ballVolume_le d) (exp_pos _).le)
  refine ⟨?_, ?_, fun _ => relative_bound optimum_nonneg hw majorant_roots b⟩
  · filter_upwards [b] with d hd
    rwa [mul_pow, ← Real.exp_natCast_mul, mul_comm (d : ℝ)]
  · have hb := absolute_bound optimum_nonneg hw majorant_roots b
    rwa [base_eq] at hb

theorem packing_bound {X Y : Cell → ℝ} (poisson : ∀ p, X p = p.intensity * Y p)
    (rates : DenseRates X Y) :
    (∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d => LP d ^ (1 / (d : ℝ))) atTop (𝓝 base) →
      limsup (fun d => (optimum d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) := by
  exact density_conclusions (eventual_density ballVolume_nonneg periodize poisson rates)

#print axioms packing_bound
end Quantitative

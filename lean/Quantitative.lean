import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Scalar conclusion of the four-point paper. The packing model, periodic
approximation, Poisson identity, contour estimates and volume asymptotics
are inputs. No construction of a test function or a packing is assumed
by the numerical lemmas.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace Quantitative

def D : ℝ := 2.15e-11
def J : ℝ := 1.006e-7
def ell : ℝ := √(J / (π ^ 2 / 96))
def Hstar : ℝ := J * ell

/-- The scale of the central contour, from bounds for π. -/
lemma scale_bounds : 0.0009892 < ell ∧ ell < 0.00098925 := by
  unfold ell J
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2]
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2]

lemma gain_bounds : 9.951e-11 < Hstar ∧ Hstar < 9.952e-11 := by
  unfold Hstar J
  constructor <;> linarith [scale_bounds.1, scale_bounds.2]

/-- The strict numerical separation at the end of §9. -/
theorem final_comparison :
    2 * D + 6.5e-14 = 4.3065e-11 ∧ 4.318e-11 < 0.434 * Hstar := by
  constructor
  · unfold D
    norm_num
  · linarith [gain_bounds.1]

/-- The two bounds (31) in eventual exponential form, with λ = d/2.
The upper bound permits zeros. The lower bound implies eventual positivity. -/
def Rates (d : ℕ → ℕ) (X Y : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    |X i| ≤ exp ((-a + ε) * (d i / 2 : ℝ)) ∧
    exp ((-b - ε) * (d i / 2 : ℝ)) ≤ Y i

/-- Poisson summation (2), used only as a scalar equality, forces this
inequality between the two rates and the intensity exponent E. -/
theorem poisson_exponent {d : ℕ → ℕ} {ρ X Y : ℕ → ℝ} {E a b : ℝ}
    (hd : Tendsto d atTop atTop)
    (dense : ∀ᶠ i in atTop, exp (-E * d i) ≤ ρ i)
    (poisson : ∀ᶠ i in atTop, X i = ρ i * Y i)
    (rates : Rates d X Y a b) : a ≤ 2 * E + b := by
  by_contra! h
  have hε : 0 < (a - (2 * E + b)) / 4 := by linarith
  obtain ⟨i, hi, hρ, hp, hx, hy⟩ :=
    ((hd.eventually (eventually_gt_atTop 0)).and
      (dense.and (poisson.and (rates _ hε)))).exists
  have hdim : 0 < (d i : ℝ) := by exact_mod_cast hi
  have hl := mul_le_mul hρ hy (exp_pos _).le ((exp_pos _).le.trans hρ)
  rw [← exp_add, ← hp] at hl
  have hu := exp_le_exp.mp (hl.trans ((le_abs_self _).trans hx))
  linarith [mul_pos hε hdim]

/-- W d is the volume of one ball of radius √d/(2π), so its product
with the intensity gives the periodic packing density. Packings are
abstract indices p. The two sums X and Y in (2) are supplied as data. -/
theorem eventual_density {P : Type*} {dim : P → ℕ} {ρ X Y : P → ℝ} {Δ W : ℕ → ℝ}
    (hW : ∀ d, 0 ≤ W d)
    (periodize : ∀ d : ℕ, 0 < d → ∀ c : ℝ, c < Δ d →
      ∃ p, dim p = d ∧ c < W d * ρ p)
    (poisson : ∀ p, X p = ρ p * Y p)
    (contours : ∀ p : ℕ → P, Tendsto (dim ∘ p) atTop atTop →
      (∀ i, exp (-D * dim (p i)) ≤ ρ (p i)) →
      Rates (dim ∘ p) (X ∘ p) (Y ∘ p) (0.434 * Hstar) 6.5e-14) :
    ∀ᶠ d : ℕ in atTop, Δ d ≤ W d * exp (-D * d) := by
  by_contra h
  obtain ⟨d, hd, bad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp h).and_eventually (eventually_gt_atTop 0))
  choose p hdim hlarge using
    fun i ↦ periodize (d i) (bad i).2 _ (lt_of_not_ge (bad i).1)
  have hd' : Tendsto (dim ∘ p) atTop atTop := by
    rw [show dim ∘ p = d from funext hdim]
    exact hd
  have dense (i : ℕ) : exp (-D * dim (p i)) ≤ ρ (p i) := by
    rw [hdim i]
    exact (lt_of_mul_lt_mul_left (hlarge i) (hW _)).le
  have hrate := poisson_exponent (ρ := ρ ∘ p) (E := D) hd'
    (Eventually.of_forall dense) (Eventually.of_forall fun i ↦ poisson (p i))
    (contours p hd' dense)
  linarith [final_comparison.1, final_comparison.2]

/-- Taking d-th roots in the eventual density bound. -/
lemma eventual_root_bound {Δ W : ℕ → ℝ} (hΔ : ∀ d, 0 ≤ Δ d) (hW : ∀ d, 0 ≤ W d)
    (bound : ∀ᶠ d : ℕ in atTop, Δ d ≤ W d * exp (-D * d)) :
    ∀ᶠ d : ℕ in atTop, Δ d ^ (1 / (d : ℝ)) ≤ W d ^ (1 / (d : ℝ)) * exp (-D) := by
  filter_upwards [bound, eventually_gt_atTop 0] with d h hd
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine (rpow_le_rpow (hΔ d) h (by positivity : 0 ≤ 1 / (d : ℝ))).trans_eq ?_
  rw [Real.mul_rpow (hW d) (exp_pos _).le, ← Real.exp_mul]
  field_simp

/-- The absolute conclusion (1), conditional on volume asymptotics
and the preceding eventual density bound. -/
theorem absolute_bound {Δ W : ℕ → ℝ} (hΔ : ∀ d, 0 ≤ Δ d) (hW : ∀ d, 0 ≤ W d)
    (volume : Tendsto (fun d ↦ W d ^ (1 / (d : ℝ))) atTop (𝓝 (√(2 * exp 1 / π) / 2)))
    (bound : ∀ᶠ d : ℕ in atTop, Δ d ≤ W d * exp (-D * d)) :
    limsup (fun d ↦ Δ d ^ (1 / (d : ℝ))) atTop ≤ (√(2 * exp 1 / π) / 2) * exp (-D) := by
  have hu := volume.mul_const (exp (-D))
  have hΔroot (d : ℕ) : 0 ≤ Δ d ^ (1 / (d : ℝ)) := Real.rpow_nonneg (hΔ d) _
  exact (limsup_le_limsup (eventual_root_bound hΔ hW bound)
    (isCoboundedUnder_le_of_le atTop hΔroot) hu.isBoundedUnder_le).trans_eq hu.limsup_eq

/-- The relative conclusion uses the external LP root asymptotic.
Here LP and Δ are real sequences, with no formal identification
of LP with a linear program. -/
theorem relative_bound {Δ W LP : ℕ → ℝ} (hΔ : ∀ d, 0 ≤ Δ d) (hW : ∀ d, 0 ≤ W d)
    (volume : Tendsto (fun d ↦ W d ^ (1 / (d : ℝ))) atTop (𝓝 (√(2 * exp 1 / π) / 2)))
    (bound : ∀ᶠ d : ℕ in atTop, Δ d ≤ W d * exp (-D * d))
    (hLP : ∀ d, 0 ≤ LP d)
    (lp : Tendsto (fun d ↦ LP d ^ (1 / (d : ℝ))) atTop (𝓝 (√(exp 1 / (2 * π))))) :
    limsup (fun d ↦ (Δ d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D) := by
  have hbase : √(2 * exp 1 / π) / 2 = √(exp 1 / (2 * π)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √(2 * exp 1 / π) / 2), div_pow,
      Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
  rw [hbase] at volume
  have hn : √(exp 1 / (2 * π)) ≠ 0 := by positivity
  have hu := (volume.mul_const (exp (-D))).div lp hn
  rw [mul_div_cancel_left₀ _ hn] at hu
  have hnonneg (d : ℕ) : 0 ≤ (Δ d / LP d) ^ (1 / (d : ℝ)) :=
    rpow_nonneg (div_nonneg (hΔ d) (hLP d)) _
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop hnonneg)
    hu.isBoundedUnder_le).trans_eq hu.limsup_eq
  filter_upwards [eventual_root_bound hΔ hW bound] with d hd
  rw [Real.div_rpow (hΔ d) (hLP d)]
  exact div_le_div_of_nonneg_right hd (rpow_nonneg (hLP d) _)

/-- Both conclusions from the specified geometric and analytic inputs.
Only the second conclusion needs the LP hypotheses. -/
theorem conditional_bounds {P : Type*} {dim : P → ℕ} {ρ X Y : P → ℝ} {Δ W : ℕ → ℝ}
    (hΔ : ∀ d, 0 ≤ Δ d) (hW : ∀ d, 0 ≤ W d)
    (periodize : ∀ d : ℕ, 0 < d → ∀ c : ℝ, c < Δ d →
      ∃ p, dim p = d ∧ c < W d * ρ p)
    (poisson : ∀ p, X p = ρ p * Y p)
    (contours : ∀ p : ℕ → P, Tendsto (dim ∘ p) atTop atTop →
      (∀ i, exp (-D * dim (p i)) ≤ ρ (p i)) →
      Rates (dim ∘ p) (X ∘ p) (Y ∘ p) (0.434 * Hstar) 6.5e-14)
    (volume : Tendsto (fun d ↦ W d ^ (1 / (d : ℝ))) atTop (𝓝 (√(2 * exp 1 / π) / 2))) :
    limsup (fun d ↦ Δ d ^ (1 / (d : ℝ))) atTop ≤ (√(2 * exp 1 / π) / 2) * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d ↦ LP d ^ (1 / (d : ℝ))) atTop (𝓝 (√(exp 1 / (2 * π)))) →
      limsup (fun d ↦ (Δ d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) := by
  have h := eventual_density hW periodize poisson contours
  exact ⟨absolute_bound hΔ hW volume h, fun _ ↦ relative_bound hΔ hW volume h⟩

#print axioms scale_bounds
#print axioms gain_bounds
#print axioms final_comparison
#print axioms poisson_exponent
#print axioms eventual_density
#print axioms eventual_root_bound
#print axioms absolute_bound
#print axioms relative_bound
#print axioms conditional_bounds
end Quantitative

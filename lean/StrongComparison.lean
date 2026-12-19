import StrongTransfer
import StrongOrigin

/-! A finite obstruction to a dense cell. This uses pointwise comparisons
of Fourier coefficients instead of a lower bound for their sum. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Quantitative

/-- The factor 2 in the last error comes from summing all comparison rows.
The cutoff only absorbs this constant. It is not a threshold for the
asymptotic analytic estimates. -/
theorem finite_gap {d : ℕ} (hd : 10 ^ 15 ≤ d) :
    exp (-4.31e-11 * (d / 2 : ℝ)) +
        exp (-2e-10 * (d / 2 : ℝ)) * (2 * exp (1e-11 * (d / 2 : ℝ))) <
      exp (-D * d) * exp (-7e-14 * (d / 2 : ℝ)) := by
  let x := -4.31e-11 * (d / 2 : ℝ)
  have h : (10 : ℝ) ^ 15 ≤ d := by exact_mod_cast hd
  have sm : exp (-2e-10 * (d / 2 : ℝ)) * exp (1e-11 * (d / 2 : ℝ)) ≤ exp x := by
    rw [← exp_add, exp_le_exp]
    unfold x
    linarith
  have big : 3 * exp x < exp (-D * d) * exp (-7e-14 * (d / 2 : ℝ)) := by
    have e : 3 < exp (3 : ℝ) := by linarith [Real.add_one_le_exp (3 : ℝ)]
    refine (mul_lt_mul_of_pos_right e (exp_pos x)).trans_le ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    unfold D x
    linarith
  change exp x + _ < _
  exact lt_of_le_of_lt (by linarith only [sm]) big

namespace Cell
variable (p : Cell)

/-- One comparison test per dilation. The intended A is the positive part
of the comparison mode restricted to a designated interval of radii.
The estimates on T and c allow all the intervals to interact. -/
structure Comparison (w v : Weight) where
  scale : ℕ → ℝ
  scale_pos : ∀ i, 0 < scale i
  main_abs : p.Absolute w 1
  test_abs : ∀ i, p.Absolute v (scale i)
  A : ℕ → p.Freq → ℝ
  positive : ∀ i k, 0 ≤ A i k
  sums : ∀ i, Summable (A i)
  bounded : BddAbove (Set.range fun i => ∑' k, A i k)
  T : ℕ → ℕ → ℝ
  Tpos : ∀ i j, 0 ≤ T i j
  Tsum : ∀ i, Summable (T i)
  small : ∀ i, ∑' j, T i j ≤ 1 / 2
  c : ℕ → ℝ
  cpos : ∀ i, 0 ≤ c i
  csum : Summable c
  cost : ∑' i, c i ≤ exp (-2e-10 * (p.dim / 2 : ℝ))
  test : ∀ i k, A i k ≤ p.coefficient v (scale i) k + ∑' j, T i j * A j k
  loss : ∀ k, k ≠ 0 → -p.coefficient w 1 k ≤ ∑' i, c i * A i k
  upper : ∀ i, p.scaledPhysical v (scale i) ≤ exp (1e-11 * (p.dim / 2 : ℝ))
  main : physical w p ≤ exp (-4.31e-11 * (p.dim / 2 : ℝ))

theorem exclude_dense {w v : Weight} (C : p.Comparison w v) (hd : 10 ^ 15 ≤ p.dim)
    (origin : exp (-7e-14 * (p.dim / 2 : ℝ)) ≤ zeroMode w p.dim) :
    p.intensity < exp (-D * p.dim) := by
  by_contra! h
  have hp := (exp_pos _).trans_le h
  have hn : p.sites.Nonempty := by
    by_contra hempty
    rw [Cell.intensity, Finset.not_nonempty_iff_eq_empty.mp hempty] at hp
    simp at hp
  rw [← p.origin_eq hn] at origin
  let B := exp (1e-11 * (p.dim / 2 : ℝ))
  let δ := exp (-2e-10 * (p.dim / 2 : ℝ))
  let F : ℕ → p.Freq → ℝ := fun i => p.coefficient v (C.scale i)
  have sup (i : ℕ) : ∑' k, F i k ≤ B / p.intensity := by
    rw [le_div_iff₀ hp, mul_comm, show p.intensity * ∑' k, F i k =
      p.scaledPhysical v (C.scale i) from (p.scaled_poisson v _ (C.scale_pos i)
        (C.test_abs i)).symm]
    exact C.upper i
  have ss (i : ℕ) : Summable (F i) :=
    (p.coefficient_sum v _ (C.test_abs i)).summable
  have hs := p.spectral_series w C.main_abs
  have cmp := Transfer.compensate (0 : p.Freq) C.positive C.sums C.bounded
    C.Tpos C.Tsum C.small ss sup C.test C.cpos C.csum C.cost hs.summable C.loss
  rw [hs.tsum_eq, sub_le_iff_le_add] at cmp
  have result := mul_le_mul h (origin.trans cmp) (exp_pos _).le hp.le
  rw [mul_add, ← integral_poisson, show p.intensity * (δ * (2 * (B / p.intensity))) =
    δ * (2 * B) by field_simp] at result
  exact (finite_gap hd).not_ge (result.trans (add_le_add_left C.main _))

end Cell
/-- These comparisons are required on all cells, with no density
restriction. In particular the comparison step is nonvacuous even if
there are no dense sequences. -/
def Comparisons : Prop :=
  ∃ (w v : Weight) (a b C : ℝ), 0 < a ∧ 0 < b ∧ 0 ≤ C ∧
    ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode w d) a b C ∧
      ∀ p : Cell, p.dim = d → Nonempty (p.Comparison w v)

theorem comparison_certificate (est : Comparisons) :
    (∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d => LP d ^ (1 / (d : ℝ))) atTop (𝓝 base) →
      limsup (fun d => (optimum d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) := by
  obtain ⟨w, v, a, b, C, ha, hb, hC, h⟩ := est
  apply density_conclusions
  filter_upwards [h, origin_rate ha hb hC, eventually_ge_atTop (10 ^ 15),
    eventually_gt_atTop 0] with d hd hz hbig hpos
  by_contra! hbad
  obtain ⟨p, hdim, hi⟩ := periodize d hpos _ hbad
  obtain ⟨data⟩ := hd.2 p hdim
  have hp := p.exclude_dense data (hdim.symm ▸ hbig) (by rw [hdim]; exact hz _ hd.1)
  rw [hdim] at hp
  exact hp.not_ge (lt_of_mul_lt_mul_left hi (ballVolume_nonneg d)).le

/-- Only the eventual lower estimate on an LP comparison sequence
is needed for each fixed exponent strictly below D. -/
theorem eventual_improvement {LP : ℕ → ℝ}
    (upper : ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (base * exp (-ε)) ^ d ≤ LP d)
    {c : ℝ} (hc : c < D) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ exp (-c * d) * LP d := by
  filter_upwards [upper, lower (D - c) (by linarith)] with d h h'
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h' (exp_pos _).le))
  rw [mul_comm (-c), Real.exp_natCast_mul, ← mul_pow]
  congr 1
  rw [mul_left_comm, ← exp_add, show -c + -(D - c) = -D by ring]

#print axioms comparison_certificate
#print axioms eventual_improvement
#print axioms finite_gap
#print axioms Cell.exclude_dense
end Quantitative

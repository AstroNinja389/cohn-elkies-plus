import StrongCurve
import StrongComparison

/-! Separate comparisons on the real half-line from the estimates over
packing centers. All Fourier tests are independent of the packing. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Quantitative

structure RadialTests (w v : Weight) (d : ℕ) where
  scale : ℕ → ℝ
  large : ∀ i, 1 ≤ scale i
  main_gaussian : GaussianWeight w d
  test_gaussian : GaussianWeight v d
  A : ℕ → ℝ → ℝ
  K : ℝ
  hK : 0 ≤ K
  R : ℕ → ℝ
  hR : ∀ i, 1 ≤ R i
  positive : ∀ i x, 0 ≤ x → 0 ≤ A i x
  height : ∀ i x, 0 ≤ x → A i x ≤ K / R i ^ d
  support : ∀ i x, R i ^ 2 < x → A i x = 0
  T : ℕ → ℕ → ℝ
  Tpos : ∀ i j, 0 ≤ T i j
  Tsum : ∀ i, Summable (T i)
  small : ∀ i, ∑' j, T i j ≤ 1 / 2
  c : ℕ → ℝ
  cpos : ∀ i, 0 ≤ c i
  csum : Summable c
  cost : ∑' i, c i ≤ exp (-2e-10 * (d / 2 : ℝ))
  test : ∀ i x, 0 ≤ x → A i x ≤ radial v d (scale i) x + ∑' j, T i j * A j x
  loss : ∀ x, 0 < x → -radial w d 1 x ≤ ∑' i, c i * A i x

variable {w v : Weight}

def Cell.liftTests (p : Cell) (r : RadialTests w v p.dim)
    (upper : ∀ i, p.scaledPhysical v (r.scale i) ≤ exp (1e-11 * (p.dim / 2 : ℝ)))
    (main : physical w p ≤ exp (-4.31e-11 * (p.dim / 2 : ℝ))) :
    p.Comparison w v where
  scale := r.scale
  scale_pos := fun i => zero_lt_one.trans_le (r.large i)
  main_abs := p.absolute_of_regular (regular_of_moment
    (moment_of_gaussian r.main_gaussian p.positive) p.positive le_rfl)
  test_abs := fun i => p.absolute_of_regular (regular_of_moment
    (moment_of_gaussian r.test_gaussian p.positive) p.positive (r.large i))
  A := fun i k => p.mass k * r.A i (p.sqFreq k)
  positive := fun i k => mul_nonneg (p.mass_nonneg k) (r.positive i _ (p.sqFreq_nonneg k))
  sums := fun i => (p.row_bound (r.hR i) r.hK (r.positive i) (r.height i) (r.support i)).1
  bounded := by
    refine ⟨(2 * p.side + 3) ^ p.dim * r.K, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (p.row_bound (r.hR i) r.hK (r.positive i) (r.height i) (r.support i)).2
  T := r.T
  Tpos := r.Tpos
  Tsum := r.Tsum
  small := r.small
  c := r.c
  cpos := r.cpos
  csum := r.csum
  cost := r.cost
  test := by
    intro i k
    rw [p.coefficient_radial]
    have h := mul_le_mul_of_nonneg_left (r.test i _ (p.sqFreq_nonneg k)) (p.mass_nonneg k)
    rw [mul_add, ← tsum_mul_left] at h
    simpa only [mul_left_comm (p.mass k) (r.T i _)] using h
  loss := by
    intro k hk
    rw [p.coefficient_radial, ← mul_neg]
    have h := mul_le_mul_of_nonneg_left (r.loss _ (p.sqFreq_pos hk)) (p.mass_nonneg k)
    rw [← tsum_mul_left] at h
    simpa only [mul_left_comm (p.mass k) (r.c _)] using h
  upper := upper
  main := main

/-- Only the last two estimates are over cells. The first is for the main
weight, the second is for the comparison weight and all its dilations. -/
def TestEstimates : Prop :=
  ∃ (w v : Weight) (a b C : ℝ), 0 < a ∧ 0 < b ∧ 0 ≤ C ∧
    ∀ᶠ d : ℕ in atTop, LocalContour d (zeroMode w d) a b C ∧
      ∃ r : RadialTests w v d, ∀ p : Cell, p.dim = d →
        physical w p ≤ exp (-4.31e-11 * (d / 2 : ℝ)) ∧
        ∀ i, p.scaledPhysical v (r.scale i) ≤ exp (1e-11 * (d / 2 : ℝ))

theorem radial_certificate (est : TestEstimates) :
    (∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d) ∧
    limsup (fun d => optimum d ^ (1 / (d : ℝ))) atTop ≤ base * exp (-D) ∧
    (∀ LP : ℕ → ℝ, (∀ d, 0 ≤ LP d) →
      Tendsto (fun d => LP d ^ (1 / (d : ℝ))) atTop (𝓝 base) →
      limsup (fun d => (optimum d / LP d) ^ (1 / (d : ℝ))) atTop ≤ exp (-D)) := by
  apply comparison_certificate
  obtain ⟨w, v, a, b, C, ha, hb, hC, tests⟩ := est
  refine ⟨w, v, a, b, C, ha, hb, hC, ?_⟩
  filter_upwards [tests] with d hd
  refine ⟨hd.1, ?_⟩
  obtain ⟨r, hr⟩ := hd.2
  intro p hp
  subst d
  obtain ⟨main, upper⟩ := hr p rfl
  exact ⟨p.liftTests r upper main⟩

#print axioms Cell.liftTests
#print axioms radial_certificate
end Quantitative

import StrongGroups

/-! A finite theta bound from counts for individual radius classes and
real theta bounds. The cost of the subdivision is explicit. -/
noncomputable section
open Real MeasureTheory Finset
namespace Quantitative.FourPoint

variable {ι J V : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [DecidableEq J] in
theorem sum_envelope (F : J → J → ℂ) (y : J → ℝ) (R : ℝ)
    (h : ∀ i j, ‖F i j‖ ≤ R * ((y i + y j)/2)) :
    ‖∑ i, ∑ j, F i j‖ ≤ (R * Fintype.card J) * ∑ i, y i := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => h i j)).trans_eq ?_)
  simp only [← mul_sum, ← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

variable [FiniteDimensional ℝ V]

/-- A comparison Gaussian for each part of the partition. Only pairs
for which the first bound fails require a four-point estimate. -/
structure Subdivision (X : ι → V) (z : ℂ) (u t R : ℝ) (J : Type*) [Fintype J]
    [DecidableEq J] where
  label : V → ι → J
  p : J → ℝ
  pos : ∀ j, 0 < p j
  D : J → ℝ
  Dpos : ∀ j, 0 ≤ D j
  compare : ∀ s i, let j := label s i
    weight z.re (X i) s ≤ D j * (scale (Module.finrank ℝ V) (p j) * weight (p j) (X i) s)
  classes : ∀ s c e, D c * D e ≤ R ∨ ∃ B C : ℝ,
      Nonempty (GroupBound (fun i : block (label s) c => X i - s)
        (fun i => weight z.re (X i) s) u t B) ∧
      Nonempty (GroupBound (fun i : block (label s) e => X i - s)
        (fun i => weight z.re (X i) s) u t C) ∧
      (GaussianCS.width u t / t) ^ Module.finrank ℝ V *
        ((D c)^5 * B) * ((D e)^5 * C) ≤ R^8

variable {X : ι → V} {z : ℂ} {u t R : ℝ} (P : Subdivision X z u t R J)

omit [FiniteDimensional ℝ V] in
theorem Subdivision.mass_bound (s : V) (c : J) :
    mass (fun i : block (P.label s) c => weight z.re (X i) s) ≤
      P.D c * normalized X (P.p c) s := by
  have hp := P.pos c
  unfold mass normalized total
  rw [sum_coe_sort _ (fun i => weight z.re (X i) s), mul_sum, mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (subset_univ (block (P.label s) c)) ?_)
  · intro i hi
    have hh := P.compare s i
    simpa only [(mem_filter.mp hi).2] using hh
  · intro i _ _
    exact mul_nonneg (P.Dpos c) (mul_nonneg (by unfold scale; positivity) (exp_pos _).le)

theorem Subdivision.pointwise (hu : 0 < u) (ht : 0 < t) (hr : 0 ≤ R) (s : V) :
    ‖localized X z t s‖ ≤ (R * Fintype.card J) *
      ∑ c, envelope (normalized X (P.p c) s) := by
  rw [partition_sum X z t s (P.label s)]
  exact sum_envelope _ _ _ (fun c e => part_bound X z hu ht s _ _
    (normalized_nonneg X (P.pos c) s) (normalized_nonneg X (P.pos e) s)
    hr (P.mass_bound s c) (P.mass_bound s e) (P.classes s c e))

variable [MeasurableSpace V] [BorelSpace V]

theorem finite_estimate (hz : 0 < z.re) (hu : 0 < u) (ht : 0 < t) (hr : 0 ≤ R)
    {S : ℝ} (hN : (Fintype.card ι : ℝ) ≤ S)
    (hθ : ∀ c, (P.p c) ^ (Module.finrank ℝ V / 2 : ℝ) * (finiteTheta X (P.p c)).re ≤ S) :
    ‖factor (Module.finrank ℝ V) z‖ * ‖finiteTheta X (z - Complex.I*t)‖ ≤
      2 * R * (Fintype.card J : ℝ)^2 * S := by
  let F (c : J) (s : V) := envelope (normalized X (P.p c) s)
  have hm (c : J) := gaussian_moments X (P.pos c) hN (hθ c)
  have hi (c : J) : Integrable (F c) :=
    (hm c).integrable.add (hm c).square
  have he (c : J) : (∫ s, F c s) ≤ 2*S := by
    unfold F envelope
    rw [integral_add (hm c).integrable (hm c).square]
    linarith [(hm c).first, (hm c).second]
  have hg := (integrable_finsetSum univ (fun c _ => hi c)).const_mul
    (R * (Fintype.card J : ℝ))
  rw [← norm_mul, ← (localization X hz t).2]
  refine (norm_integral_le_of_norm_le hg
    (Filter.Eventually.of_forall (P.pointwise hu ht hr))).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun c _ => hi c)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun c _ => he c))
    (by positivity : 0 ≤ R * (Fintype.card J : ℝ))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  ring

#print axioms Subdivision.mass_bound
#print axioms Subdivision.pointwise
#print axioms finite_estimate
end Quantitative.FourPoint

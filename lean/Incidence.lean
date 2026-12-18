import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Finite part of the two-list incidence argument. A nonnegative Gram
kernel and the residual Gram kernel give a bound for each list. Integration
over rotations turns a lower bound per specified pair into a count. -/

open Finset MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

namespace PackingIncidence

variable {S E F ι κ : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem one_list (A : S → E) (B : S → F) (t : S → S → ℝ)
    {s γ D : ℝ} (hγ : 0 < γ)
    (hp : ∀ x y, 0 ≤ ⟪A x, A y⟫)
    (hr : ∀ x y, ⟪B x, B y⟫ = (t x y - s - γ) * ⟪A x, A y⟫)
    (hd : ∀ x, (t x x - s) * ⟪A x, A x⟫ ≤ D)
    (X : ι → S) (hx : ∀ i j, i ≠ j → t (X i) (X j) ≤ s) :
    ‖∑ i, A (X i)‖ ^ 2 ≤ Fintype.card ι * D / γ := by
  classical
  rw [le_div_iff₀ hγ]
  have he : ‖∑ i, A (X i)‖ ^ 2 * γ + ‖∑ i, B (X i)‖ ^ 2 =
      ∑ i, ∑ j, (t (X i) (X j) - s) * ⟪A (X i), A (X j)⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [sum_inner]
    simp only [inner_sum, hr, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have h1 (i : ι) :
      ∑ j, (t (X i) (X j) - s) * ⟪A (X i), A (X j)⟫ ≤ D := by
    calc
      _ ≤ ∑ j : ι, if i = j then D else 0 := by
        refine sum_le_sum fun j _ => ?_
        split
        · subst j
          exact hd _
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx i j ‹_›)) (hp _ _)
      _ = D := by simp
  have hs := sum_le_sum (s := univ) (fun i _ => h1 i)
  rw [sum_const, nsmul_eq_mul, card_univ] at hs
  linarith [sq_nonneg ‖∑ i, B (X i)‖]

/-- No hypothesis concerning distances between the two lists is needed.
The inputs are separation in each list, the two features, and the lower
bound on the expected kernel for the pairs being counted. -/
theorem two_lists {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : S → E) (B : S → F) (t : S → S → ℝ)
    {s γ D L : ℝ} (hγ : 0 < γ)
    (hp : ∀ x y, 0 ≤ ⟪A x, A y⟫)
    (hr : ∀ x y, ⟪B x, B y⟫ = (t x y - s - γ) * ⟪A x, A y⟫)
    (hd : ∀ x, (t x x - s) * ⟪A x, A x⟫ ≤ D)
    (X : ι → S) (Y : Ω → κ → S)
    (hx : ∀ i j, i ≠ j → t (X i) (X j) ≤ s)
    (hy : ∀ ω i j, i ≠ j → t (Y ω i) (Y ω j) ≤ s)
    (hInt : ∀ i j, Integrable (fun ω => ⟪A (X i), A (Y ω j)⟫) μ)
    (pairs : Finset (ι × κ))
    (hL : ∀ p ∈ pairs, L ≤ ∫ ω, ⟪A (X p.1), A (Y ω p.2)⟫ ∂μ) :
    pairs.card * L ≤
      Real.sqrt (Fintype.card ι * D / γ) * Real.sqrt (Fintype.card κ * D / γ) := by
  classical
  let f : ι × κ → Ω → ℝ := fun p ω => ⟪A (X p.1), A (Y ω p.2)⟫
  have hi (p : ι × κ) : Integrable (f p) μ := hInt _ _
  have ha : ‖∑ i, A (X i)‖ ≤ Real.sqrt (Fintype.card ι * D / γ) :=
    Real.le_sqrt_of_sq_le (one_list A B t hγ hp hr hd X hx)
  have hb (ω : Ω) : ‖∑ j, A (Y ω j)‖ ≤ Real.sqrt (Fintype.card κ * D / γ) :=
    Real.le_sqrt_of_sq_le (one_list A B t hγ hp hr hd (Y ω) (hy ω))
  calc
    _ = ∑ _p ∈ pairs, L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ pairs, ∫ ω, f p ω ∂μ := sum_le_sum hL
    _ ≤ ∑ p, ∫ ω, f p ω ∂μ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
        integral_nonneg (fun _ => hp _ _)
    _ = ∫ ω, ∑ p, f p ω ∂μ := (integral_finsetSum _ fun p _ => hi p).symm
    _ ≤ _ := by
      let c := Real.sqrt (Fintype.card ι * D / γ) * Real.sqrt (Fintype.card κ * D / γ)
      have he : (∫ _ : Ω, c ∂μ) = c := by simp
      refine (integral_mono (integrable_finsetSum _ fun p _ => hi p)
        (integrable_const c) ?_).trans_eq he
      intro ω
      change ∑ p, f p ω ≤ c
      rw [Fintype.sum_prod_type]
      have h := real_inner_le_norm (∑ i, A (X i)) (∑ j, A (Y ω j))
      simp only [sum_inner] at h
      simp only [inner_sum] at h
      exact h.trans (mul_le_mul ha (hb ω) (norm_nonneg _) (Real.sqrt_nonneg _))

#print axioms one_list
#print axioms two_lists

end PackingIncidence

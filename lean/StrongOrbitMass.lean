import StrongOrbitFeatures

/-! The average overlap of two scaled projections is bounded below
by the square of the average trace divided by the matrix size. -/
noncomputable section
open Real Set Matrix MeasureTheory Quantitative.Code
namespace Quantitative.Orbit

variable {X J : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype J]

def pair (P Q : Matrix J J ℝ) := ∑ i, ∑ j, P i j * Q i j

theorem pair_trace (P Q : Matrix J J ℝ) : pair P Q = trace (Pᵀ * Q) := by
  unfold pair
  rw [Finset.sum_comm]
  rfl

theorem pair_diag (P : Matrix J J ℝ) : (trace P)^2 ≤ (Fintype.card J:ℝ) * pair P P := by
  classical
  have ha : (trace P)^2 ≤ (Fintype.card J:ℝ) * ∑ i, P i i * P i i := by
    simpa [trace,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : J => (1:ℝ)) (fun i => P i i)
  apply ha.trans
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  exact Finset.single_le_sum (f := fun j => P i j * P i j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem mass_pair (μ : Measure X) [IsProbabilityMeasure μ] (P : X → Matrix J J ℝ)
    (hp : ∀ i j, Continuous (fun x => P x i j)) :
    (∫ x, trace (P x) ∂μ)^2 ≤ (Fintype.card J:ℝ) *
      ∫ x, ∫ y, pair (P x) (P y) ∂μ ∂μ := by
  have hi (i j : J) : Integrable (fun x => P x i j) μ :=
    (hp i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : Matrix J J ℝ := Matrix.of (fun i j => ∫ x, P x i j ∂μ)
  have he (x : X) : (∫ y, pair (P x) (P y) ∂μ) = pair (P x) A := by
    unfold pair
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      (hi i j).const_mul (P x i j))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul (P x i j))]
      simp only [integral_const_mul,A,of_apply]
  have ha : (∫ x, pair (P x) A ∂μ) = pair A A := by
    unfold pair
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      (hi i j).mul_const (A i j))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_finsetSum _ (fun j _ => (hi i j).mul_const (A i j))]
      simp only [integral_mul_const,A,of_apply]
  have ht : (∫ x, trace (P x) ∂μ) = trace A :=
    integral_finsetSum _ fun i _ => hi i i
  simp_rw [ht,he,ha]
  exact pair_diag _

end Quantitative.Orbit
#print axioms Quantitative.Orbit.mass_pair

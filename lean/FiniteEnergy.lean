import Amplification
import GaussianCS

/-! The finite measure version of (4) in the short paper. -/

open GaussianAmplification
open Real
noncomputable section

namespace PackingFinite

variable {α V : Type*} [Fintype α] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Retain the original mass on the good tuples. -/
def retained {m : ℕ} (p : Law α) (good : Tuple m α → Prop)
    [DecidablePred good] (X : Tuple m α) : ℝ :=
  if good X then (p.pairs m).w X else 0

/-- Set the location of a removed atom to zero. It has weight zero. -/
def atSum {m : ℕ} (v : α → V) (good : Tuple m α → Prop)
    [DecidablePred good] (X : Tuple m α) : V :=
  if good X then signedSum v X else 0

/-- Start with distances on a single finite probability space, pass to signed
sums of 2m samples, discard arbitrary exceptional tuples, and bound by the
actual Gaussian energy of the retained measure with its original weights.
The squared-radius excess D costs exactly exp(2πuD). -/
theorem distance_to_energy {m : ℕ} (p : Law α) (v : α → V)
    (good : Tuple m α → Prop) [DecidablePred good]
    {u t D : ℝ} (hu : 0 < u) (ht : 0 < t) (hD : 0 ≤ D)
    (hs : ∀ X, good X → ‖signedSum v X‖ ^ 2 ≤
      Module.finrank ℝ V / (4 * π * u) + D) :
    ‖mean p (fun x => mean p (fun y =>
        phase (π * t * ‖v x - v y‖ ^ 2)))‖ ^ ((2*m)^2)
      - 2 * lost (p.pairs m) good ≤
    (exp 1 * GaussianCS.width u t / t) ^ (Module.finrank ℝ V / 2 : ℝ) *
      exp (2 * π * u * D) *
      GaussianCS.energy (GaussianCS.width u t) (atSum v good) (retained p good) := by
  have hr : ∀ X, 0 ≤ retained p good X := by
    intro X
    unfold retained
    split
    · exact (p.pairs m).nonneg _
    · exact le_rfl
  have hx : ∀ X, ‖atSum v good X‖ ^ 2 ≤ Module.finrank ℝ V / (4 * π * u) + D := by
    intro X
    unfold atSum
    split
    · exact hs X ‹good X›
    · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  rw [two_mul (lost _ _)]
  refine (amplification_restricted p p v v t m good good).trans ?_
  refine le_trans (le_of_eq ?_) (GaussianCS.phase_le_shell_energy hu ht _ _ hr hx)
  congr 1
  unfold mean GaussianCS.phaseSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  by_cases hX : good X <;> by_cases hY : good Y <;>
    simp [atSum, retained, hX, hY, phase, GaussianCS.phase, mul_assoc]

#print axioms distance_to_energy

end PackingFinite

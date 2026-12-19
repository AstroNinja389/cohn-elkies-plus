import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import StrongAverage
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A rotation identity, proved by differentiating a finite polynomial
under the integral using its recurrence. -/
noncomputable section
open Real Set MeasureTheory
namespace Quantitative.Code

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {w e f : S → ℝ}

def polyMean (μ : Measure S) (f w e : S → ℝ) (j : ℕ) (r : ℝ) :=
  ∫ x, f x * (w x + r*e x)^j ∂μ

theorem polyMean_int (hf : Continuous f) (hw : Continuous w)
    (he : Continuous e) (j : ℕ) (r : ℝ) :
    Integrable (fun x => f x * (w x + r*e x)^j) μ :=
  int_cont (hf.mul ((hw.add (continuous_const.mul he)).pow j))

omit [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S] in
theorem polyMean_zero (μ : Measure S) (f w e : S → ℝ) (j : ℕ) :
    polyMean μ f w e j 0 = ∫ x, f x * w x ^ j ∂μ := by simp [polyMean]

theorem polyMean_succ (hf : Continuous f) (hw : Continuous w) (he : Continuous e)
    (j : ℕ) (r : ℝ) : polyMean μ f w e (j+1) r =
      polyMean μ (fun x => f x*w x) w e j r +
      r * polyMean μ (fun x => f x*e x) w e j r := by
  unfold polyMean
  have h₁ : Continuous (fun x => f x*w x) := hf.mul hw
  have h₂ : Continuous (fun x => f x*e x) := hf.mul he
  rw [← integral_const_mul, ← integral_add (polyMean_int h₁ hw he j r)
    ((polyMean_int h₂ hw he j r).const_mul r)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [pow_succ]
  ring

theorem polyMean_deriv (hf : Continuous f) (hw : Continuous w) (he : Continuous e)
    (j : ℕ) : HasDerivAt (polyMean μ f w e j)
      ((j:ℝ) * ∫ x, f x*e x*w x^(j-1) ∂μ) 0 := by
  induction j generalizing f with
  | zero =>
    unfold polyMean
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const (0:ℝ) (∫ x, f x ∂μ)
  | succ j ih =>
    have h₁ := ih (f := fun x => f x * w x) (hf.mul hw)
    have h₂ := ih (f := fun x => f x * e x) (hf.mul he)
    have hd := HasDerivAt.add h₁ ((hasDerivAt_id' (0:ℝ)).mul h₂)
    rw [show polyMean μ f w e (j+1) = _ from funext (polyMean_succ hf hw he j)]
    convert hd using 1
    rw [Nat.add_sub_cancel, polyMean_zero, Nat.cast_add, Nat.cast_one, zero_mul,
      add_zero, one_mul]
    cases j with
    | zero => simp
    | succ j =>
      have heq (x : S) : f x * w x * e x * w x ^ (j+1-1) = f x*e x*w x ^ (j+1) := by
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      simp_rw [heq]
      ring

theorem rotation_integral (hf : Continuous f) (hw : Continuous w) (he : Continuous e)
    (j : ℕ) (h : ∀ r : ℝ, (∫ x, f x*(e x-r*w x)*(w x+r*e x)^(j+1) ∂μ) = 0) :
    (j+1 : ℝ) * (∫ x, f x * w x^j * e x^2 ∂μ) =
      ∫ x, f x * w x^(j+2) ∂μ := by
  have h₁ : Continuous (fun x => f x*e x) := hf.mul he
  have h₂ : Continuous (fun x => f x*w x) := hf.mul hw
  have hfun : polyMean μ (fun x => f x*e x) w e (j+1) =
      fun r => r * polyMean μ (fun x => f x*w x) w e (j+1) r := by
    funext r
    apply sub_eq_zero.mp
    unfold polyMean
    rw [← integral_const_mul, ← integral_sub (polyMean_int h₁ hw he _ _)
      ((polyMean_int h₂ hw he _ _).const_mul _), ← h r]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  have hd := polyMean_deriv (μ := μ) h₁ hw he (j+1)
  have hd' := (hasDerivAt_id' (0:ℝ)).mul (polyMean_deriv (μ := μ) h₂ hw he (j+1))
  rw [hfun] at hd
  have heq := hd.unique hd'
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, zero_mul, add_zero,
      one_mul, polyMean_zero] at heq
  have ha (x : S) : f x*e x*e x*w x^j = f x*w x^j*e x^2 := by ring
  have hb (x : S) : f x*w x*w x^(j+1) = f x*w x^(j+2) := by ring
  simpa only [ha,hb] using heq

end Quantitative.Code
#print axioms Quantitative.Code.polyMean_deriv
#print axioms Quantitative.Code.rotation_integral

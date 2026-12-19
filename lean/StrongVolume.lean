import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A finite-dimensional upper bound replaces Stirling's asymptotic in the
four-point argument. The Gaussian majorant works also in odd dimensions. -/

noncomputable section
open Real MeasureTheory GaussianFourier
namespace Quantitative

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def radius (d : ℕ) : ℝ := √(d : ℝ) / (2 * π)
def ballVolume (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : Space d) (radius d))
def base : ℝ := √(exp 1 / (2 * π))

theorem base_pos : 0 < base := by unfold base; positivity

theorem ballVolume_nonneg (d : ℕ) : 0 ≤ ballVolume d := measureReal_nonneg

private theorem scale_identity (d : ℕ) :
    (π / (2 * π ^ 2)) ^ ((d : ℝ) / 2) * exp ((d : ℝ) / 2) = base ^ d := by
  have hp : π / (2 * π ^ 2) * exp 1 = exp 1 / (2 * π) := by
    field_simp
  unfold base
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    show (1 / (2 : ℝ)) * d = (d : ℝ) / 2 by ring, ← hp,
    Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, one_mul]

/-- At the paper's normalization the d-th root is at most the limiting base,
with no asymptotic error at all. -/
theorem ballVolume_le (d : ℕ) : ballVolume d ≤ base ^ d := by
  let B := Metric.ball (0 : Space d) (radius d)
  let f : Space d → ℝ := fun x => exp (-(2 * π ^ 2) * ‖x‖ ^ 2)
  have he : (∫ x, f x) = (π / (2 * π ^ 2)) ^ ((d : ℝ) / 2) := by
    simpa [f, Space] using integral_rexp_neg_mul_sq_norm
      (V := Space d) (show 0 < 2 * π ^ 2 by positivity)
  have hf : Integrable f := by
    by_contra h
    rw [integral_undef h] at he
    exact (ne_of_gt (by positivity)) he.symm
  have lower (x : Space d) (hx : x ∈ B) : exp (-((d : ℝ) / 2)) ≤ f x := by
    have hl : ‖x‖ < radius d := by simpa [B, Metric.mem_ball] using hx
    have hr : 2 * π ^ 2 * (radius d) ^ 2 = (d : ℝ) / 2 := by
      unfold radius
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hl.le 2)
      (by positivity : 0 ≤ 2 * π ^ 2)
    apply Real.exp_le_exp.mpr
    rw [neg_mul, ← hr]
    exact neg_le_neg h
  have hB : ballVolume d * exp (-((d : ℝ) / 2)) ≤ ∫ x, f x := by
    have h := setIntegral_ge_of_const_le (μ := volume) (f := f) (s := B)
      measurableSet_ball measure_ball_lt_top.ne lower hf.integrableOn
    exact h.trans (setIntegral_le_integral hf
      (Filter.Eventually.of_forall fun x => (exp_pos _).le))
  rw [Real.exp_neg, ← div_eq_mul_inv, he] at hB
  exact ((div_le_iff₀ (exp_pos _)).mp hB).trans_eq (scale_identity d)

#print axioms ballVolume_le
end Quantitative

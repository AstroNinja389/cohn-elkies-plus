import StrongOrbitMass
import Mathlib.Tactic.Module

noncomputable section
open Real Matrix Quantitative.Code
namespace Quantitative.Orbit

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {P Q : Matrix J J ℝ} {T B C : Matrix I J ℝ} {t a r : ℝ}

def residual (B T : Matrix I J ℝ) (P : Matrix J J ℝ) (r : ℝ) :=
  (B - r • T) * P

theorem cross (hp : Pᵀ = P) (ht : Tᵀ*T = 1)
    (hb : Bᵀ*C = t • (1 : Matrix J J ℝ))
    (h₁ : Tᵀ*B*P = a • P) (h₂ : Tᵀ*C*Q = a • Q) (r : ℝ) :
    (residual B T P r)ᵀ * residual C T Q r = (t - (2*r*a-r^2)) • (P * Q) := by
  have h₃ : P * Bᵀ * T = a • P := by
    simpa only [transpose_mul,transpose_transpose,hp,transpose_smul,Matrix.mul_assoc] using
      congrArg transpose h₁
  unfold residual
  rw [transpose_mul,hp,transpose_sub,transpose_smul,← Matrix.mul_assoc]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,h₃,
    Matrix.mul_assoc P Bᵀ C,hb,Matrix.mul_one,Matrix.mul_assoc P Tᵀ T,ht,
    Matrix.mul_assoc P Tᵀ C,Matrix.mul_assoc P (Tᵀ*C) Q,h₂]
  module

theorem exact_shift {s L : ℝ} (h : s ≤ L) (hL : 0 ≤ L) :
    ∃ r : ℝ, 2*r*√L-r^2 = s := by
  refine ⟨√L-√(L-s),?_⟩
  nlinarith [sq_sqrt hL,sq_sqrt (sub_nonneg.mpr h)]

end Quantitative.Orbit
#print axioms Quantitative.Orbit.cross

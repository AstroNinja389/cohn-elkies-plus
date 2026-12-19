import StrongOrbitElimination
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Real Matrix
namespace Quantitative.Orbit

variable {J : Type} [Fintype J] {P Q : Matrix J J ℝ} {c k d l : ℝ}

theorem square_nonneg (A : Matrix J J ℝ) : 0 ≤ trace (Aᵀ * A) := by
  simp only [trace,diag_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem Scaled.overlap (hp : Scaled P c k) (hq : Scaled Q d l) :
    0 ≤ trace (P * Q) := by
  rcases hp.nn.eq_or_lt with hc|hc
  · simp [hp.vanish hc.symm]
  rcases hq.nn.eq_or_lt with hd|hd
  · simp [hq.vanish hd.symm]
  have h := square_nonneg (P * Q)
  rw [transpose_mul,hq.symm,hp.symm,← Matrix.mul_assoc,
    Matrix.mul_assoc Q P P,hp.sq,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    trace_mul_comm (Q * P),← Matrix.mul_assoc,hq.sq,Matrix.smul_mul,
    trace_smul,trace_mul_comm Q P,smul_eq_mul,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hc) hd

theorem Scaled.trace_le (hp : Scaled P c k) (hc : 0 < c)
    (hq : Scaled Q 1 l) (h : P * Q = c • Q) : l ≤ k := by
  have he : Q * P = c • Q := by
    simpa only [transpose_mul,transpose_smul,hq.symm,hp.symm] using congrArg transpose h
  have ht := square_nonneg (P - c • Q)
  rw [transpose_sub,transpose_smul,hp.symm,hq.symm,sub_mul,mul_sub,mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,hp.sq,
    hq.sq,one_smul,h,he,trace_sub,trace_sub,trace_sub] at ht
  simp only [trace_smul,hp.tr,hq.tr,smul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  nlinarith only [ht]

theorem Scaled.rescale (hp : Scaled P c k) (a : ℝ) (ha : 0 ≤ a) :
    Scaled (a • P) (a*c) k := by
  refine ⟨by rw [transpose_smul,hp.symm],?_,?_,mul_nonneg ha hp.nn⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,hp.sq,smul_smul,smul_smul,smul_smul]
    ring_nf
  · rw [trace_smul,hp.tr,smul_eq_mul,mul_assoc]

end Quantitative.Orbit
#print axioms Quantitative.Orbit.Scaled.overlap
#print axioms Quantitative.Orbit.Scaled.trace_le

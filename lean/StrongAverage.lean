import StrongSpan
import Mathlib.MeasureTheory.Function.L2Space

/-! A scalar eigenfunction of a nonnegative positive semidefinite
averaging kernel of row mass at most one has eigenvalue in [0,1]. -/
noncomputable section
open MeasureTheory Submodule Finset
namespace Quantitative.Code

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

def applyKernel (μ : Measure S) (A : S → S → ℝ) (f : S → ℝ) (x : S) :=
  ∫ y, A x y * f y ∂μ

def PositiveIntegral (μ : Measure S) (A : S → S → ℝ) : Prop :=
  ∀ f : S → ℝ, Continuous f → 0 ≤ ∫ x, f x * applyKernel μ A f x ∂μ

theorem int_cont {V : Type} [NormedAddCommGroup V] {f : S → V} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {A : S → S → ℝ} {f : S → ℝ}

theorem averaged_eigenvalue [μ.IsOpenPosMeasure]
    (hp : PositiveIntegral μ A) (hn : ∀ x y, 0 ≤ A x y)
    (hc : ∀ x, Continuous (A x)) (hm : ∀ x, (∫ y, A x y ∂μ) ≤ 1)
    (hf : Continuous f) {z : S} (hz : f z ≠ 0) {r : ℝ}
    (he : ∀ x, applyKernel μ A f x = r * f x) : 0 ≤ r ∧ r ≤ 1 := by
  have hh := hp f hf
  simp_rw [he, show ∀ x, f x * (r * f x) = r * (f x * f x) from fun x => by ring,
    integral_const_mul] at hh
  have hpos : 0 < ∫ x, f x * f x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (hf.mul hf) (int_cont (hf.mul hf))
      (fun x => mul_self_nonneg (f x)) (mul_ne_zero hz hz)
  have hr := nonneg_of_mul_nonneg_left hh hpos
  refine ⟨hr, ?_⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨z,Set.mem_univ _⟩ hf.norm.continuousOn
  have hx' : 0 < ‖f x‖ := lt_of_lt_of_le (norm_pos_iff.mpr hz) (hx (Set.mem_univ z))
  apply le_of_mul_le_mul_right _ hx'
  rw [← Real.norm_of_nonneg hr, ← norm_mul, ← he, applyKernel]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (int_cont ((hc x).mul hf).norm)
    (int_cont ((hc x).mul (continuous_const (y := ‖f x‖)))) ?_).trans ?_
  · intro y
    change ‖A x y * f y‖ ≤ A x y * ‖f x‖
    rw [norm_mul, Real.norm_of_nonneg (hn x y)]
    exact mul_le_mul_of_nonneg_left (hx (Set.mem_univ y)) (hn x y)
  · change (∫ y, A x y * ‖f x‖ ∂μ) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hm x) hx'.le

omit [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem test_nonzero {p : S → V} (hp : span ℝ (Set.range p) = ⊤)
    {v : V} (hv : v ≠ 0) : ∃ z, inner ℝ v (p z) ≠ 0 := by
  by_contra! h
  have hu (w : V) : inner ℝ v w = 0 := by
    have hm : w ∈ span ℝ (Set.range p) := hp.symm ▸ mem_top
    induction hm using span_induction with
    | mem u hu => obtain ⟨x,rfl⟩ := hu; exact h x
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul a b _ hb => rw [real_inner_smul_right, hb, mul_zero]
  exact hv (inner_self_eq_zero.mp (hu v))

theorem gram_sum {I : Type} [Fintype I] (x : I → S) (a : I → ℝ)
    (p q : S → V) :
    (∑ i, ∑ j, a i * a j * inner ℝ (p (x i)) (q (x j))) =
      inner ℝ (∑ i, a i • p (x i)) (∑ i, a i • q (x i)) := by
  rw [sum_inner]
  simp_rw [inner_sum, real_inner_smul_right, real_inner_smul_left]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end Quantitative.Code
#print axioms Quantitative.Code.averaged_eigenvalue
#print axioms Quantitative.Code.test_nonzero
#print axioms Quantitative.Code.gram_sum

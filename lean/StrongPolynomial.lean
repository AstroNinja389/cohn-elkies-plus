import StrongAverage

/-! Polynomial approximants to the inverse coordinate density.
Every approximant is a finite sum of squares in kernel form. -/
noncomputable section
open MeasureTheory Finset
namespace Quantitative.Code

variable {S : Type} [TopologicalSpace S] {A B : S → S → ℝ}

def Features (A : S → S → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → S → ℝ),
    (∀ i, Continuous (v i)) ∧ ∀ x y, A x y = ∑ i, v i x * v i y

theorem Features.add (ha : Features A) (hb : Features B) :
    Features (fun x y => A x y + B x y) := by
  obtain ⟨I,_,v,hv,he⟩ := ha
  obtain ⟨J,_,w,hw,hf⟩ := hb
  refine ⟨I ⊕ J, inferInstance, Sum.elim v w, ?_, ?_⟩
  · rintro (i | j)
    · exact hv i
    · exact hw j
  · intro x y
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, he, hf]

theorem Features.mul (ha : Features A) (hb : Features B) :
    Features (fun x y => A x y * B x y) := by
  obtain ⟨I,_,v,hv,he⟩ := ha
  obtain ⟨J,_,w,hw,hf⟩ := hb
  refine ⟨I × J, inferInstance, fun ij x => v ij.1 x * w ij.2 x,
    fun ij => (hv _).mul (hw _), ?_⟩
  intro x y
  dsimp only
  rw [he, hf, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem Features.const {c : ℝ} (hc : 0 ≤ c) :
    Features (S := S) (fun _ _ => c) :=
  ⟨Unit, inferInstance, fun _ _ => Real.sqrt c, fun _ => continuous_const,
    fun _ _ => by simp [Real.mul_self_sqrt hc]⟩

theorem Features.pow (ha : Features A) (n : ℕ) :
    Features (fun x y => A x y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Features.const zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul ha

def trunc (m n : ℕ) (u : ℝ) := (∑ i ∈ range n, (u^2)^i)^m

theorem Features.truncation (ha : Features A) (m n : ℕ) :
    Features (fun x y => trunc m n (A x y)) := by
  unfold trunc
  apply Features.pow
  induction n with
  | zero => simp only [range_zero, sum_empty]; exact Features.const le_rfl
  | succ n ih => simp only [sum_range_succ]; exact ih.add ((ha.pow 2).pow n)

theorem Features.continuous (ha : Features A) (x : S) : Continuous (A x) := by
  obtain ⟨I,_,v,hv,he⟩ := ha
  rw [show A x = _ from funext (he x)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (hv i)

variable [MeasurableSpace S] [CompactSpace S] [OpensMeasurableSpace S]
   {μ : Measure S} [IsFiniteMeasure μ]

theorem Features.positive (ha : Features A) : PositiveIntegral μ A := by
  obtain ⟨I,_,v,hv,he⟩ := ha
  intro f hf
  let z (i : I) := ∫ y, v i y * f y ∂μ
  have hc (i : I) : Integrable (fun y => v i y * f y) μ := int_cont ((hv i).mul hf)
  have hk (x : S) : applyKernel μ A f x = ∑ i, v i x * z i := by
    unfold applyKernel
    simp only [he, sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun i _ => (hc i).const_mul (v i x))]
    simp only [integral_const_mul, z]
  have hi (x : S) : f x * applyKernel μ A f x = ∑ i, z i * (v i x * f x) := by
    rw [hk, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hi]
  rw [integral_finsetSum _ (fun i _ => (hc i).const_mul (z i))]
  refine sum_nonneg fun i _ => ?_
  rw [integral_const_mul]
  exact mul_self_nonneg (z i)

end Quantitative.Code
#print axioms Quantitative.Code.Features.truncation
#print axioms Quantitative.Code.Features.positive

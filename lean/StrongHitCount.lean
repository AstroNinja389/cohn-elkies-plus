import StrongObservation
import StrongAnnular

noncomputable section
open Real MeasureTheory Metric Filter Finset Quantitative.Angle
namespace Quantitative.Code

variable {m : ℕ} {I J : Type} [Fintype I] [Fintype J]

def hits (U : I → Set (Space m)) (z : Space m) : Finset I := by
  classical
  exact univ.filter (fun i => z ∈ U i)

theorem mem_hits {U : I → Set (Space m)} {z : Space m} {i : I} :
    i ∈ hits U z ↔ z ∈ U i := by
  classical
  simp [hits]

theorem hits_sum (U : I → Set (Space m)) (z : Space m) :
    ((hits U z).card : ℝ) = ∑ i, (U i).indicator (1 : Space m → ℝ) z := by
  classical
  unfold hits
  simp [Set.indicator]

theorem hits_integral (U : I → Set (Space m))
    (h : ∀ i, MeasurableSet (U i)) (hf : ∀ i, volume (U i) ≠ ⊤) :
    Integrable (fun z => ((hits U z).card : ℝ)) ∧
    ∫ z, ((hits U z).card : ℝ) = ∑ i, volume.real (U i) := by
  simp_rw [hits_sum]
  have hi (i : I) : Integrable ((U i).indicator (1 : Space m → ℝ)) :=
    (integrable_indicator_iff (h i)).mpr (integrableOn_const (hf i))
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_one (h i)

theorem hit_comparison (U : I → Set (Space m)) (W : J → Set (Space m))
    (hu : ∀ i, MeasurableSet (U i)) (hu' : ∀ i, volume (U i) ≠ ⊤)
    (hw : ∀ j, MeasurableSet (W j)) (hw' : ∀ j, volume (W j) ≠ ⊤)
    {A B C : ℝ} (ha : ∀ i, volume.real (U i) ≤ A)
    (hb : ∀ j, B ≤ volume.real (W j)) (hc : 0 ≤ C)
    (h : ∀ z, ((hits W z).card : ℝ) ≤ (hits U z).card * C) :
    (Fintype.card J : ℝ)*B ≤ Fintype.card I*A*C := by
  obtain ⟨hi,he⟩ := hits_integral U hu hu'
  obtain ⟨hj,hf⟩ := hits_integral W hw hw'
  have ht := integral_mono hj (hi.mul_const C) h
  rw [hf,integral_mul_const,he] at ht
  have h₁ := Finset.sum_le_sum (s := univ) (fun i _ => ha i)
  have h₂ := Finset.sum_le_sum (s := univ) (fun j _ => hb j)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul] at h₁ h₂
  exact h₂.trans (ht.trans (mul_le_mul_of_nonneg_right h₁ hc))

end Quantitative.Code
#print axioms Quantitative.Code.hit_comparison

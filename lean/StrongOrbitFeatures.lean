import StrongOrbitDual

noncomputable section
open Real Set Submodule MeasureTheory Quantitative.Code
namespace Quantitative.Orbit

variable {X G H I : Type} [TopologicalSpace X] {ρ : H → X → X} [Fintype I]

theorem gram_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : I → X → E) (hc : ∀ i, Continuous (p i))
    (hf : ∀ i, (span ℝ (range (p i))).FG) :
    FiniteGram (fun x y => ∑ i, inner ℝ (p i x) (p i y)) := by
  let W := fun i => span ℝ (range (p i))
  let _ : ∀ i, FiniteDimensional ℝ (W i) := fun i => (fg_iff_finiteDimensional _).mp (hf i)
  let q : X → PiLp 2 (fun i => W i) :=
    fun x => WithLp.toLp 2 (fun i => ⟨p i x,subset_span (mem_range_self _)⟩)
  have cq : Continuous q := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (hc i).subtype_mk _)
  have h := finite_gram q cq ((fg_iff_finiteDimensional _).mpr inferInstance)
  simp only [PiLp.inner_apply] at h
  exact h

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem average_gram (f : I → X → ℝ) (hf : ∀ i, Regular ρ (f i)) (r : G → H)
    (hr : Continuous (fun z : X × G => ρ (r z.2) z.1))
    (μ : Measure G) [IsFiniteMeasure μ] :
    FiniteGram (fun x y => ∫ g, ∑ i, f i (ρ (r g) x)*f i (ρ (r g) y) ∂μ) := by
  choose p hp hq he using fun i => (hf i).lift r hr μ
  have hc (i : I) (x : X) : Continuous (fun g => f i (ρ (r g) x)) :=
    (hf i).cont.comp (hr.comp (continuous_const.prodMk continuous_id))
  have hi (x y : X) :
      (∫ g, ∑ i, f i (ρ (r g) x)*f i (ρ (r g) y) ∂μ) =
        ∑ i, inner ℝ (p i x) (p i y) := by
    simp_rw [he]
    exact integral_finsetSum _ fun i _ =>
      ((hc i x).mul (hc i y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hi]
  exact gram_sum p hp hq

theorem gram_psd {B : X → X → ℝ} (hb : FiniteGram B) : PSD B := by
  obtain ⟨E,_,_,_,p,_,_,h⟩ := hb
  intro I _ x a
  have hi := real_inner_self_nonneg (x := ∑ i, a i • p (x i))
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← h] at hi
  have hs (i j : I) : B (x j) (x i) = B (x i) (x j) := by
    rw [h,h,real_inner_comm]
  exact hi.trans_eq (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [hs i j])

end Quantitative.Orbit
#print axioms Quantitative.Orbit.average_gram
#print axioms Quantitative.Orbit.gram_psd

import StrongOrbitSelection
import StrongSphere
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Real Set Submodule MeasureTheory Quantitative.Code
namespace Quantitative.Orbit

variable {X G H : Type} [TopologicalSpace X] {ρ : H → X → X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Transposition preserves finite rank. -/
theorem Regular.dual {f : X → ℝ} (hf : Regular ρ f) (r : G → H) :
    (span ℝ (range (fun x g => f (ρ (r g) x)))).FG := by
  let W := space ρ f
  let _ : FiniteDimensional ℝ W := (fg_iff_finiteDimensional _).mp hf.fg
  let L : (W →ₗ[ℝ] ℝ) →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun z g => z ⟨_,mem ρ f (r g)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := (fg_iff_finiteDimensional (LinearMap.range L)).mpr inferInstance
  refine h.of_le (span_le.mpr ?_)
  rintro _ ⟨x,rfl⟩
  exact ⟨(LinearMap.proj x).comp W.subtype,rfl⟩

theorem finite_gram (p : X → E) (hc : Continuous p)
    (h : (span ℝ (range p)).FG) :
    FiniteGram (fun x y => inner ℝ (p x) (p y)) := by
  let W := span ℝ (range p)
  let q : X → W := fun x => ⟨p x,subset_span (mem_range_self _)⟩
  exact ⟨W,inferInstance,inferInstance,(fg_iff_finiteDimensional _).mp h,q,
    hc.subtype_mk _,by
      apply map_injective_of_injective W.subtype_injective
      rw [map_span,← Set.range_comp,Submodule.map_top,range_subtype]
      rfl,fun _ _ => rfl⟩

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem Regular.lift {f : X → ℝ} (hf : Regular ρ f) (r : G → H)
    (hr : Continuous (fun z : X × G => ρ (r z.2) z.1))
    (μ : Measure G) [IsFiniteMeasure μ] :
    ∃ p : X → Lp ℝ 2 μ, Continuous p ∧ (span ℝ (range p)).FG ∧
      ∀ x y, inner ℝ (p x) (p y) = ∫ g, f (ρ (r g) x)*f (ρ (r g) y) ∂μ := by
  let q : C(X,C(G,ℝ)) := ContinuousMap.curry ⟨_,hf.cont.comp hr⟩
  let L := ContinuousMap.toLp (E := ℝ) 2 μ ℝ
  have hq : (span ℝ (range q)).FG := by
    apply (fg_map_iff (FunLike.coeLinearMap ℝ C(G,ℝ)) (fun _ _ h => ContinuousMap.ext (congrFun h))).mp
    rw [map_span,← Set.range_comp]
    exact hf.dual r
  refine ⟨L ∘ q,L.continuous.comp q.continuous,?_,?_⟩
  · rw [Set.range_comp]
    have he := hq.map L.toLinearMap
    rw [map_span] at he
    exact he
  intro x y
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (q x),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (q y)] with g hx hy
  change inner ℝ (L (q x) g) (L (q y) g) = _
  rw [show L (q x) g = q x g from hx,show L (q y) g = q y g from hy,
    Real.inner_apply]
  rfl

end Quantitative.Orbit
#print axioms Quantitative.Orbit.finite_gram
#print axioms Quantitative.Orbit.Regular.lift

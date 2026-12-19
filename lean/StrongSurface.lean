import StrongReflections
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Spherical probability and its invariance under orthogonal maps. -/
noncomputable section
open Real Set MeasureTheory Metric Module
open scoped Pointwise ENNReal
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def sphereMap (R : V ≃ₗᵢ[ℝ] V) : UnitSphere V ≃ₜ UnitSphere V where
  toFun := onSphere R
  invFun := onSphere R.symm
  left_inv := fun _ => Subtype.ext (R.symm_apply_apply _)
  right_inv := fun _ => Subtype.ext (R.apply_symm_apply _)
  continuous_toFun := (R.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtypeVal).subtype_mk _

theorem cone_preimage (R : V ≃ₗᵢ[ℝ] V) (s : Set (UnitSphere V)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (onSphere R ⁻¹' s)) =
      R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  rw [mem_preimage, Set.mem_smul, Set.mem_smul]
  constructor
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨r,hr,R v,⟨onSphere R v,hv,rfl⟩,(map_smul R r _).symm⟩
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,he⟩
    refine ⟨r,hr,R.symm v,⟨onSphere R.symm v,?_,rfl⟩,?_⟩
    · change onSphere R (onSphere R.symm v) ∈ s
      rw [show onSphere R (onSphere R.symm v) = v from (sphereMap R).apply_symm_apply v]
      exact hv
    · rw [← map_smul, he, R.symm_apply_apply]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

def probability (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] : Measure (UnitSphere V) :=
  let σ := (volume : Measure V).toSphere
  (σ univ)⁻¹ • σ

theorem invariant_probability : Invariant (probability V) := by
  intro R f
  have he : MeasurableEmbedding (onSphere R) := (sphereMap R).measurableEmbedding
  have hm : MeasurePreserving (onSphere R) (probability V) (probability V) := by
    refine ⟨he.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply he.measurable hs]
    unfold probability
    dsimp only
    rw [smul_apply,smul_apply]
    have hσ : (volume : Measure V).toSphere (onSphere R ⁻¹' s) =
        (volume : Measure V).toSphere s := by
      rw [Measure.toSphere_apply' _ (he.measurable hs), Measure.toSphere_apply' _ hs,
        cone_preimage, R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]
    rw [hσ]
  exact hm.integral_comp he f

instance probability_one [Nontrivial V] : IsProbabilityMeasure (probability V) := by
  rw [isProbabilityMeasure_iff]
  unfold probability
  dsimp only
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr
    (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

instance probability_open : (probability V).IsOpenPosMeasure := by
  constructor
  intro U hu hn
  unfold probability
  dsimp only
  rw [smul_apply,smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (Measure.IsOpenPosMeasure.open_pos _ hu hn)

end Quantitative.Code
#print axioms Quantitative.Code.invariant_probability
#print axioms Quantitative.Code.probability_one
#print axioms Quantitative.Code.probability_open

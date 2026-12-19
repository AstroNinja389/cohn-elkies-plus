import StrongOrbitMotion
import StrongOrbitNull

noncomputable section
open Real Set Submodule Filter Topology MeasureTheory Quantitative.Code
open scoped ENNReal
namespace Quantitative.Orbit

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem near (x : UnitSphere V) {K U : Set (UnitSphere V)} (hk : IsCompact K)
    (hu : IsOpen U) (h : K ⊆ U) : ∀ᶠ y in 𝓝 x, MapsTo (onSphere (motion x y)) K U := by
  let W := {p : UnitSphere V × UnitSphere V | onSphere (motion x p.1) p.2 ∈ U}
  have hw : {x} ×ˢ K ⊆ interior W := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    have he : y = x := hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr ((motion_cont x z)
      (hu.mem_nhds (by simpa only [motion_origin] using h hz)))
  obtain ⟨s,t,hs,_,hxs,hkt,hst⟩ := generalized_tube_lemma isCompact_singleton hk
    isOpen_interior hw
  filter_upwards [hs.mem_nhds (hxs (mem_singleton x))] with y hy
  exact fun z hz => (interior_subset (hst (show (y,z) ∈ s ×ˢ t from ⟨hy,hkt hz⟩)) : (y,z) ∈ W)

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]

omit [Nontrivial V] in
theorem measure_preserved (R : V ≃ₗᵢ[ℝ] V) {K : Set (UnitSphere V)} (hk : MeasurableSet K) :
    probability V (onSphere R ⁻¹' K) = probability V K := by
  have hm : MeasurableSet (onSphere R ⁻¹' K) := hk.preimage (sphereMap R).measurable
  unfold probability
  dsimp only
  rw [smul_apply,smul_apply,Measure.toSphere_apply' _ hm,
    Measure.toSphere_apply' _ hk,cone_preimage,
    R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

theorem overlap_open {K : Set (UnitSphere V)} (hk : IsClosed K)
    (hp : 0 < probability V K)
    (hs : ∀ R, 0 < probability V (K ∩ (onSphere R ⁻¹' K)) → MapsTo (onSphere R) K K) :
    IsOpen K := by
  obtain ⟨U,hku,hu,hsmall⟩ := hk.isCompact.exists_isOpen_lt_of_lt (μ := probability V)
    (probability V K + probability V K) (ENNReal.lt_add_right (measure_ne_top _ _) hp.ne')
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [near x hk.isCompact hu hku] with y hy
  rw [← motion_target x y]
  refine hs _ ?_ hx
  let R := motion x y
  have he := measure_union_add_inter (μ := probability V) K
    (hk.measurableSet.preimage (sphereMap R).measurable)
  change probability V (K ∪ (onSphere R ⁻¹' K)) + probability V (K ∩ (onSphere R ⁻¹' K)) =
    probability V K + probability V (onSphere R ⁻¹' K) at he
  rw [measure_preserved R hk.measurableSet] at he
  have hl := measure_mono (μ := probability V)
    (show K ∪ (onSphere R ⁻¹' K) ⊆ onSphere R ⁻¹' U from union_subset hy (preimage_mono hku))
  rw [measure_preserved R hu.measurableSet] at hl
  by_contra! h
  rw [nonpos_iff_eq_zero.mp h,add_zero] at he
  exact hsmall.not_ge (he ▸ hl)

end Quantitative.Orbit
#print axioms Quantitative.Orbit.overlap_open

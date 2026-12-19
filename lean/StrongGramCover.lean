import StrongGramLocal

/-! Compactness gives a single finite number of classes for all
parameters in a compact set. -/
noncomputable section
open Real Filter Topology Quantitative.Angle
namespace Quantitative.Code

def Covered (K : Set Sample) (η : ℝ) : Prop :=
  ∃ (s : Finset (Set Sample)) (δ : ℝ), 0 < δ ∧
    (∀ p ∈ K, ∃ U ∈ s, p ∈ U) ∧
    ∀ᶠ m : ℕ in atTop, ∀ U ∈ s, ClassEstimate m η δ U

theorem finite_cover {g : ℝ → ℝ} (hk : KLRate) (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) {K : Set Sample} (hc : IsCompact K)
    (ha : ∀ p ∈ K, admissible p.1) : Covered K η := by
  classical
  refine hc.induction_on (p := fun S => Covered S η) ?_ ?_ ?_ ?_
  · exact ⟨∅,1,one_pos,by simp,Eventually.of_forall (by simp)⟩
  · intro s t hst ht
    obtain ⟨u,δ,hd,h₁,h₂⟩ := ht
    exact ⟨u,δ,hd,fun p hp => h₁ p (hst hp),h₂⟩
  · intro s t h₁ h₂
    obtain ⟨u,δ,hd,h₃,h₄⟩ := h₁
    obtain ⟨v,ε,he,h₅,h₆⟩ := h₂
    refine ⟨u ∪ v,min δ ε,lt_min hd he,?_,?_⟩
    · rintro p (hp | hp)
      · obtain ⟨U,hu,h⟩ := h₃ p hp
        exact ⟨U,Finset.mem_union.mpr (Or.inl hu),h⟩
      · obtain ⟨U,hu,h⟩ := h₅ p hp
        exact ⟨U,Finset.mem_union.mpr (Or.inr hu),h⟩
    · filter_upwards [h₄,h₆] with m hm hn
      intro U hu
      rcases Finset.mem_union.mp hu with h | h
      · exact ClassEstimate.shrink (@hm U h) (min_le_left _ _)
      · exact ClassEstimate.shrink (@hn U h) (min_le_right _ _)
  · intro p hp
    obtain ⟨U,hu,δ,hd,he⟩ := local_estimate hk hg hs hη p (ha p hp)
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hu,{U},δ,hd,?_,?_⟩
    · exact fun _ hh => ⟨U,Finset.mem_singleton_self _,hh⟩
    · filter_upwards [he] with m hm
      intro W hw
      rw [Finset.mem_singleton.mp hw]
      exact @hm

theorem compact_cover {g : ℝ → ℝ} (hk : KLRate) (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) {P : Set Parameters} (hc : IsCompact P)
    (ha : ∀ p ∈ P, admissible p) (R : ℝ) :
    Covered (P ×ˢ Metric.closedBall (0 : Quad) R) η :=
  finite_cover hk hg hs hη (hc.prod (isCompact_closedBall _ _)) (fun p hp => ha p.1 hp.1)

end Quantitative.Code
#print axioms Quantitative.Code.finite_cover
#print axioms Quantitative.Code.compact_cover

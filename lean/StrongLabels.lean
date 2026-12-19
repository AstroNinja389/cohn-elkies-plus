import StrongGramLocal

noncomputable section
open Real Filter Topology
namespace Quantitative.Code

theorem label_cover {X I : Type} (s : Finset (Set X)) (a : I → X)
    (h : ∀ i, ∃ U ∈ s, a i ∈ U) :
    ∃ f : I → Fin (Fintype.card ↥s + 1), ∀ i, ∃ U ∈ s,
      ∀ j, f j = f i → a j ∈ U := by
  classical
  have hh (i : I) : ∃ U : ↥s, a i ∈ U.val := by
    obtain ⟨U,hu,h₁⟩ := h i
    exact ⟨⟨U,hu⟩,h₁⟩
  choose g hg using hh
  let e := Fintype.equivFin ↥s
  refine ⟨fun i => (e (g i)).castSucc,fun i => ⟨(g i).val,(g i).property,?_⟩⟩
  intro j hj
  rw [← e.injective (Fin.castSucc_injective _ hj)]
  exact hg j

theorem length_cover (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ l : ℕ, 0 < l ∧ ∀ {I : Type} (a : I → ℝ), (∀ i, a i ∈ Set.Icc 0 R) →
      ∃ f : I → Fin l, ∀ i j, f i = f j → |a i-a j| ≤ δ := by
  classical
  let U := fun t : ℝ => Metric.ball t (δ/2)
  obtain ⟨s,_,hh⟩ := (isCompact_Icc (a := 0) (b := R)).elim_nhds_subcover U
    (fun t _ => Metric.ball_mem_nhds t (by positivity))
  let v := s.image U
  refine ⟨Fintype.card ↥v + 1,by omega,?_⟩
  intro I a ha
  have h (i : I) : ∃ W ∈ v, a i ∈ W := by
    obtain ⟨t,ht,hi⟩ := Set.mem_iUnion₂.mp (hh (ha i))
    exact ⟨U t,Finset.mem_image_of_mem _ ht,hi⟩
  obtain ⟨f,hf⟩ := label_cover v a h
  refine ⟨f,?_⟩
  intro i j hij
  obtain ⟨W,hw,hc⟩ := hf j
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hw
  have h₁ := Metric.mem_ball.mp (hc i hij)
  have h₂ := Metric.mem_ball.mp (hc j rfl)
  rw [← Real.dist_eq]
  linarith [dist_triangle_right (a i) (a j) t]

end Quantitative.Code
#print axioms Quantitative.Code.label_cover
#print axioms Quantitative.Code.length_cover

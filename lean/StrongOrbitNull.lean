import StrongOrbit

noncomputable section
open Set Submodule MeasureTheory Filter Topology
namespace Quantitative.Orbit

variable {X G : Type} [TopologicalSpace X] {ρ : G → X → X} {f : X → ℝ}

def vanish (W : Submodule ℝ (X → ℝ)) (s : Set X) : Submodule ℝ W where
  carrier := {u | ∀ x ∈ s, (u : X → ℝ) x = 0}
  add_mem' := by
    intro u v hu hv x hx
    change (u : X → ℝ) x + (v : X → ℝ) x = 0
    rw [hu x hx,hv x hx,add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro a u h x hx
    change a*(u : X → ℝ) x = 0
    rw [h x hx,mul_zero]

def locus (W : Submodule ℝ (X → ℝ)) (s : Set X) :=
  {x | ∀ u ∈ vanish W s, (u : X → ℝ) x = 0}

theorem Regular.cont_mem (h : Regular ρ f) (hr : ∀ R, Continuous (ρ R))
    (v : space ρ f) : Continuous (v : X → ℝ) := by
  refine span_induction (p := fun g _ => Continuous g) ?_ continuous_const
    (fun _ _ _ _ ha hb => ha.add hb) (fun _ _ _ ha => continuous_const.smul ha) v.property
  rintro _ ⟨R,rfl⟩
  exact h.cont.comp (hr R)

theorem Regular.precomp (_h : Regular ρ f)
    (hm : ∀ R S, ∃ T, ρ R ∘ ρ S = ρ T) (v : space ρ f) (R : G) :
    (v : X → ℝ) ∘ ρ R ∈ space ρ f := by
  refine span_induction (p := fun g _ => g ∘ ρ R ∈ space ρ f) ?_
    (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
    (fun a _ _ ha => Submodule.smul_mem _ a ha) v.property
  rintro _ ⟨S,rfl⟩
  obtain ⟨T,ht⟩ := hm S R
  rw [Function.comp_assoc,ht]
  exact mem _ _ _

variable [MeasurableSpace X] {μ : Measure X}

theorem Regular.closed_piece (h : Regular ρ f) (hr : ∀ R, Continuous (ρ R))
    (hm : ∀ R S, ∃ T, ρ R ∘ ρ S = ρ T) (hi : ∃ R, ρ R = id)
    (hp : 0 < μ {x | f x = 0}) :
    ∃ K : Set X, IsClosed K ∧ 0 < μ K ∧ K ⊆ {x | f x = 0} ∧
      ∀ R, 0 < μ (K ∩ (ρ R ⁻¹' K)) → MapsTo (ρ R) K K := by
  let W := space ρ f
  let _ : FiniteDimensional ℝ W := (fg_iff_finiteDimensional _).mp h.fg
  let P := fun s : Set X => 0 < μ s ∧ s ⊆ {x | f x = 0}
  obtain ⟨s,⟨hs,hsub⟩,hmax⟩ := exists_maximalFor_of_wellFoundedGT P (vanish W)
    ⟨_,hp,Subset.rfl⟩
  let K := locus W s
  have hsk : s ⊆ K := fun x hx _ hu => hu x hx
  have hk : IsClosed K := by
    simp only [K,locus,ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_eq (h.cont_mem hr u) continuous_const
  have hf : f ∈ W := by
    obtain ⟨R,hR⟩ := hi
    simpa [hR] using mem ρ f R
  have hK : K ⊆ {x | f x = 0} := fun _ hx => hx ⟨f,hf⟩ (fun _ h' => hsub h')
  refine ⟨K,hk,hs.trans_le (measure_mono hsk),hK,fun R hR x hx u hu => ?_⟩
  have he : vanish W (K ∩ (ρ R ⁻¹' K)) ≤ vanish W s :=
    hmax ⟨hR,inter_subset_left.trans hK⟩ (fun v hv _ h' => h'.1 v hv)
  exact hx ⟨_,h.precomp hm u R⟩ (he (fun _ h' => h'.2 u hu))

end Quantitative.Orbit
#print axioms Quantitative.Orbit.Regular.closed_piece

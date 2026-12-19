import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Quantitative.Central.Kernel

theorem interval_derivative {a b : ℝ} {w : ℂ} {F D : ℂ → ℝ → ℂ}
    (h₁ : ∀ t ∈ uIcc a b, ∀ᶠ p : ℂ × ℝ in 𝓝 (w,t),
      HasDerivAt (fun z => F z p.2) (D p.1 p.2) p.1 ∧ ContinuousAt (F p.1) p.2)
    (h₂ : ∀ t ∈ uIcc a b, ContinuousAt (Function.uncurry D) (w,t)) :
    HasDerivAt (fun z => ∫ t in a..b, F z t) (∫ t in a..b, D w t) w := by
  have hc : ContinuousOn (D w) (uIcc a b) := fun t ht =>
    ((h₂ t ht).comp (f := fun x => (w,x)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hb⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have he : ∀ᶠ z in 𝓝 w, ∀ t ∈ uIcc a b,
      (HasDerivAt (fun x => F x t) (D z t) z ∧ ContinuousAt (F z) t) ∧ ‖D z t‖ < C+1 := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    exact (h₁ t ht).and ((h₂ t ht).norm.eventually (gt_mem_nhds
      ((hb t ht).trans_lt (lt_add_one C))))
  obtain ⟨s,hs,hw⟩ := eventually_iff_exists_mem.mp he
  have hf (x : ℂ) (hx : x ∈ s) : ContinuousOn (F x) (uIcc a b) := fun t ht =>
    (hw x hx t ht).1.2.continuousWithinAt
  have hg (x : ℂ) (hx : x ∈ s) :
      AEStronglyMeasurable (F x) (volume.restrict (uIoc a b)) :=
    ((hf x hx).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C+1) hs
    (mem_of_superset hs hg) (hf w (mem_of_mem_nhds hs)).intervalIntegrable
    ((hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (.of_forall fun t ht z hz => (hw z hz t (uIoc_subset_uIcc ht)).2.le)
    intervalIntegrable_const
    (.of_forall fun t ht z hz => (hw z hz t (uIoc_subset_uIcc ht)).1.1)).2

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.interval_derivative

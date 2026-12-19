import StrongOrbitOverlap
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Real Set Submodule Filter Topology MeasureTheory Quantitative.Code
namespace Quantitative.Orbit

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]

/-- A nonzero continuous function whose rotations span a finite-dimensional
space is nonzero almost everywhere on the connected sphere. -/
theorem Regular.ae_ne_zero (hd : 1 < Module.rank ℝ V) {f : UnitSphere V → ℝ}
    (h : Regular onSphere f) (hn : ∃ x, f x ≠ 0) : ∀ᵐ x ∂probability V, f x ≠ 0 := by
  let : PreconnectedSpace (UnitSphere V) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hd 0 1)
  rw [ae_iff]
  simp only [not_not]
  by_contra hp
  obtain ⟨K,hk,hp',hsub,hs⟩ := h.closed_piece
    (fun R => (sphereMap R).continuous) (fun R S => ⟨S.trans R,rfl⟩)
    ⟨LinearIsometryEquiv.refl ℝ V,rfl⟩ (pos_iff_ne_zero.mpr hp)
  have he := IsClopen.eq_univ ⟨hk,overlap_open hk hp' hs⟩ (nonempty_of_measure_ne_zero hp'.ne')
  obtain ⟨x,hx⟩ := hn
  exact hx (hsub (he.symm ▸ mem_univ x))

end Quantitative.Orbit
#print axioms Quantitative.Orbit.Regular.ae_ne_zero

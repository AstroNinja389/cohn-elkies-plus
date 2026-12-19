import StrongOrbitInput
import OpenMetric05

noncomputable section
open Real Matrix MeasureTheory Quantitative.Code SpherePacking.Alternative
open MetricCodes.Spherical.HigherHierarchy MetricCodes.Spherical.HigherProjectionInstantiation
namespace Quantitative.Orbit

def point {n : ℕ} (x : S n) : SpherePoint n := ⟨x,norm_eq_of_mem_sphere x⟩

theorem graph_input {m : ℕ} {s γ D : ℝ} (A : IndexedHierarchyGraph (2*m+4))
    (hv : 0 < A.vertexCount) (hd : 0 < A.fibreDimension)
    (hc : ∀ x y, A.graph.correlation x y = inner ℝ x.val y.val)
    (hs : 0 < s) (ht : s < 1) (hg : 0 < γ) (hl : s+γ ≤ A.graph.eigenvalue)
    (hD : 2 * ((∑ i, (A.graph.dimension i : ℝ))/A.fibreDimension) ≤ D) :
    ∃ b, Input (probability (Ambient (2*m+4))) dot b s γ D := by
  let _ : NeZero A.vertexCount := ⟨hv.ne'⟩
  let B := fun x => A.graph.axis (point x)
  let Q := fun x => A.graph.combinedProjection (point x)
  refine input (d := A.fibreDimension) (L := A.graph.eigenvalue)
    A.graph.assembledChannel B Q A.graph.assembledChannel_isometry ?_ ?_
    (fun x => A.graph.assembledChannel_axis_projection (point x)) hs ht hg hl
    (by exact_mod_cast hd) ?_
  · intro x y
    unfold B
    rw [A.graph.axis_inner,hc]
    rfl
  · intro x
    unfold Q
    exact ⟨A.graph.combinedProjection_symmetric _,
      by rw [one_smul,A.graph.combinedProjection_idempotent],
      by rw [one_mul,A.graph.combinedProjection_trace],zero_le_one⟩
  · rw [Fintype.card_fin,A.graph.ambientDimension_eq_sum]
    exact hD

end Quantitative.Orbit
#print axioms Quantitative.Orbit.graph_input

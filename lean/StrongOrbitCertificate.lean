import StrongOrbitPattern

noncomputable section
open Real Finset Filter Topology Quantitative.Angle
open MetricCodes.Spherical.HigherHierarchy
namespace Quantitative.Lambert

theorem graph_grid (h : FixedLevelHierarchyCodeBound) : GridRate := by
  intro P hp s hs hcut
  have hh : 0 < P := by linarith
  have ht := step_pos hh
  have hb : 0 < B (step P) := by
    rw [B_eq hh]
    exact div_pos (mul_pos hh (denominator_bounds hp).1) (by positivity)
  have he : s < 1-B (step P)/A (step P) := by
    rw [cutoffAt,← radius_eq hh] at hcut
    rwa [show 1/(2*(A (step P)/(2*B (step P)))) = B (step P)/A (step P)
      by field_simp [A_pos ht]] at hcut
  rw [← entropy_eq hp]
  apply Code.KernelRate.close
  intro ε hε
  have hu := (expense_limit ht).eventually
    (gt_mem_nhds (show F (step P) < F (step P)+ε by linarith))
  have hl := (gain_limit ht).eventually (lt_mem_nhds he)
  obtain ⟨N,hN,h₁,h₂⟩ := ((eventually_ge_atTop 1).and (hl.and hu)).exists
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨a,b,r,hpatt,hcorr,hc⟩ := realize ht (N+1)
    exact ⟨_,_,le_rfl,hc.trans (le_of_lt h₂),hpatt.realization h hs (hcorr.symm ▸ h₁)⟩

theorem graph_windows (h : FixedLevelHierarchyCodeBound) : WindowEstimates :=
  kernel_windows error_bounds (sphere_rates (graph_grid h))

theorem graph_bound (h : FixedLevelHierarchyCodeBound) :
    ∀ᶠ d : ℕ in atTop, optimum d ≤ (base * exp (-D)) ^ d :=
  (window_certificate (graph_windows h)).1

end Quantitative.Lambert
#print axioms Quantitative.Lambert.graph_windows
#print axioms Quantitative.Lambert.graph_bound

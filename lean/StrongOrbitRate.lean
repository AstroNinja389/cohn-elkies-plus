import StrongOrbitGraph
import StrongCodeLimit

noncomputable section
open Real MeasureTheory Filter Quantitative.Code
open MetricCodes.Spherical.HigherHierarchy
namespace Quantitative.Orbit

theorem graph_rate (h : FixedLevelHierarchyCodeBound) {r : ℕ}
    (a : Fin (r+2) → ℝ) (b : Fin (r+1) → ℝ) (ht : Interlacing a b)
    (hl : 0 < a (Fin.last (r+1))) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hc : s < 2 * Gamma a b) : KernelRate s (Phi a b * log 2) := by
  intro η hη
  have hp : 0 < log 2 := log_pos (by norm_num)
  let R := (Phi a b * log 2 + η)/log 2
  have hR : Phi a b < R := (lt_div_iff₀ hp).mpr (by linarith)
  obtain ⟨A,hA,hA'⟩ := exists_between (lt_min hs' hc)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hA'
  obtain ⟨m,γ,hγ,stable,_,hst,G,hv,hd,he,hgap,heq⟩ := h (hs.trans hA) h₁ a b ht hl h₂ hR
  refine ⟨A,γ,hA,hγ,?_⟩
  have htend : Tendsto (fun u : ℕ => 2*u+4) atTop atTop :=
    tendsto_atTop_mono (fun u => show u ≤ 2*u+4 by omega) tendsto_id
  have hq := eventually_const_mul_rectangularWeylQuotient_lt (m := m) a b ht hl hR
    (show (0:ℝ) < 2 by norm_num)
  filter_upwards [htend.eventually hst,htend.eventually heq,htend.eventually hgap,
    htend.eventually hq] with u hu he' hgap' hq'
  apply graph_input (G _ hu) (hv _ hu) (hd _ hu) (he _ hu) (hs.trans hA) h₁ hγ (hgap' hu).le
  rw [he' hu]
  apply hq'.le.trans
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply le_of_eq
  congr 1
  unfold R dim
  push_cast
  field_simp

end Quantitative.Orbit
#print axioms Quantitative.Orbit.graph_rate

import StrongZEdges
import StrongBottomSlope
import StrongStripMaximum

noncomputable section
open Real Set Filter Topology Quantitative.Central
namespace Quantitative.Saddle

theorem bottom_deriv (s : ℝ) : (deriv fullZ (line 2 s)).im ≤ 0 := by
  by_cases hn : s = 0
  · rw [hn,line_zero]
    exact (dz_bound (by norm_num : (2:ℝ) ∈ Icc 0 2)).trans (by norm_num)
  obtain ⟨a,ha,hd⟩ := bottom_ratio hn
  have he := (line_minus_im (s := s) (y := 2) (by norm_num)).unique
    (hd.congr_of_eventuallyEq ((eventually_ne_nhds hn).mono fun _ ht => bottom_im ht))
  linarith

theorem at_depth {y : ℝ} {w : ℂ} (hw : w.im = -y) : line y w.re = w := by
  apply Complex.ext
  · simp [line_eq,axis]
  simp [line_eq,axis_im,hw]

theorem imag_nonpos {z : ℂ} (hz : z ∈ wall) : (deriv fullZ z).im ≤ 0 := by
  have h₀ (w : ℂ) (hw : w.im = 0) : (deriv fullZ w).im ≤ 0 := by
    simpa only [at_depth (y := 0) (by simpa using hw : w.im = -(0:ℝ))] using top_deriv w.re
  have h₂ (w : ℂ) (hw : w.im = -2) : (deriv fullZ w).im ≤ 0 := by
    simpa only [at_depth hw] using bottom_deriv w.re
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε he
  let L := max 4 (max |z.re| (12/ε))
  have hl : 4 ≤ L := le_max_left _ _
  have hx : |z.re| ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have ht : 12/ε ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine panel_max hl ?_ h₀ h₂ (show z ∈ panel L from ⟨abs_le.mp hx,hz⟩)
  rw [div_le_iff₀ (by nlinarith : 0 < L^2)]
  rw [div_le_iff₀ he] at ht
  exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith) he.le])

end Quantitative.Saddle
#print axioms Quantitative.Saddle.imag_nonpos

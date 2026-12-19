import StrongStripVariation
import StrongCurve

noncomputable section
open Real Set
open scoped Complex
namespace Quantitative.Central

theorem upper_H {w : ℂ} (hw : w ∈ upper) (hs : 1 ≤ |w.re|) :
    (H w).re ≤ 7 := by
  have he := up_variation hw hs (f := H)
    (fun _ hz => (H_deriv (upper_mem hz)).differentiableAt)
    (fun _ hz => H_far (upper_small hz))
  rw [H_line] at he
  linarith only [he,log_le_sub_one_of_pos (curve_pos w.re),(curve_re_bounds w.re).1,pi_lt_d2]

theorem upper_G {w : ℂ} (hw : w ∈ upper) (hs : 1 ≤ |w.re|) :
    (G w).re ≤ 3 := by
  have he := up_variation hw hs (f := G)
    (fun _ hz => (G_deriv (upper_mem hz)).differentiableAt)
    (fun _ hz => G_far hz)
  have hl : (G w.re).re ≤ 0 := by
    rw [G,Complex.sub_re,H_line,Z_line,Complex.log_re,sub_nonpos]
    exact log_le_log (curve_pos _) (Complex.re_le_norm _)
  linarith only [he,hl]

@[simp] theorem dual_re (w : ℂ) : (dual w).re = -w.re := by simp [dual]

theorem full_H_far {w : ℂ} (hw : w ∈ wall) (hs : 1 ≤ |w.re|) :
    (fullH w).re ≤ 7 := by
  rcases le_total (-1) w.im with hy | hy
  · rw [(upper_eq (upper_strip hw hy)).2]
    exact upper_H ⟨hy,hw.2⟩ hs
  rw [(lower_eq (lower_strip hw hy)).2]
  have hu : dual w ∈ upper := by
    change -1 ≤ (dual w).im ∧ (dual w).im ≤ 0
    rw [dual_im]
    constructor <;> linarith [hw.1]
  exact (upper_G hu (by simpa only [dual_re,abs_neg] using hs)).trans (by norm_num)

theorem H_bounded : ∃ K : ℝ, ∀ w ∈ wall, (fullH w).re ≤ K := by
  let S : Set ℂ := Icc (-1) 1 ×ℂ Icc (-2) 0
  have hc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hd : ContinuousOn fullH S := fun _ hz =>
    (full_diff (show _ ∈ wall from hz.2)).2.1.continuousAt.continuousWithinAt
  have hn : S.Nonempty := ⟨0,by norm_num [S,Complex.mem_reProdIm]⟩
  obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn hn (Complex.continuous_re.comp_continuousOn hd)
  refine ⟨max 7 (fullH z).re,?_⟩
  intro w hw
  rcases le_total 1 |w.re| with hs | hs
  · exact (full_H_far hw hs).trans (le_max_left _ _)
  exact (hz (show w ∈ S from ⟨abs_le.mp hs,hw⟩)).trans (le_max_right _ _)

end Quantitative.Central
#print axioms Quantitative.Central.H_bounded

import StrongKernelIntegral
import StrongKernelDistances
import StrongPanel

noncomputable section
open Real Set
namespace Quantitative.Central.Kernel

theorem k_left {z : ℂ} (h : admissible z) (hy : z.im ≤ 0) (hx : 0.345 ≤ |z.re|) :
    (k z).re ≤ 2.619*(-z.im) := k_slope h hy (left_gap hx) (by norm_num) (by norm_num)

theorem k_right {z : ℂ} (h : admissible z) (hy : z.im ≤ 0) (hx : 0.645 ≤ |z.re|) :
    (k z).re ≤ 0.715*(-z.im) := k_slope h hy (right_gap hx) (by norm_num) (by norm_num)

theorem k_far {z : ℂ} (h : admissible z) (hy : z.im ≤ 0) (hx : 8 ≤ |z.re|) :
    (k z).re ≤ 0.00025*(-z.im) := k_slope h hy (reflected_gap hx) (by norm_num) (by norm_num)

theorem panel_wall {w : ℂ} (hw : w ∈ Rectangle.panel) : w ∈ wall :=
  ⟨by linarith [hw.2.1],hw.2.2⟩

theorem shifted_nonpos {w : ℂ} (hw : w ∈ wall) (t : ℝ) : (shift w t).im ≤ 0 := by
  rw [shift_im]
  linarith [hw.2,τ_pos]

theorem far_distance {w : ℂ} (hw : w ∈ Rectangle.panel) {t : ℝ} (ht : t ∈ Icc a b) :
    8 ≤ |(shift w (-t)).re| := by
  rw [shift_re]
  refine le_trans ?_ (le_abs_self _)
  have hh : 4.645 ≤ t := ht.1
  linarith [hw.1.1]

theorem U_left (w : ℂ) (hw : w ∈ Rectangle.panel) (hx : w.re = 4.3) :
    1e6*(U w).re ≤ 255*(-w.im)+1e-40 := by
  have hh := panel_wall hw
  have hu : (U w).re ≤ mass*(2.61925*(-(w.im-τ))) := by
    apply U_le (regular_wall hh)
    intro t ht
    obtain ⟨h₁,h₂⟩ := regular_wall hh t ht
    have hg : 0.345 ≤ |(shift w t).re| := by
      rw [shift_re,hx]
      exact le_trans (by linarith [show 4.645 ≤ t from ht.1]) (neg_le_abs _)
    have hl := k_left h₁ (shifted_nonpos hh t) hg
    have hr := k_far h₂ (shifted_nonpos hh (-t)) (far_distance hw ht)
    rw [shift_im] at hl hr
    rw [both,Complex.add_re]
    linarith
  unfold mass τ at hu
  linarith only [hu,hh.2]

theorem U_right (w : ℂ) (hw : w ∈ Rectangle.panel) (hx : w.re = 5.3) :
    1e6*(U w).re ≤ 74*(-w.im)+1e-40 := by
  have hh := panel_wall hw
  have hu : (U w).re ≤ mass*(0.71525*(-(w.im-τ))) := by
    apply U_le (regular_wall hh)
    intro t ht
    obtain ⟨h₁,h₂⟩ := regular_wall hh t ht
    have hg : 0.645 ≤ |(shift w t).re| := by
      rw [shift_re,hx]
      exact le_trans (by linarith [show t ≤ 4.655 from ht.2]) (le_abs_self _)
    have hl := k_right h₁ (shifted_nonpos hh t) hg
    have hr := k_far h₂ (shifted_nonpos hh (-t)) (far_distance hw ht)
    rw [shift_im] at hl hr
    rw [both,Complex.add_re]
    linarith
  unfold mass τ at hu
  linarith only [hu,hh.2]

theorem U_outer (s : ℝ) (hx : |s| ≤ 4.3 ∨ 5.3 ≤ |s|) : (U s).re ≤ 1e-24 := by
  have hh : (s:ℂ) ∈ wall := by norm_num [wall]
  refine le_trans (U_le (C := 2*2.619*τ) (regular_wall hh) ?_) (by norm_num [τ,mass])
  intro t ht
  have hl : 4.645 ≤ t := ht.1
  have hu : t ≤ 4.655 := ht.2
  have hg (x : ℝ) (he : x = t ∨ x = -t) : (k (shift s x)).re ≤ 2.619*τ := by
    have hd : admissible (shift s x) := by
      rcases he with rfl | rfl
      · exact (regular_wall hh _ ht).1
      exact (regular_wall hh _ ht).2
    have hv : 0.345 ≤ |(shift s x).re| := by
      rw [shift_re,Complex.ofReal_re,le_abs]
      rcases hx with h | h
      · rcases abs_le.mp h with ⟨h₁,h₂⟩
        rcases he with rfl | rfl <;> first | (left; linarith) | (right; linarith)
      rcases le_abs.mp h with h | h <;> rcases he with rfl | rfl <;>
        first | (left; linarith) | (right; linarith)
    simpa only [shift_im,Complex.ofReal_im,zero_sub,neg_neg] using
      k_left hd (shifted_nonpos hh x) hv
  rw [both,Complex.add_re]
  linarith only [hg t (.inl rfl),hg (-t) (.inr rfl)]

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.U_left
#print axioms Quantitative.Central.Kernel.U_right
#print axioms Quantitative.Central.Kernel.U_outer

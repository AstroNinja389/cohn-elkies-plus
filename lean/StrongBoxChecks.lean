import StrongBoxProduct

noncomputable section
open Real Set Quantitative.Central Quantitative.FourPoint
namespace Quantitative.Rectangle

def checks (s a τ : ℝ) : Prop :=
  let r := 1-1/s^2
  let f := 1/(s^2+1/2)/a
  let Q := GaussianCS.width (alphaAt a r) τ
  let testAt := test s a r (1-part s (1/2)) (Q/τ) (1+f^2)
  a ≤ 0.75 ∧ 0 < τ ∧ 0.75 ≤ widthAt a r ∧ 1.6 ≤ Q ∧ f ≤ 0.14 ∧
    testAt (A s) ∧ testAt (B s)

theorem retained_criterion {w : ℂ} (hw : w ∈ bottom)
    (ht : checks w.re (Z w).re (tau w (Z w))) :
    shiftCost (H w).re (split w (Z w))+cost w (Z w) ≤ 1e-6*(-max (A w.re) (B w.re)) := by
  have hs : w.re ∈ span := hw.1.1
  have hy : (1/2:ℝ) ∈ depths := by norm_num [depths]
  have he := H_estimate hs hy
  rw [show point w.re (1/2) = w by apply Complex.ext <;> norm_num [point,hw.2]] at he
  have ha := Z_pos (box_strip hw.1)
  have hr : 0 < ratio w := by linarith [(ratio_bounds hw.1).1]
  have hq : 1.6 ≤ Q w (Z w) := ht.2.2.2.1
  have hp := div_pos (show 0 < Q w (Z w) by linarith) ht.2.1
  have hh : 0 < 1+(frequency w/(Z w).re)^2 := by positivity
  rw [shift_cost w ha,cost]
  refine (add_le_add (add_le_add he le_rfl) le_rfl).trans (test_log hs ha hr hp hh ?_)
  rcases max_choice (A w.re) (B w.re) with h | h
  · rw [h]; exact ht.2.2.2.2.2.1
  rw [h]; exact ht.2.2.2.2.2.2

theorem curve_of_checks
    (h : ∀ w ∈ bottom, checks w.re (Z w).re (tau w (Z w))) : Curve H Z where
  dH _ hw := (H_deriv (box_strip hw)).differentiableAt
  dZ _ hw := Z_diff (box_strip hw)
  pos _ hw := Z_pos (box_strip hw)
  loss _ hw := box_loss hw
  small w hw := (h w hw).1.trans (by linarith [exp_quarter])
  time w hw := (h w hw).2.1
  width w hw := (h w hw).2.2.1
  large w hw := (h w hw).2.2.2.1
  tail w hw := tail_criterion hw (h w hw).2.2.2.2.1
  retained w hw := retained_criterion hw (h w hw)

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.curve_of_checks

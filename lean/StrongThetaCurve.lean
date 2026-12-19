import StrongDeepCurve
import StrongHolomorphicTheta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
open Real Set Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Rectangle

def wave (p : Cell) (H Z : ℂ → ℂ) (w : ℂ) :=
  Complex.exp (↑(p.dim / 2 : ℝ) * H w) * (p.gaussianSum (Z w) - 1)

def cost (w z : ℂ) :=
  log (Q w z / tau w z)/4 +
    (valueAt z.re (ratio w) + Code.incidenceLoss z.re (ratio w))/2

/-- Scalar inequalities in (22)–(23) and (28). -/
structure Curve (H Z : ℂ → ℂ) : Prop where
  dH : ∀ w ∈ box, DifferentiableAt ℂ H w
  dZ : ∀ w ∈ box, DifferentiableAt ℂ Z w
  pos : ∀ w ∈ box, 0 < (Z w).re
  loss : ∀ w ∈ box, (H w).re - log (Z w).re ≤ (-w.im)^2/(2*w.re^2)
  small : ∀ w ∈ bottom, (Z w).re ≤ exp (-0.25)
  time : ∀ w ∈ bottom, 0 < tau w (Z w)
  width : ∀ w ∈ bottom, 0.75 ≤ widthAt (Z w).re (ratio w)
  large : ∀ w ∈ bottom, 1.6 ≤ Q w (Z w)
  tail : ∀ w ∈ bottom, shiftCost (H w).re (split w (Z w)) - rate (exp (-0.25)) ≤ -0.001
  retained : ∀ w ∈ bottom, shiftCost (H w).re (split w (Z w)) + cost w (Z w) ≤
    1e-6 * (-max (A w.re) (B w.re))

variable {H Z : ℂ → ℂ}

theorem Curve.interval (h : Curve H Z) :
    ∃ l b : ℝ, 0 < l ∧ 0 < b ∧ ∀ w ∈ box, l ≤ (Z w).re ∧ (Z w).re ≤ b := by
  have hn : box.Nonempty := ⟨4,by norm_num [box,Complex.mem_reProdIm]⟩
  have hc : ContinuousOn (fun w => (Z w).re) box :=
    Complex.continuous_re.comp_continuousOn (fun w hw => (h.dZ w hw).continuousAt.continuousWithinAt)
  obtain ⟨x,hx,hmin⟩ := box_compact.exists_isMinOn hn hc
  obtain ⟨y,hy,hmax⟩ := box_compact.exists_isMaxOn hn hc
  exact ⟨_,_,h.pos x hx,h.pos y hy,fun _ hw => ⟨hmin hw,hmax hw⟩⟩

theorem Curve.adm (h : Curve H Z) :
    ∀ x ∈ params Z '' (bottom ×ˢ Icc (exp (-0.25)) (exp 0.25)), Code.admissible x := by
  rintro _ ⟨⟨w,y⟩,⟨hw,hy⟩,rfl⟩
  have hp := h.pos _ hw.1
  have hy₀ : 0 < y := (exp_pos _).trans_le hy.1
  have hr := ratio_bounds hw.1
  refine ⟨?_,h.width w hw,hr.1,hr.2,?_⟩
  · change 0 < π*y/(4*(Z w).re)
    positivity
  · change 2 ≤ 4*Q w (Z w)/π
    rw [le_div_iff₀ pi_pos]
    linarith [pi_lt_d2,h.large _ hw]

theorem tail_order : rate (exp (-0.25)) ≤ rate (exp 0.25) := by
  unfold rate
  rw [log_exp,log_exp]
  have h := Real.self_le_sinh_iff.mpr (show (0:ℝ) ≤ 0.25 by norm_num)
  rw [Real.sinh_eq] at h
  linarith

theorem wave_abs (p : Cell) (H Z : ℂ → ℂ) (w : ℂ) :
    ‖wave p H Z w‖ = exp ((p.dim/2:ℝ)*(H w).re)*‖p.gaussianSum (Z w)-1‖ := by
  rw [wave,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]

theorem Curve.diff (h : Curve H Z) (p : Cell) :
    DifferentiableOn ℂ (wave p H Z) box := by
  intro w hw
  exact ((((differentiableAt_const _).mul (h.dH w hw)).cexp).mul
    (((p.gaussian_diff (h.pos w hw)).comp w (h.dZ w hw)).sub_const 1)).differentiableWithinAt

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.Curve.adm
#print axioms Quantitative.Rectangle.Curve.diff

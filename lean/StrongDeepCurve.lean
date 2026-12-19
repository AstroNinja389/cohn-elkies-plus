import StrongCancellation
import StrongDeformation

/-! Compact family of spherical parameters along the lower edge.
All constants here are independent of dimension and packing. -/
noncomputable section
open Real Set Quantitative.FourPoint
open scoped Complex
namespace Quantitative.Rectangle

def bottom := {w ∈ box | w.im = -1/2}
def ratio (w : ℂ) := 1-1/w.re^2
def frequency (w : ℂ) := 1/(w.re^2+1/2)
def tau (w z : ℂ) := -z.im-frequency w
def split (w z : ℂ) : ℂ := ↑z.re - Complex.I*frequency w
def Q (w z : ℂ) := GaussianCS.width (alphaAt z.re (ratio w)) (tau w z)
def params (Z : ℂ → ℂ) (v : ℂ × ℝ) :=
  Code.parametersAt (Z v.1).re (ratio v.1) (Q v.1 (Z v.1)) v.2

theorem box_compact : IsCompact box :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem bottom_compact : IsCompact bottom :=
  box_compact.inter_right (isClosed_eq Complex.continuous_im continuous_const)

theorem ratio_bounds {w : ℂ} (hw : w ∈ box) :
    0.92 ≤ ratio w ∧ ratio w ≤ 1 := by
  have hp : 3.64 ≤ w.re := hw.1.1
  have h : 0 < w.re := by linarith
  unfold ratio
  refine ⟨le_sub_comm.mp ?_,sub_le_self _ (by positivity)⟩
  rw [div_le_iff₀ (by positivity : 0 < w.re^2)]
  nlinarith

theorem alpha_pos {w z : ℂ} (hw : w ∈ box) (hz : 0 < z.re) :
    0 < alphaAt z.re (ratio w) := by
  have h := (ratio_bounds hw).1
  have h₀ : 0 < ratio w := by linarith
  have h₁ : 0 < 2*ratio w - 1 := by linarith
  unfold alphaAt
  positivity

theorem split_identity (w z : ℂ) : split w z - Complex.I*tau w z = z := by
  apply Complex.ext <;> simp [split,tau]
  ring

@[simp] theorem split_re (w z : ℂ) : (split w z).re = z.re := by
  simp [split]

theorem params_compact {Z : ℂ → ℂ} (hZ : ∀ w ∈ box, DifferentiableAt ℂ Z w)
    (hz : ∀ w ∈ box, 0 < (Z w).re) (a b : ℝ) :
    IsCompact (params Z '' (bottom ×ˢ Icc a b)) := by
  apply (bottom_compact.prod isCompact_Icc).image_of_continuousOn
  intro v hv
  have hw : v.1 ∈ box := hv.1.1
  have h₀ : 0 < v.1.re := by linarith [hw.1.1]
  have h₁ := hz _ hw
  have h₂ : 0 < ratio v.1 := by linarith [(ratio_bounds hw).1]
  have h₃ := alpha_pos hw h₁
  apply ContinuousAt.continuousWithinAt
  have hc : ContinuousAt (fun v : ℂ × ℝ => Z v.1) v :=
    (hZ _ hw).continuousAt.comp continuousAt_fst
  have hx : ContinuousAt (fun v : ℂ × ℝ => (Z v.1).re) v :=
    Complex.continuous_re.continuousAt.comp hc
  have hy : ContinuousAt (fun v : ℂ × ℝ => (Z v.1).im) v :=
    Complex.continuous_im.continuousAt.comp hc
  have hr : ContinuousAt (fun v : ℂ × ℝ => ratio v.1) v := by
    unfold ratio
    fun_prop (disch := positivity)
  have ha : ContinuousAt (fun v : ℂ × ℝ => alphaAt (Z v.1).re (ratio v.1))
      v := by
    unfold alphaAt
    fun_prop (disch := positivity)
  unfold params Code.parametersAt widthAt Q GaussianCS.width tau frequency
  fun_prop (disch := positivity)

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.params_compact

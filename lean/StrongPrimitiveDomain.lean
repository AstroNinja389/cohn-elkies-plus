import Mathlib.Analysis.Complex.HasPrimitives

/-! Domains allowing integration first along the imaginary axis and
then horizontally. They may have slits along exterior horizontal rays. -/
noncomputable section
open Real MeasureTheory Set Metric
open Complex (I)
namespace Quantitative.Path

def xy (x y : ℝ) : ℂ := ↑x+↑y*I
@[simp] theorem xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] theorem xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]
@[simp] theorem xy_self (w : ℂ) : xy w.re w.im = w := Complex.re_add_im w

structure Domain (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  horizontal : ∀ z ∈ U, ∀ x ∈ uIcc 0 z.re, xy x z.im ∈ U
  vertical : ∀ z ∈ U, ∀ y ∈ uIcc 0 z.im, xy 0 y ∈ U

theorem between {a b c : ℝ} (hc : c ∈ uIcc a b) : (c-a)^2 ≤ (b-a)^2 := by
  rcases mem_uIcc.mp hc with h | h <;> nlinarith [h.1,h.2]

theorem rectangle_in_ball {z w : ℂ} {r : ℝ} (hw : w ∈ ball z r) :
    Complex.Rectangle z w ⊆ ball z r := by
  intro u hu
  change dist u z < r
  refine lt_of_le_of_lt ?_ (mem_ball.mp hw)
  rw [Complex.dist_eq_re_im,Complex.dist_eq_re_im]
  exact sqrt_le_sqrt (add_le_add (between hu.1) (between hu.2))

variable {U : Set ℂ} {f : ℂ → ℂ} {z w : ℂ}

theorem Domain.axis_rectangle (h : Domain U) (hr : Complex.Rectangle z w ⊆ U) :
    Complex.Rectangle (xy 0 z.im) w ⊆ U := by
  intro u hu
  have hx : u.re ∈ uIcc 0 w.re := by simpa using hu.1
  have hy : u.im ∈ uIcc z.im w.im := by simpa using hu.2
  have hb : xy w.re u.im ∈ U := hr (by
    simp only [Complex.Rectangle,Complex.mem_reProdIm,xy_re,xy_im]
    exact ⟨right_mem_uIcc,hy⟩)
  simpa using h.horizontal _ hb _ (show u.re ∈ uIcc 0 (xy w.re u.im).re by simpa)

theorem horizontal_integrable (hf : ContinuousOn f U) {a b y : ℝ}
    (h : ∀ x ∈ uIcc a b, xy x y ∈ U) :
    IntervalIntegrable (fun x => f (xy x y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (show ContinuousOn (fun x => xy x y) _ by unfold xy; fun_prop) h

theorem vertical_integrable (hf : ContinuousOn f U) {a b x : ℝ}
    (h : ∀ y ∈ uIcc a b, xy x y ∈ U) :
    IntervalIntegrable (fun y => f (xy x y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (show ContinuousOn (fun y => xy x y) _ by unfold xy; fun_prop) h

end Quantitative.Path
#print axioms Quantitative.Path.Domain.axis_rectangle
#print axioms Quantitative.Path.rectangle_in_ball

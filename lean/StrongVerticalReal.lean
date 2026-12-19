import StrongAxisSlope

/-! A function real on the vertical segment has purely imaginary
first derivative and real second derivative there, including its ends. -/
noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

structure Vertical (f : ℂ → ℂ) : Prop where
  analytic : ∀ w ∈ wall, AnalyticAt ℂ f w
  real : ∀ y ∈ Icc (0:ℝ) 2, (f (axis y)).im = 0

variable {f : ℂ → ℂ} {y : ℝ}

theorem flat_axis {g : ℝ → ℝ} {a : ℝ} (hy : y ∈ Icc (0:ℝ) 2)
    (h : HasDerivAt g a y) (hz : ∀ x ∈ Icc (0:ℝ) 2, g x = 0) : a = 0 := by
  have hu := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 2) y hy
  have he := (h.hasDerivWithinAt (s := Icc 0 2)).congr (f₁ := fun _ => 0)
    (fun x hx => (hz x hx).symm) (hz y hy).symm
  exact (he.derivWithin hu).symm.trans ((hasDerivAt_const y (0:ℝ)).hasDerivWithinAt.derivWithin hu)

theorem Vertical.first (h : Vertical f) (hy : y ∈ Icc (0:ℝ) 2) :
    (deriv f (axis y)).re = 0 := by
  have ht := axis_diff (((h.analytic _ (axis_wall hy)).differentiableAt.hasDerivAt).const_mul I)
  rw [Complex.I_mul_im] at ht
  apply flat_axis hy ht
  intro x hx
  rw [Complex.I_mul_re,h.real x hx,neg_zero]

theorem Vertical.second (h : Vertical f) (hy : y ∈ Icc (0:ℝ) 2) :
    (deriv (deriv f) (axis y)).im = 0 :=
  flat_axis hy (axis_diff (h.analytic _ (axis_wall hy)).deriv.differentiableAt.hasDerivAt)
    (fun _ hx => h.first hx)

theorem Vertical.add {g : ℂ → ℂ} (h : Vertical f) (hg : Vertical g) :
    Vertical (f+g) := by
  refine ⟨fun w hw => (h.analytic w hw).add (hg.analytic w hw),?_⟩
  intro y hy
  simp [h.real y hy,hg.real y hy]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.Vertical.first
#print axioms Quantitative.Saddle.Vertical.second

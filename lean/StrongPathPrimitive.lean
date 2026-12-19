import StrongPrimitiveDomain

/-! A primitive on open domains with horizontal sections containing
the imaginary axis and with connected intersection with that axis. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open Complex (I)
namespace Quantitative.Path

def horiz (f : ℂ → ℂ) (y a b : ℝ) := ∫ x in a..b, f (xy x y)
def vert (f : ℂ → ℂ) (x a b : ℝ) := I*(∫ y in a..b, f (xy x y))
def primitive (f : ℂ → ℂ) (z : ℂ) := vert f 0 0 z.im + horiz f z.im 0 z.re

@[simp] theorem primitive_zero (f : ℂ → ℂ) : primitive f 0 = 0 := by
  simp [primitive,vert,horiz]

variable {U : Set ℂ} {f : ℂ → ℂ} {z w : ℂ}

theorem Domain.increment (h : Domain U) (hf : DifferentiableOn ℂ f U)
    (hz : z ∈ U) (hr : Complex.Rectangle z w ⊆ U) :
    primitive f w = primitive f z + Complex.wedgeIntegral z w f := by
  have ha := h.axis_rectangle hr
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f (xy 0 z.im) w (hf.mono ha)
  rw [xy_re,xy_im] at hc
  change horiz f z.im 0 w.re - horiz f w.im 0 w.re +
    vert f w.re z.im w.im - vert f 0 z.im w.im = 0 at hc
  have hv : vert f 0 0 z.im + vert f 0 z.im w.im = vert f 0 0 w.im := by
    unfold vert
    rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals
      (vertical_integrable hf.continuousOn (h.vertical z hz))
      (vertical_integrable hf.continuousOn (by
        intro y hy
        apply ha
        simp only [Complex.Rectangle,Complex.mem_reProdIm,xy_re,xy_im]
        exact ⟨left_mem_uIcc,hy⟩))]
  have hh : horiz f z.im 0 z.re + horiz f z.im z.re w.re = horiz f z.im 0 w.re := by
    exact intervalIntegral.integral_add_adjacent_intervals
      (horizontal_integrable hf.continuousOn (h.horizontal z hz))
      (horizontal_integrable hf.continuousOn (by
        intro x hx
        apply hr
        simp only [Complex.Rectangle,Complex.mem_reProdIm,xy_re,xy_im]
        exact ⟨hx,left_mem_uIcc⟩))
  change vert f 0 0 w.im + horiz f w.im 0 w.re =
    (vert f 0 0 z.im + horiz f z.im 0 z.re) +
    (horiz f z.im z.re w.re + vert f w.re z.im w.im)
  linear_combination -hv -hh -hc

theorem Domain.derivative (h : Domain U) (hf : DifferentiableOn ℂ f U)
    (hz : z ∈ U) : HasDerivAt (primitive f) (f z) z := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.isOpen z hz
  have hh := (hf.mono hb).isConservativeOn.hasDerivAt_wedgeIntegral
    (hf.continuousOn.mono hb) (mem_ball_self hr)
  refine (hh.const_add (primitive f z)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact h.increment hf hz ((rectangle_in_ball hw).trans hb)

end Quantitative.Path
#print axioms Quantitative.Path.Domain.increment
#print axioms Quantitative.Path.Domain.derivative

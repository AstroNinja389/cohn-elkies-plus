import StrongVerticalReal

noncomputable section
open Real Set Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def line (y s : ℝ) := Path.xy s (-y)

theorem line_eq (y s : ℝ) : line y s = ↑s+axis y := by
  simp [line,Path.xy,axis,mul_comm]

@[simp] theorem line_zero (y : ℝ) : line y 0 = axis y := by simp [line_eq]

theorem line_wall {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) (s : ℝ) : line y s ∈ wall := by
  change -2 ≤ (line y s).im ∧ (line y s).im ≤ 0
  rw [line_eq,Complex.add_im,Complex.ofReal_im,zero_add,axis_im]
  constructor <;> linarith [hy.1,hy.2]

theorem line_cont (y : ℝ) : Continuous (line y) := by unfold line Path.xy; fun_prop

theorem line_deriv {f : ℂ → ℂ} {y s : ℝ} (h : DifferentiableAt ℂ f (line y s)) :
    HasDerivAt (fun t => f (line y t)) (deriv f (line y s)) s := by
  rw [line_eq] at h
  have he := (h.hasDerivAt.comp (↑s:ℂ) ((hasDerivAt_id' (↑s:ℂ)).add_const (axis y))).comp_ofReal
  simpa only [line_eq,mul_one,Function.comp_apply] using he

theorem box_bound {g : ℂ → ℂ} (h : ∀ w ∈ wall, ContinuousAt g w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Icc (0:ℝ) 2, ∀ s : ℝ, |s| ≤ 1 → ‖g (line y s)‖ ≤ B := by
  let L (x : ℝ × ℝ) := line x.1 x.2
  have hc : Continuous L := by unfold L line Path.xy; fun_prop
  have hd : ContinuousOn (g ∘ L) (Icc 0 2 ×ˢ Icc (-1) 1) :=
    fun x hx => ((h _ (line_wall hx.1 x.2)).comp (f := L) (x := x)
      hc.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  exact ⟨max B 0,le_max_right _ _,fun y hy s hs =>
    (hB (y,s) ⟨hy,abs_le.mp hs⟩).trans (le_max_left _ _)⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.line_deriv
#print axioms Quantitative.Saddle.box_bound

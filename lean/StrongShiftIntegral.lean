import StrongDeformation
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Integrated maximum bound after the contour shift. -/
noncomputable section
open Real Set
open Complex (I)
open scoped Complex
namespace Quantitative.Rectangle

def panel : Set ℂ := Icc 4.3 5.3 ×ℂ Icc (-1/2) 0

def detour : Set ℂ := {z ∈ panel | z.re = 4.3 ∨ z.re = 5.3 ∨ z.im = -1/2}

theorem panel_sub : panel ⊆ box := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩

theorem shift (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f panel) :
    (∫ x : ℝ in 4.3..5.3, f x) =
      (∫ x : ℝ in 4.3..5.3, f (↑x+↑(-1/2:ℝ)*I)) +
      I*(∫ y : ℝ in (-1/2)..0, f (↑(5.3:ℝ)+↑y*I)) -
      I*(∫ y : ℝ in (-1/2)..0, f (↑(4.3:ℝ)+↑y*I)) := by
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f ⟨4.3,-1/2⟩ ⟨5.3,0⟩ (by
      simp only [uIcc_of_le (by norm_num : (4.3:ℝ) ≤ 5.3),
        uIcc_of_le (by norm_num : (-1/2:ℝ) ≤ 0)]
      exact hf)
  simp only [Complex.ofReal_zero,zero_mul,add_zero,smul_eq_mul] at hc
  linear_combination -hc

theorem shift_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f panel) {C : ℝ}
    (hc : ∀ z ∈ detour, ‖f z‖ ≤ C) :
    ‖∫ x : ℝ in 4.3..5.3, f x‖ ≤ 2*C := by
  have hv (s : ℝ) (hs : s = 4.3 ∨ s = 5.3) :
      ‖I*(∫ y : ℝ in (-1/2)..0, f (↑s+↑y*I))‖ ≤ C/2 := by
    rw [norm_mul,Complex.norm_I,one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq
      (by norm_num; ring)
    intro y hy
    rw [uIoc_of_le (by norm_num : (-1/2:ℝ) ≤ 0)] at hy
    apply hc
    simp only [detour,mem_ofPred_eq,panel,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    rcases hs with rfl | rfl <;> norm_num [hy.2] <;> linarith [hy.1]
  have hb : ‖∫ x : ℝ in 4.3..5.3, f (↑x+↑(-1/2:ℝ)*I)‖ ≤ C := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq
      (by norm_num)
    intro x hx
    rw [uIoc_of_le (by norm_num : (4.3:ℝ) ≤ 5.3)] at hx
    apply hc
    simp only [detour,mem_ofPred_eq,panel,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    exact ⟨⟨⟨hx.1.le,hx.2⟩,le_rfl,by norm_num⟩,Or.inr (Or.inr trivial)⟩
  rw [shift f hf]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hb,hv 4.3 (.inl rfl),hv 5.3 (.inr rfl)]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.shift
#print axioms Quantitative.Rectangle.shift_bound

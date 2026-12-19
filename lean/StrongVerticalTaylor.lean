import StrongTaylorLine
import StrongVerticalBox

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

structure TaylorBounds (f : ℂ → ℂ) (A B : ℝ) : Prop where
  pos : 0 ≤ A
  nonneg : 0 ≤ B
  real : ∀ y ∈ Icc (0:ℝ) 2, ∀ s : ℝ, |s| ≤ 1 →
    |(f (line y s)).re-(f (axis y)).re| ≤ A*s^2
  imag : ∀ y ∈ Icc (0:ℝ) 2, ∀ s : ℝ, |s| ≤ 1 →
    |(f (line y s)).im-s*(deriv f (axis y)).im| ≤ B*|s|^3

theorem Vertical.taylor {f : ℂ → ℂ} (h : Vertical f) : ∃ A B, TaylorBounds f A B := by
  obtain ⟨A,hA,h₂⟩ := box_bound (g := deriv (deriv f))
    (fun w hw => (h.analytic w hw).deriv.deriv.continuousAt)
  obtain ⟨B,hB,h₃⟩ := box_bound (g := deriv (deriv (deriv f)))
    (fun w hw => (h.analytic w hw).deriv.deriv.deriv.continuousAt)
  refine ⟨A,B,hA,hB,?_,?_⟩
  · intro y hy s hs
    have hh := quadratic_error (s := s) hA
      (fun t _ => line_deriv (h.analytic _ (line_wall hy t)).differentiableAt)
      (fun t _ => line_deriv (h.analytic _ (line_wall hy t)).deriv.differentiableAt)
      (fun t ht => h₂ y hy t (ht.trans hs))
    have ht := (Complex.abs_re_le_norm _).trans hh
    rwa [line_zero,Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul,
      h.first hy,mul_zero,sub_zero,sq_abs] at ht
  intro y hy s hs
  have hh := cubic_error (s := s) hB
    (fun t _ => line_deriv (h.analytic _ (line_wall hy t)).differentiableAt)
    (fun t _ => line_deriv (h.analytic _ (line_wall hy t)).deriv.differentiableAt)
    (fun t _ => line_deriv (h.analytic _ (line_wall hy t)).deriv.deriv.differentiableAt)
    (fun t ht => h₃ y hy t (ht.trans hs))
  have ht := (Complex.abs_im_le_norm _).trans hh
  rw [line_zero,Complex.sub_im,Complex.sub_im,Complex.sub_im,Complex.im_ofReal_mul,
    h.real y hy,sub_zero,show (s:ℂ)^2/2 = ↑(s^2/2:ℝ) by push_cast; rfl,
    Complex.im_ofReal_mul,h.second hy,mul_zero,sub_zero] at ht
  exact ht

end Quantitative.Saddle
#print axioms Quantitative.Saddle.Vertical.taylor

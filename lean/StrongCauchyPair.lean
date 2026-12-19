import Mathlib.Analysis.Complex.Liouville
import StrongMainReduction

noncomputable section
open Real Set Metric Quantitative.Central
namespace Quantitative.Saddle

structure DiskEstimate (f : ℂ → ℂ) (z : ℂ) (r B : ℝ) : Prop where
  pos : 0 < r
  diff : ∀ w : ℂ, ‖w-z‖ ≤ r → DifferentiableAt ℂ f w
  norm : ∀ w : ℂ, ‖w-z‖ ≤ r → ‖f w‖ ≤ B

variable {f : ℂ → ℂ} {z : ℂ} {r B : ℝ}

theorem DiskEstimate.closed (h : DiskEstimate f z r B) : DiffContOnCl ℂ f (ball z r) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball z h.pos.ne']
  intro w hw
  exact (h.diff w (by rwa [← dist_eq_norm])).differentiableWithinAt

theorem DiskEstimate.edge (h : DiskEstimate f z r B) (w : ℂ) (hw : w ∈ sphere z r) :
    ‖f w‖ ≤ B := h.norm w (by rw [← dist_eq_norm]; exact le_of_eq hw)

theorem DiskEstimate.first (h : DiskEstimate f z r B) : ‖deriv f z‖ ≤ B/r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h.pos h.closed h.edge

theorem DiskEstimate.second (h : DiskEstimate f z r B) : ‖deriv (deriv f) z‖ ≤ 2*B/r^2 := by
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 h.pos h.closed h.edge
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hh
  norm_num [Nat.factorial] at hh
  exact hh

theorem variation {y s C : ℝ} (hf : Vertical f) (hy : y ∈ Icc (0:ℝ) 2)
    (hc : 0 ≤ C) (h : ∀ t, |t| ≤ |s| → ‖deriv (deriv f) (line y t)‖ ≤ C) :
    |(f (line y s)).re-(f (axis y)).re| ≤ C*s^2 := by
  have hh := quadratic_error (s := s) hc
    (fun t _ => line_deriv (hf.analytic _ (line_wall hy t)).differentiableAt)
    (fun t _ => line_deriv (hf.analytic _ (line_wall hy t)).deriv.differentiableAt) h
  have ht := (Complex.abs_re_le_norm _).trans hh
  rwa [line_zero,Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul,
    hf.first hy,mul_zero,sub_zero,sq_abs] at ht

end Quantitative.Saddle
#print axioms Quantitative.Saddle.DiskEstimate.second
#print axioms Quantitative.Saddle.variation

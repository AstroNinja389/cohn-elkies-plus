import StrongPeriodic
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
open Real MeasureTheory Filter Finset Topology
namespace Quantitative.Cell
open FourPoint

theorem norm_wave (z : ℂ) (r : ℝ) :
    ‖Complex.exp (-π*z*(r:ℂ)^2)‖ = exp (-π*z.re*r^2) := by
  rw [Complex.norm_exp,← Complex.ofReal_pow,Complex.re_mul_ofReal,
    neg_mul,Complex.neg_re,Complex.re_ofReal_mul,neg_mul]
  ring_nf

variable (p : Cell)

theorem gaussian_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ p.gaussianSum z := by
  let a := z.re/2
  have ha : 0 < a := by unfold a; positivity
  let U := {w : ℂ | a < w.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h₀ : z ∈ U := half_lt_self hz
  have hh (x y : Space p.dim) :
      DifferentiableOn ℂ (fun w : ℂ => ∑' n : Fin p.dim → ℤ,
        Complex.exp (-π * w * (‖x-y-shift p.side n‖ : ℂ)^2)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n w => Complex.exp (-π * w * (‖x-y-shift p.side n‖ : ℂ)^2))
      (p.physical_kernel (z := a) ha x y).summable.norm (fun _ => by fun_prop) hu ?_
    intro i w hw
    rw [norm_wave,norm_wave,Complex.ofReal_re,exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (show a < w.re from hw).le (neg_nonpos.mpr pi_pos.le)
  unfold gaussianSum
  exact ((DifferentiableOn.fun_sum (fun x _ => DifferentiableOn.fun_sum
    (fun y _ => hh x y))).div_const _).differentiableAt (hu.mem_nhds h₀)

theorem kernel_abs (z : ℂ) (x y : Space p.dim) :
    ‖kernel z x y‖ = (kernel z.re x y).re := by
  rw [kernel,kernel,norm_wave]
  have he : Complex.exp (-π * (z.re:ℂ) * (‖x-y‖:ℂ)^2) =
      ↑(exp (-π*z.re*‖x-y‖^2)) := by push_cast; rfl
  rw [he,Complex.ofReal_re]

theorem finite_off {I : Type} [Fintype I] (X : I → Space p.dim) (z : ℂ) :
    ‖finiteTheta X z - (Fintype.card I : ℂ)‖ ≤
      (finiteTheta X z.re).re - Fintype.card I := by
  classical
  have he (w : ℂ) : finiteTheta X w - (Fintype.card I : ℂ) =
      ∑ i, ∑ j ∈ univ.erase i, kernel w (X i) (X j) := by
    simp_rw [sum_erase_eq_sub (mem_univ _)]
    simp [finiteTheta,kernel,sum_sub_distrib]
  rw [he,← Complex.natCast_re,← Complex.sub_re,he,Complex.re_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Complex.re_sum]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => p.kernel_abs _ _ _)

theorem gaussian_off {z : ℂ} (hz : 0 < z.re) (hne : p.sites.Nonempty) :
    ‖p.gaussianSum z - 1‖ ≤ (p.gaussianSum z.re).re - 1 := by
  refine le_of_tendsto_of_tendsto ((p.sample_limit hz).sub_const 1).norm
    ((p.real_limit hz).sub_const 1) (Eventually.of_forall fun m => ?_)
  have hp := p.copies_pos hne m
  have hn : (Fintype.card (p.Copies m) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  dsimp only
  rw [div_sub_one hn,div_sub_one hp.ne',norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (p.finite_off _ z) hp.le

end Quantitative.Cell
#print axioms Quantitative.Cell.gaussian_diff
#print axioms Quantitative.Cell.gaussian_off

import StrongBarrierNumbers
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology

noncomputable section
open Real Set
open scoped ComplexConjugate Complex
namespace Quantitative.Rectangle

def box : Set ℂ := Icc 3.64 6.25 ×ℂ Icc (-1/2) 0

def left (z : ℂ) := Complex.exp (-6.283*(z-3.64))
def right (z : ℂ) := Complex.exp (-6.283*(6.25-z))

def profile (v m : ℝ) (z : ℂ) :=
  (↑(0.637*(v+m)) : ℂ)*Complex.log (1+z) - (↑(v/4) : ℂ)*z

def comparison (z : ℂ) :=
  Complex.I * (profile 3200 0 (right z) - profile 9435 675 (left z))

theorem left_polar (z : ℂ) : left z = polar (exp (-6.283*(z.re-3.64))) (-z.im) := by
  unfold left polar
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (-6.283 : ℂ) * (Complex.re_add_im z).symm

theorem right_polar (z : ℂ) : right z = conj (polar (exp (-6.283*(6.25-z.re))) (-z.im)) := by
  unfold right polar
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_conj]
  congr 1
  simp only [map_add,Complex.conj_ofReal,map_mul,Complex.conj_I]
  push_cast
  linear_combination (6.283 : ℂ) * (Complex.re_add_im z).symm

theorem left_pos {z : ℂ} (hz : z ∈ box) : 0 < (1+left z).re := by
  rw [left_polar]
  exact polar_real (exp_pos _).le (exp_le_one_iff.mpr (by linarith [hz.1.1]))
    (by linarith [hz.2.2]) (by linarith [hz.2.1])

theorem right_pos {z : ℂ} (hz : z ∈ box) :
    0 < (1+polar (exp (-6.283*(6.25-z.re))) (-z.im)).re := by
  exact polar_real (exp_pos _).le (exp_le_one_iff.mpr (by linarith [hz.1.2]))
    (by linarith [hz.2.2]) (by linarith [hz.2.1])

theorem profile_im (v m q y : ℝ) : (profile v m (polar q y)).im = barrier v m q y := by
  rw [profile,Complex.sub_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul,Complex.log_im]
  have hi := polar_im q y
  rw [Complex.add_im,Complex.one_im,zero_add] at hi
  rw [hi]
  rfl

theorem profile_conj (v m : ℝ) {z : ℂ} (hz : 0 < (1+z).re) :
    profile v m (conj z) = conj (profile v m z) := by
  have hh : (1+z).arg < π/2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  unfold profile
  rw [map_sub,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    ← Complex.log_conj _ (by linarith [pi_pos]),map_add,map_one]

theorem comparison_re {z : ℂ} (hz : z ∈ box) :
    (comparison z).re = fromEdges z.re (-z.im) := by
  rw [comparison,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    Complex.sub_im,left_polar,right_polar,profile_conj _ _ (right_pos hz),Complex.conj_im,
    profile_im,profile_im]
  unfold fromEdges
  ring

theorem comparison_diff {z : ℂ} (hz : z ∈ box) : DifferentiableAt ℂ comparison z := by
  have h₁ : 1+left z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (left_pos hz))
  have h₂ : 1+right z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [right_polar,Complex.add_re,Complex.conj_re,← Complex.add_re]
    exact right_pos hz
  have hl := (show DifferentiableAt ℂ (fun w => 1+left w) z by unfold left; fun_prop).clog h₁
  have hr := (show DifferentiableAt ℂ (fun w => 1+right w) z by unfold right; fun_prop).clog h₂
  unfold comparison profile
  have h₃ : DifferentiableAt ℂ left z := by unfold left; fun_prop
  have h₄ : DifferentiableAt ℂ right z := by unfold right; fun_prop
  fun_prop

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.comparison_re
#print axioms Quantitative.Rectangle.comparison_diff

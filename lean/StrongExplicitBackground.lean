import StrongKernelLocal
import StrongKernelWall
import StrongBackground

/-! Construction of the background potential. Averaging the two
reflected tails gives a cosh factor at least one, uniformly in Re w. -/
noncomputable section
open Real Set Filter Topology
open Complex (I)
open scoped ComplexConjugate
namespace Quantitative.Central.Kernel

theorem pair_exp {w : ℂ} (hw : |w.re| < 1) {t : ℝ} (ht : t ∈ Icc a b) :
    2*(1/1500) ≤ exp (-(κ*|(shift w t).re|))+exp (-(κ*|(shift w (-t)).re|)) := by
  have hh : 4.645 ≤ t := ht.1
  obtain ⟨hl,hu⟩ := abs_lt.mp hw
  rw [shift_re,shift_re,abs_of_neg (show w.re-t < 0 by linarith),
    abs_of_pos (show 0 < w.re- -t by linarith),
    show -(κ* -(w.re-t)) = -(κ*t)+κ*w.re by ring,
    show -(κ*(w.re- -t)) = -(κ*t)+ -(κ*w.re) by ring,exp_add,exp_add,← mul_add]
  rw [mul_comm 2]
  have hc := one_le_cosh (κ*w.re)
  rw [Real.cosh_eq] at hc
  exact mul_le_mul (exp_support ht) (by linarith) (by norm_num) (exp_pos _).le

theorem U_close {w : ℂ} (hx : |w.re| < 1) (hy : 0 ≤ w.im) (hu : w.im ≤ τ) :
    (U w).re ≤ 1e-24-(J+β)*w.im := by
  have hv : (U w).re ≤ mass*(2*2.619*τ) := by
    apply U_le (regular_center hx)
    intro t ht
    obtain ⟨h₁,h₂⟩ := regular_center hx t ht
    have hh : 4.645 ≤ t := ht.1
    have hl := k_left h₁ (by rw [shift_im]; linarith)
      (by rw [shift_re]; exact le_trans (by linarith [(abs_lt.mp hx).2]) (neg_le_abs _))
    have hr := k_left h₂ (by rw [shift_im]; linarith)
      (by rw [shift_re]; exact le_trans (by linarith [(abs_lt.mp hx).1]) (le_abs_self _))
    rw [shift_im] at hl hr
    rw [both,Complex.add_re]
    linarith
  unfold mass τ at hv
  unfold τ at hu
  unfold J β
  linarith

theorem U_high {w : ℂ} (hx : |w.re| < 1) (hy : τ ≤ w.im) (hu : w.im ≤ 0.005) :
    (U w).re ≤ 1e-24-(J+β)*w.im := by
  have hv : (U w).re ≤ mass*(-(0.785*(w.im-τ))*(2*(1/1500))) := by
    apply U_le (regular_center hx)
    intro t ht
    obtain ⟨h₁,h₂⟩ := regular_center hx t ht
    have hd (x : ℝ) : 0 ≤ (shift w x).im ∧ (shift w x).im ≤ 0.005 := by
      rw [shift_im]
      constructor <;> linarith [τ_pos]
    have hl := k_negative h₁ (hd _).1 (hd _).2
    have hr := k_negative h₂ (hd _).1 (hd _).2
    rw [shift_im] at hl hr
    rw [both,Complex.add_re]
    refine (add_le_add hl hr).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonpos_left (pair_exp hx ht) (by linarith)
  unfold mass τ at hv
  unfold J β
  linarith only [hv,τ_pos.trans_le hy]

theorem U_local : localUpper U := by
  intro w hw hy
  have hx : |w.re| < 1 := ((Complex.abs_re_le_norm w).trans hw).trans_lt (by norm_num)
  have hu := (le_abs_self _).trans ((Complex.abs_im_le_norm w).trans hw)
  have ht : (U w).re ≤ 1e-24-(J+β)*w.im := by
    rcases le_total w.im τ with h | h
    · exact U_close hx hy h
    exact U_high hx h hu
  rw [Complex.sub_re]
  linarith only [U_origin,ht]

theorem background : Background U where
  stripDiff _ _ hx := (U_deriv (regular_center hx)).differentiableAt
  wallDiff _ hw := (U_deriv (regular_wall hw)).differentiableAt
  reflect s := by simpa using U_reflect s
  origin := U_origin
  localBound := U_local
  bounded := U_bounded
  bottom := U_bottom
  outer := U_outer
  left := U_left
  right := U_right
  base := U_base
  far := U_far

theorem physical_data : ∀ᶠ σ : ℝ in 𝓝[>] 0, PhysicalData (mainP U σ) (scale*R) γ :=
  background.physical

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.U_local
#print axioms Quantitative.Central.Kernel.physical_data

import StrongHolomorphicTheta
import StrongRealTheta

/-! Two comparison principles for periodic theta sums, one before
and one after subtracting the identical pairs. -/
noncomputable section
open Real Filter Finset Quantitative.FourPoint
namespace Quantitative.Cell

variable (p : Cell) {a b : ℝ}

theorem theta_normalized (hne : p.sites.Nonempty) (ha : 0 < a) (hab : a ≤ b) :
    a^(p.dim/2:ℝ)*(p.gaussianSum a).re ≤ b^(p.dim/2:ℝ)*(p.gaussianSum b).re := by
  refine le_of_tendsto_of_tendsto ((p.real_limit ha).const_mul _)
    ((p.real_limit (ha.trans_le hab)).const_mul _) (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [← mul_div_assoc,← mul_div_assoc]
  have hh := theta_order (p.sample m) ha hab
  rw [finrank_euclideanSpace_fin] at hh
  exact div_le_div_of_nonneg_right hh (p.copies_pos hne _).le

theorem finite_gap {I : Type} [Fintype I] (X : I → Space p.dim)
    (hx : ∀ i j, i ≠ j → 2*radius p.dim ≤ dist (X i) (X j)) (hab : a ≤ b) :
    (finiteTheta X b).re - Fintype.card I ≤
      exp (p.dim*((a-b)/π))*((finiteTheta X a).re - Fintype.card I) := by
  classical
  have he (c : ℝ) : (finiteTheta X c).re - Fintype.card I =
      ∑ i, ∑ j ∈ univ.erase i, exp (-π*c*‖X i-X j‖^2) := by
    have hh (i j : I) : (kernel c (X i) (X j)).re = exp (-π*c*‖X i-X j‖^2) := by
      have he := p.kernel_abs (c:ℂ) (X i) (X j)
      rw [Complex.ofReal_re] at he
      rw [← he,kernel,norm_wave,Complex.ofReal_re]
    simp_rw [sum_erase_eq_sub (mem_univ _)]
    simp [finiteTheta,Complex.re_sum,hh,sum_sub_distrib]
  rw [he,he,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← exp_add,exp_le_exp]
  have hs := separation_min X hx p.positive (i,j) (Ne.symm (mem_erase.mp hj).1)
  unfold Code.separationSq at hs
  dsimp only at hs
  rw [le_div_iff₀ (by exact_mod_cast p.positive : 0 < (p.dim:ℝ)),one_mul] at hs
  have ht := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab)
  field_simp
  linarith only [ht]

theorem theta_gap (hne : p.sites.Nonempty) (ha : 0 < a) (hab : a ≤ b) :
    (p.gaussianSum b).re - 1 ≤ exp (p.dim*((a-b)/π))*((p.gaussianSum a).re - 1) := by
  refine le_of_tendsto_of_tendsto ((p.real_limit (ha.trans_le hab)).sub_const 1)
    (((p.real_limit ha).sub_const 1).const_mul _) (Eventually.of_forall fun m => ?_)
  dsimp only
  have hn := p.copies_pos hne m
  rw [div_sub_one hn.ne',div_sub_one hn.ne',← mul_div_assoc]
  exact div_le_div_of_nonneg_right (p.finite_gap _ (p.sample_sep m) hab) hn.le

end Quantitative.Cell
#print axioms Quantitative.Cell.theta_normalized
#print axioms Quantitative.Cell.theta_gap

import StrongLambertAxis

noncomputable section
open Real Function UpperHalfPlane EisensteinSeries ModularForm
open scoped MatrixGroups
namespace Quantitative.Lambert

def u (t : ℝ) := U (exp (-t))

theorem disc_eval (t : ℝ) (ht : 0 < t) :
    discriminant (axis t ht) = ↑(exp (-t+24*u t)) := by
  have hu : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have he := (Complex.hasSum_ofReal.mpr
    ((U_sum (exp_pos (-t)).le hu).hasSum.mul_left (24:ℝ))).cexp
  rw [discriminant_eq_q_prod,exp_add,Complex.ofReal_mul,Complex.ofReal_exp (24*u t)]
  simp only [eta_q,Periodic.qParam,Complex.ofReal_one,div_one,axis_exp]
  congr 1
  unfold u U
  rw [← he.tprod_eq]
  apply tprod_congr
  intro j
  have hp := sub_pos.mpr ((power_le (exp_pos (-t)).le hu j).trans_lt hu)
  simp only [comp_apply,← Complex.ofReal_exp,uTerm,
    show (24:ℝ) = ↑(24:ℕ) by norm_num,exp_natCast_mul,exp_log hp]
  push_cast
  rfl

theorem disc_law (t : ℝ) (ht : 0 < t) :
    exp (-dual t+24*u (dual t)) = exp (-t+24*u t) * (t/(2*π))^12 := by
  have hd := congrFun discriminant_S_invariant (axis t ht)
  rw [SlashInvariantForm.slash_S_apply,← modular_S_smul,axis_invert,
    disc_eval,disc_eval,show (-(12:ℤ)) = -(↑(12:ℕ)) by norm_num,
    zpow_neg,zpow_natCast] at hd
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  have hne : (↑(t/(2*π)):ℂ)^12 ≠ 0 := by
    exact_mod_cast pow_ne_zero 12 (show t/(2*π) ≠ 0 by positivity)
  apply (mul_inv_eq_iff_eq_mul₀ hne).mp
  have hi : (axis t ht : ℂ)^12 = (↑(t/(2*π)):ℂ)^12 := by
    change (↑(t/(2*π))*Complex.I)^12 = _
    rw [mul_pow,show Complex.I^12 = 1 by
      rw [show 12 = 4*3 by decide,pow_mul,Complex.I_pow_four,one_pow],mul_one]
  rwa [hi] at hd

theorem u_modular (t : ℝ) (ht : 0 < t) :
    u t = log (2*π/t)/2 + t/24 - π^2/(6*t) + u (dual t) := by
  have he := congrArg log (disc_law t ht)
  rw [log_exp,log_mul (by positivity) (by positivity),log_exp,log_pow,
    log_div ht.ne' (by positivity)] at he
  rw [log_div (by positivity) ht.ne']
  norm_num [dual] at he ⊢
  linear_combination -1/24 * he

end Quantitative.Lambert
#print axioms Quantitative.Lambert.u_modular

import StrongHyperbolicSeries

noncomputable section
namespace Quantitative.Central

def F (x : ℂ) := if x = 0 then 1 else x*Complex.cosh x/Complex.sinh x
def B (x : ℂ) := (F x)⁻¹

variable {x : ℂ}

theorem numerator_bound (hx : ‖x‖ ≤ 0.004) :
    ‖x*Complex.cosh x-(1+x^2/3)*Complex.sinh x‖ ≤ 0.025*‖x‖^5 := by
  obtain ⟨hs,hc⟩ := hyperbolic_error (show ‖x‖ ≤ 1 by linarith)
  have he : x*Complex.cosh x-(1+x^2/3)*Complex.sinh x =
      x*(Complex.cosh x-1-x^2/2-x^4/24) -
      (1+x^2/3)*(Complex.sinh x-x-x^3/6) - x^5/72 := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
  have hb : ‖1+x^2/3‖ ≤ 1.001 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_pow,Complex.norm_ofNat]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2]
  linarith only [mul_le_mul hx hc (norm_nonneg _) (by norm_num),
    mul_le_mul hb hs (norm_nonneg _) (by norm_num),show 0 ≤ ‖x‖^5 by positivity]

theorem F_error (hx : ‖x‖ ≤ 0.004) :
    ‖F x-1-x^2/3‖ ≤ 0.026*‖x‖^4 := by
  by_cases hn : x = 0
  · simp [hn,F]
  have hp := norm_pos_iff.mpr hn
  have hs := sinh_lower hx
  have hh : 0 < ‖Complex.sinh x‖ := by linarith
  rw [F,ite_eq_right hn,sub_sub,div_sub' (norm_pos_iff.mp hh),norm_div,div_le_iff₀ hh]
  rw [mul_comm (Complex.sinh x) (1+x^2/3)]
  linarith only [numerator_bound hx,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ ‖x‖^4 by positivity),
    show 0 ≤ ‖x‖^5 by positivity]

theorem F_close (hx : ‖x‖ ≤ 0.004) : ‖F x-1‖ ≤ 0.334*‖x‖^2 := by
  have he := norm_sub_norm_le (F x-1) (x^2/3)
  rw [norm_div,norm_pow,Complex.norm_ofNat] at he
  linarith only [he,F_error hx,sq_nonneg ‖x‖,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg ‖x‖)]

theorem F_lower (hx : ‖x‖ ≤ 0.004) : 0.99 ≤ ‖F x‖ := by
  have he := norm_sub_norm_le (1:ℂ) (F x)
  rw [norm_one,norm_sub_rev] at he
  linarith only [he,F_close hx,pow_le_pow_left₀ (norm_nonneg _) hx 2]

theorem B_close (hx : ‖x‖ ≤ 0.004) : ‖B x-1‖ ≤ 0.34*‖x‖^2 := by
  have hp : 0 < ‖F x‖ := by linarith [F_lower hx]
  rw [B,← one_div,div_sub_one (norm_pos_iff.mp hp),norm_div,norm_sub_rev,div_le_iff₀ hp]
  linarith only [F_close hx,sq_nonneg ‖x‖,mul_le_mul_of_nonneg_right (F_lower hx) (sq_nonneg ‖x‖)]

theorem B_error (hx : ‖x‖ ≤ 0.004) :
    ‖B x-1+x^2/3‖ ≤ 0.15*‖x‖^4 := by
  have hf : F x ≠ 0 := norm_pos_iff.mp (by linarith [F_lower hx])
  have he : B x-1+x^2/3 = -(F x-1-x^2/3)-(F x-1)*(B x-1) := by
    unfold B
    field_simp
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_mul]
  linarith only [F_error hx,mul_le_mul (F_close hx) (B_close hx)
    (norm_nonneg _) (by positivity),show 0 ≤ ‖x‖^4 by positivity]

end Quantitative.Central
#print axioms Quantitative.Central.F_error
#print axioms Quantitative.Central.B_error

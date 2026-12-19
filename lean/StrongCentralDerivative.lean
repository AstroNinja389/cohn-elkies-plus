import StrongCentralQuotient

noncomputable section
open Filter Topology
namespace Quantitative.Central

@[simp] theorem B_zero : B 0 = 1 := by simp [B,F]

theorem B_eq {x : ℂ} (hn : x ≠ 0) : B x = Complex.tanh x / x := by
  rw [Complex.tanh_eq_sinh_div_cosh,B,F,ite_eq_right hn,inv_div]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem B_zero_derivative : HasDerivAt B 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_zero_iff_norm_tendsto_zero]
  have hl : Tendsto (fun x : ℂ => 0.34*‖x‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_norm_zero (E := ℂ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))).const_mul (0.34:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  have hh : ∀ᶠ x : ℂ in 𝓝[≠] 0, ‖x‖ ≤ 0.004 :=
    (tendsto_norm_zero.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num)
  filter_upwards [hh,self_mem_nhdsWithin] with x hx hn
  have hp := norm_pos_iff.mpr (show x ≠ 0 from hn)
  rw [slope_def_field,B_zero,sub_zero,norm_div,div_le_iff₀ hp]
  linarith only [B_close hx]

def dB (x : ℂ) := (1-B x)/x - x*(B x)^2

theorem B_derivative {x : ℂ} (hx : ‖x‖ ≤ 0.004) : HasDerivAt B (dB x) x := by
  by_cases hn : x = 0
  · simpa [hn,dB] using B_zero_derivative
  have hc : Complex.cosh x ≠ 0 := norm_pos_iff.mp (by linarith [cosh_lower hx])
  have ht : HasDerivAt Complex.tanh (1 - Complex.tanh x^2) x := by
    have hh := (Complex.hasDerivAt_sinh x).fun_div (Complex.hasDerivAt_cosh x) hc
    simp only [← Complex.tanh_eq_sinh_div_cosh] at hh
    convert hh using 1
    rw [Complex.tanh_eq_sinh_div_cosh]
    field_simp
  have hi := ht.fun_div (hasDerivAt_id' x) hn
  have he : B =ᶠ[𝓝 x] (fun y => Complex.tanh y/y) := by
    filter_upwards [eventually_ne_nhds hn] with y hy using B_eq hy
  rw [he.hasDerivAt_iff]
  convert hi using 1
  rw [dB,B_eq hn]
  field_simp
  ring

theorem B_derivative_error {x : ℂ} (hx : ‖x‖ ≤ 0.004) :
    ‖dB x+2*x/3‖ ≤ 0.84*‖x‖^3 := by
  by_cases hn : x = 0
  · simp [hn,dB]
  have hh : ‖B x+1‖ ≤ 2.01 := by
    rw [show B x+1 = B x-1+2 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith only [B_close hx,pow_le_pow_left₀ (norm_nonneg _) hx 2]
  have he : dB x+2*x/3 = -(B x-1+x^2/3)/x-x*((B x-1)*(B x+1)) := by
    unfold dB
    field_simp
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_neg,norm_mul,norm_mul]
  have ha : ‖B x-1+x^2/3‖/‖x‖ ≤ 0.15*‖x‖^3 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith only [B_error hx]
  linarith only [ha,mul_le_mul_of_nonneg_left (mul_le_mul (B_close hx) hh
    (norm_nonneg _) (by positivity)) (norm_nonneg x),show 0 ≤ ‖x‖^3 by positivity]

end Quantitative.Central
#print axioms Quantitative.Central.B_derivative
#print axioms Quantitative.Central.B_derivative_error

import StrongMainPositive

noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

theorem ratio_origin : ratio 0 = 1 := by simp [ratio,div_self R_ne]

theorem ratio_d : HasDerivAt ratio (2/(R:ℂ)) 0 := by
  have hi := hasDerivAt_id' (0:ℂ)
  have he := (hi.const_add (R:ℂ)).fun_div (hi.const_sub (R:ℂ)) (by simpa using R_ne)
  convert he using 1
  · rfl
  simp only [sub_zero,add_zero]
  field_simp [R_ne]
  ring

theorem W_d : HasDerivAt W (W 0 * (α:ℂ) * (2/R)) 0 := by
  have hd := ratio_d.cpow_const (c := (α:ℂ))
    (show ratio 0 ∈ Complex.slitPlane by rw [ratio_origin]; simp)
  have he := hd.const_mul (Complex.exp (↑(α*π)*I))
  convert he using 1
  · rfl
  rw [W,ratio_origin,Complex.one_cpow,Complex.one_cpow]
  ring

def zSlope : ℝ := α^2+tip^2/R^2

theorem zeta_d : HasDerivAt zeta (zSlope:ℂ) 0 := by
  have hn := sub_ne_zero.mpr (W_ne 0)
  have hh := ((W_d.add_const 1).const_mul (↑(α*R):ℂ)).fun_div (W_d.sub_const 1) hn
  have hd := hh.congr_of_eventuallyEq (f₁ := zeta) (by
    filter_upwards [eventually_ne_nhds R_ne.symm] with x hx
    simp [zeta,hx])
  have he : (zSlope:ℂ) = (α:ℂ)^2 - (zeta 0)^2/(R:ℂ)^2 := by
    rw [zeta_zero,mul_pow,neg_sq,Complex.I_sq,zSlope]
    push_cast
    ring
  convert hd using 1
  rw [he,zeta,ite_eq_right R_ne.symm,Complex.ofReal_mul]
  field_simp [R_ne,hn]
  linear_combination -(α:ℂ)^2*(W 0-1)^2 * (mul_inv_cancel₀ R_ne)

end Quantitative.Central
#print axioms Quantitative.Central.zeta_d

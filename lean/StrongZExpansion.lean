import StrongLocalCurve

noncomputable section
open Real
open Complex (I)
namespace Quantitative.Central

theorem slope_bound {x : ℂ} (hx : ‖x‖ ≤ 0.004) :
    ‖slopeZ x + I*k + 4*(k:ℂ)^2*x/3‖ ≤ k*(1.02*‖x‖^2) := by
  have he : slopeZ x + I*k + 4*(k:ℂ)^2*x/3 =
      (k:ℂ)*(-I*(B x-1)+(2*k-I*x)*(dB x+2*x/3)+I*(2*x^2/3)) := by
    unfold slopeZ
    ring
  have hh : ‖2*(k:ℂ)-I*x‖ ≤ 1.58 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg k_pos.le,norm_mul,Complex.norm_I]
    linarith only [hx,k_bound]
  rw [he,norm_mul,Complex.norm_of_nonneg k_pos.le]
  apply mul_le_mul_of_nonneg_left _ k_pos.le
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,
    norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_ofNat,norm_pow]
  linarith only [B_close hx,mul_le_mul hh (B_derivative_error hx) (norm_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right hx (sq_nonneg ‖x‖),sq_nonneg ‖x‖]

theorem Z_expansion {w : ℂ} (hw : ‖w‖ ≤ 0.005) :
    ‖deriv Z w + I*(π/4:ℝ)+(↑(π^3/48:ℝ):ℂ)*w‖ ≤ 0.50*‖w‖^2 := by
  have he : (↑(π^3/48:ℝ):ℂ)*w = 4*(k:ℂ)^2*(k*w)/3 := by
    unfold k
    push_cast
    ring
  rw [(Z_deriv hw).deriv,he]
  refine (slope_bound (kw_small hw)).trans ?_
  rw [kw_norm,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k_pos.le k_bound 3)
    (sq_nonneg ‖w‖),sq_nonneg ‖w‖]

theorem Z_gain {w : ℂ} (hy : 0 ≤ w.im) (hw : ‖w‖ ≤ 0.005) :
    1-2*(Z w).re/π+0.495*w.im ≤ 0.206*w.re^2 :=
  vertical_gain Z_line (fun _ hz => ⟨(Z_deriv hz).differentiableAt,
    slope_from_expansion hz (Z_expansion hz)⟩) hy hw

theorem scaled_gain {v : ℂ} (hy : 0 ≤ v.im) (hw : ‖(scale:ℂ)*v‖ ≤ 0.005) :
    1-2*(Z (scale*v)).re/π ≤ 0.206*(scale*v.re)^2 ∧
    (2*(Z (scale*v)).re/π < 1 → v.im ≤ 0.42*scale*v.re^2) := by
  have h := Z_gain (by rw [Complex.im_ofReal_mul]; exact mul_nonneg scale_pos.le hy) hw
  rw [Complex.im_ofReal_mul,Complex.re_ofReal_mul] at h
  refine ⟨by linarith only [h,mul_nonneg scale_pos.le hy],?_⟩
  intro hu
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h,hu,sq_nonneg (scale*v.re)]

end Quantitative.Central
#print axioms Quantitative.Central.Z_expansion
#print axioms Quantitative.Central.scaled_gain

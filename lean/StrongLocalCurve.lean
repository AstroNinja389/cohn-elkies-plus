import StrongCentralDerivative
import StrongArcSlope

/-! The holomorphic curve of §5 including the removable value at zero. -/
noncomputable section
open Real
open Complex (I)
namespace Quantitative.Central

def k := π/4
def r (w : ℂ) := (↑(2/π:ℝ):ℂ)*F (k*w)
def Z (w : ℂ) := (2*k-I*(k*w))*B (k*w)

theorem k_pos : 0 < k := by unfold k; positivity
theorem k_bound : k ≤ 0.786 := by unfold k; linarith [pi_lt_d6]

theorem kw_norm (w : ℂ) : ‖(k:ℂ)*w‖ = k*‖w‖ := by
  rw [norm_mul,Complex.norm_of_nonneg k_pos.le]

theorem kw_small {w : ℂ} (hw : ‖w‖ ≤ 0.005) : ‖(k:ℂ)*w‖ ≤ 0.004 := by
  rw [kw_norm]
  exact (mul_le_mul k_bound hw (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem Z_explicit {w : ℂ} (hw : w ≠ 0) :
    Z w = (2/w-I)*Complex.tanh (k*w) := by
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast k_pos.ne'
  rw [Z,B_eq (mul_ne_zero hk hw)]
  field_simp

theorem Z_line (s : ℝ) : Z s = curve s := by
  by_cases hn : s = 0
  · simp [hn,Z,k,curve]; ring
  have hp : (s:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Z_explicit hp,curve,ite_eq_right hn,k]
  push_cast
  ring

theorem r_expansion {w : ℂ} (hw : ‖w‖ ≤ 0.005) :
    ‖r w - (↑(2/π:ℝ):ℂ) - (↑(π/24:ℝ):ℂ)*w^2‖ ≤ 0.007*‖w‖^4 := by
  have he : r w - (↑(2/π:ℝ):ℂ) - (↑(π/24:ℝ):ℂ)*w^2 =
      (↑(2/π:ℝ):ℂ)*(F (k*w)-1-(k*w)^2/3) := by
    unfold r
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have hc : (↑(π/24:ℝ):ℂ) = (↑(2/π:ℝ):ℂ)*k^2/3 := by
      unfold k
      push_cast
      field_simp
      ring
    rw [hc]
    ring
  rw [he,norm_mul,Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (F_error (kw_small hw)) (by positivity)).trans ?_
  rw [kw_norm,mul_pow]
  have h₀ : 2/π ≤ 0.64 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d2]
  have h₁ := mul_le_mul h₀ (pow_le_pow_left₀ k_pos.le k_bound 4)
    (pow_nonneg k_pos.le 4) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ‖w‖^4 by positivity),
    show 0 ≤ ‖w‖^4 by positivity]

def slopeZ (x : ℂ) := (k:ℂ)*(-I*B x+(2*k-I*x)*dB x)

theorem Z_deriv {w : ℂ} (hw : ‖w‖ ≤ 0.005) :
    HasDerivAt Z (slopeZ (k*w)) w := by
  have hh : HasDerivAt (fun z : ℂ => k*z) (k:ℂ) w := by
    simpa using (hasDerivAt_id' w).const_mul (k:ℂ)
  have he := (B_derivative (kw_small hw)).comp w hh
  have hg := ((hh.const_mul I).const_sub (2*(k:ℂ))).mul he
  convert hg using 1
  · rfl
  unfold slopeZ
  simp only [Function.comp_apply]
  ring

end Quantitative.Central
#print axioms Quantitative.Central.Z_line
#print axioms Quantitative.Central.r_expansion
#print axioms Quantitative.Central.Z_deriv

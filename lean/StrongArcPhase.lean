import StrongArcLoss

/-! Exact cancellation of the cubic and quartic parts of the phase
at the limiting central arc in §8. -/
noncomputable section
open Real
open Complex (I)
namespace Quantitative.Central

def cubic (v : ℂ) := I*(v-v^3/3)
def correction (q ℓ : ℝ) (v φ : ℂ) := (1-3*I*q*ℓ*v)*(φ-cubic v)
def remainder (q ℓ : ℝ) (v φ : ℂ) := -(3:ℂ)*q*ℓ*(v^2+I*v*φ)

theorem cancellation (q ℓ : ℝ) (v φ : ℂ) :
    cubic v - q*ℓ*v^4 + correction q ℓ v φ = φ + remainder q ℓ v φ := by
  unfold cubic correction remainder
  unfold cubic
  linear_combination (3*(q:ℂ)*ℓ*v^2-q*ℓ*v^4)*Complex.I_sq

theorem remainder_bound {q ℓ : ℝ} {v φ : ℂ} (hq : 0 ≤ q) (hq' : q ≤ 0.206)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.000990) (hv : ‖v‖ ≤ 4.91) (hp : ‖φ‖ ≤ 0.58) :
    ‖remainder q ℓ v φ‖ ≤ 0.0165 := by
  unfold remainder
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq,abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_pow,norm_mul,norm_mul,Complex.norm_I,one_mul]
  norm_num
  refine le_trans (b := 3*0.206*0.000990*(4.91^2+4.91*0.58)) ?_ (by norm_num)
  gcongr

def taylor (C q : ℝ) (w : ℂ) := -I*C*w^3/3-C*q*w^4

theorem scaled_phase {C q ℓ J S : ℝ} (hJ : J*ℓ = S) (hC : C*ℓ^3 = S) (v φ : ℂ) :
    taylor C q (ℓ*v) + I*J*(ℓ*v) + S*correction q ℓ v φ = S*(φ+remainder q ℓ v φ) := by
  rw [← cancellation]
  unfold taylor cubic
  have hc : (C:ℂ)*ℓ^3 = S := by exact_mod_cast hC
  have hj : (J:ℂ)*ℓ = S := by exact_mod_cast hJ
  linear_combination (-I*v^3/3-q*ℓ*v^4)*hc + I*v*hj

theorem limiting_phase {C q ℓ J S : ℝ} {v φ : ℂ}
    (hJ : J*ℓ = S) (hC : C*ℓ^3 = S) (hs : 0 ≤ S)
    (hq : 0 ≤ q) (hq' : q ≤ 0.206) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.000990)
    (hv : ‖v‖ ≤ 4.91) (hp : ‖φ‖ ≤ 0.58) (hp₀ : φ.re = 0) :
    (taylor C q (ℓ*v) + I*J*(ℓ*v) + S*correction q ℓ v φ).re ≤ S*0.0165 := by
  rw [scaled_phase hJ hC,Complex.re_ofReal_mul,Complex.add_re,hp₀,zero_add]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (remainder_bound hq hq' hl hl' hv hp)) hs

end Quantitative.Central
#print axioms Quantitative.Central.cancellation
#print axioms Quantitative.Central.limiting_phase

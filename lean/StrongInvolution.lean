import StrongStripPositive

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

def dual (w : ℂ) := -w-2*I
def overlap : Set ℂ := Complex.im ⁻¹' Ioo (-2) 0

@[simp] theorem dual_dual (w : ℂ) : dual (dual w) = w := by unfold dual; ring
@[simp] theorem dual_fixed : dual (-I) = -I := by unfold dual; ring
@[simp] theorem dual_im (w : ℂ) : (dual w).im = -w.im-2 := by simp [dual]

theorem dual_deriv (w : ℂ) : HasDerivAt dual (-1) w :=
  (hasDerivAt_id' w).neg.sub_const _

theorem overlap_open : IsOpen overlap := isOpen_Ioo.preimage Complex.continuous_im
theorem overlap_convex : Convex ℝ overlap := (convex_Ioo (-2:ℝ) 0).linear_preimage Complex.imCLM.toLinearMap
theorem overlap_strip {w : ℂ} (hw : w ∈ overlap) : w ∈ strip :=
  abs_lt.mpr ⟨hw.1,by linarith [hw.2]⟩
theorem overlap_dual {w : ℂ} (hw : w ∈ overlap) : dual w ∈ overlap := by
  change -2 < (dual w).im ∧ (dual w).im < 0
  rw [dual_im]
  constructor <;> linarith [hw.1,hw.2]
theorem overlap_ne {w : ℂ} (hw : w ∈ overlap) : w ≠ 0 := by
  intro he
  have hh : w.im < 0 := hw.2
  simp [he] at hh

theorem Z_ne {w : ℂ} (hw : w ∈ strip) : Z w ≠ 0 := by
  intro he
  simpa [he] using Z_pos hw

theorem tanh_dual (w : ℂ) :
    Complex.tanh (k*dual w) = -(Complex.tanh (k*w))⁻¹ := by
  have he : (k:ℂ)*dual w = -(k*w)-(π:ℂ)/2*I := by
    unfold k dual
    push_cast
    ring
  rw [he,Complex.tanh_eq_sinh_div_cosh,Complex.tanh_eq_sinh_div_cosh,
    Complex.sinh_sub,Complex.cosh_sub,Complex.sinh_neg,Complex.cosh_neg,
    Complex.sinh_mul_I,Complex.cosh_mul_I,Complex.sin_pi_div_two,Complex.cos_pi_div_two,
    mul_zero,mul_zero,one_mul,zero_sub,zero_sub,neg_mul,neg_neg,inv_div,neg_div,
    mul_div_mul_right _ _ Complex.I_ne_zero]

theorem Z_dual {w : ℂ} (hw : w ∈ overlap) : Z (dual w) = (Z w)⁻¹ := by
  have hn := overlap_ne hw
  have hm := overlap_ne (overlap_dual hw)
  have hi (z : ℂ) (hz : z ≠ 0) : 2/z-I = I*dual z/z := by
    unfold dual
    field_simp
    linear_combination 2*Complex.I_sq
  have he : 2/dual w-I = -(2/w-I)⁻¹ := by
    rw [hi _ hm,hi _ hn,dual_dual,inv_div]
    have hI := Complex.I_ne_zero
    field_simp
    simp [Complex.I_sq]
  rw [Z_explicit hm,Z_explicit hn,tanh_dual,he,neg_mul_neg,mul_inv]

end Quantitative.Central
#print axioms Quantitative.Central.tanh_dual
#print axioms Quantitative.Central.Z_dual

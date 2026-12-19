import StrongLambertSeries
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.DedekindEta

noncomputable section
open Real Function UpperHalfPlane EisensteinSeries ModularForm
open scoped MatrixGroups
namespace Quantitative.Lambert

def dual (t : ℝ) := 4*π^2/t

theorem dual_pos {t : ℝ} (ht : 0 < t) : 0 < dual t := by unfold dual; positivity

def axis (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨↑(t/(2*π))*Complex.I, by simpa only [Complex.mul_I_im,Complex.ofReal_re] using (show 0 < t/(2*π) by positivity)⟩

theorem axis_exp (t : ℝ) (ht : 0 < t) :
    Complex.exp (2*π*Complex.I*(axis t ht : ℂ)) = ↑(exp (-t)) := by
  rw [Complex.ofReal_exp]
  congr 1
  change 2*π*Complex.I*(↑(t/(2*π))*Complex.I) = _
  push_cast
  rw [mul_mul_mul_comm,Complex.I_mul_I]
  field_simp [Real.pi_ne_zero]

theorem axis_invert (t : ℝ) (ht : 0 < t) :
    ModularGroup.S • axis t ht = axis (dual t) (dual_pos ht) := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  change (-(↑(t/(2*π))*Complex.I))⁻¹ = ↑(dual t/(2*π))*Complex.I
  apply inv_eq_of_mul_eq_one_right
  unfold dual
  push_cast
  rw [neg_mul,mul_mul_mul_comm,Complex.I_mul_I]
  field_simp [Real.pi_ne_zero,ht.ne']
  ring

end Quantitative.Lambert
#print axioms Quantitative.Lambert.axis_invert

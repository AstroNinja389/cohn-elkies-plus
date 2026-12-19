import Mathlib.Analysis.Calculus.Deriv.Mul
import StrongSlice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Equatorial moments for the coordinate law in dimension 2m+4. -/
noncomputable section
open Real Set MeasureTheory
namespace Quantitative.Code

def moment (m j : ℕ) := ∫ z in Icc (-1 : ℝ) 1, (1-z^2)^m * z^j

theorem moment_one (m : ℕ) : moment m 1 = 0 := by
  let f (z : ℝ) := (1-z^2)^m*z^1
  have he (z : ℝ) : f (-z) = -f z := by simp [f]
  have hi := intervalIntegral.integral_comp_neg (a := -1) (b := 1) f
  simp only [he, neg_neg, intervalIntegral.integral_neg] at hi
  unfold moment
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  change (∫ z in (-1:ℝ)..1, f z) = 0
  linarith

theorem moment_rec (m j : ℕ) :
    (j+2*m+3 : ℝ)*moment m (j+2) = (j+1 : ℝ)*moment m j := by
  let f (z : ℝ) := (1-z^2)^(m+1)*z^(j+1)
  let g (i : ℕ) (z : ℝ) := (1-z^2)^m*z^i
  let h (z : ℝ) := (j+1 : ℝ)*g j z - (j+2*m+3 : ℝ)*g (j+2) z
  have hg (i : ℕ) : Continuous (g i) :=
    ((continuous_const.sub (continuous_id.pow 2)).pow m).mul (continuous_id.pow i)
  have hc : Continuous h := (continuous_const.mul (hg j)).sub
    (continuous_const.mul (hg (j+2)))
  have hd (z : ℝ) : HasDerivAt f (h z) z := by
    have hu : HasDerivAt (fun y : ℝ => 1-y^2) (-(2*z)) z := by
      simpa using ((hasDerivAt_id' z).pow 2).const_sub 1
    have hv := (hu.pow (m+1)).mul ((hasDerivAt_id' z).pow (j+1))
    convert hv using 1
    simp only [h, g, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -1) (b := 1) (fun z _ => hd z) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at he
  have hi (i : ℕ) (r : ℝ) : IntegrableOn (fun z => r*g i z) (Icc (-1 : ℝ) 1) :=
    (continuous_const.mul (hg i)).integrableOn_Icc
  unfold h at he
  rw [integral_sub (hi _ _) (hi _ _), integral_const_mul, integral_const_mul] at he
  have h₁ : f 1 = 0 := by simp [f]
  have h₂ : f (-1) = 0 := by simp [f]
  rw [h₁,h₂,sub_self] at he
  exact (sub_eq_zero.mp he).symm

end Quantitative.Code
#print axioms Quantitative.Code.moment_one
#print axioms Quantitative.Code.moment_rec

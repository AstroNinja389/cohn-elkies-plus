import StrongLambertSums
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
open Real
namespace Quantitative.Lambert

def node (t : ℝ) := 1/(4*sinh t^2)
def speed (t : ℝ) := 1/cosh t

theorem node_anti {s t : ℝ} (hs : 0 < s) (h : s < t) : node t < node s := by
  unfold node
  have he := sinh_pos_iff.mpr hs
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (sinh_lt_sinh.mpr h) he.le (by decide))
      (by norm_num))

theorem w_formula (t : ℝ) : w t = 1/(2*(cosh t-1)) := by
  rw [w,cosh_eq,exp_neg]
  have h : exp t ≠ 0 := (exp_pos _).ne'
  rw [show 2*((exp t+(exp t)⁻¹)/2-1) = exp t*(1-(exp t)⁻¹)^2 by field_simp; ring]
  simp [div_eq_mul_inv,mul_comm]

theorem w_double (t : ℝ) : w (2*t) = node t := by
  rw [w_formula,cosh_two_mul,cosh_sq,node]
  ring_nf

theorem mass_eq {t : ℝ} (ht : 0 < t) : massAt t = cosh t/sinh t^2 := by
  have hs := sinh_pos_iff.mpr ht
  have hc : 0 < cosh t-1 := by nlinarith [cosh_pos t,cosh_sq t]
  rw [massAt,w_double,w_formula,node]
  field_simp
  nlinarith [cosh_sq t]

theorem mass_pos {t : ℝ} (ht : 0 < t) : 0 < massAt t := by
  rw [mass_eq ht]
  exact div_pos (cosh_pos t) (by positivity)

theorem speed_eq {t : ℝ} (ht : 0 < t) :
    massAt t * speed t = massAt t-lossAt t := by
  rw [speed,mass_eq ht,show lossAt t = massAt t-4*node t by
    unfold lossAt massAt; rw [w_double]; ring,mass_eq ht,node]
  field_simp [(cosh_pos t).ne']
  ring

end Quantitative.Lambert
#print axioms Quantitative.Lambert.mass_eq
#print axioms Quantitative.Lambert.speed_eq

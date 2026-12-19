import StrongLambertStarts

noncomputable section
open Real Set
namespace Quantitative.Lambert

def vTerm (x : ℝ) (j : ℕ) := (j+1:ℝ)*x^(j+1)/(1-x^(j+1))
def uTerm (x : ℝ) (j : ℕ) := log (1-x^(j+1))
def V (x : ℝ) := ∑' j, vTerm x j
def U (x : ℝ) := ∑' j, uTerm x j

variable {x : ℝ} (hx : 0 ≤ x) (hu : x < 1)
include hx hu

theorem power_le (j : ℕ) : x^(j+1) ≤ x := by
  rw [pow_succ]
  exact mul_le_of_le_one_left hx (pow_le_one₀ hx hu.le)

theorem vTerm_nn (j : ℕ) : 0 ≤ vTerm x j :=
  div_nonneg (by positivity) (sub_nonneg.mpr ((power_le hx hu j).trans hu.le))

theorem V_sum : Summable (vTerm x) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg hx])
  have he : Summable (fun j : ℕ => (j+1:ℝ)*x^(j+1)) := by
    simpa using (summable_nat_add_iff 1).mpr hh
  refine Summable.of_nonneg_of_le (vTerm_nn hx hu) ?_ (he.div_const (1-x))
  intro j
  exact div_le_div_of_nonneg_left (by positivity) (by linarith)
    (sub_le_sub_left (power_le hx hu j) _)

theorem uTerm_bound (j : ℕ) : |uTerm x j| ≤ x^(j+1)/(1-x) := by
  have ht := power_le hx hu j
  have hp : 0 < 1-x^(j+1) := by linarith
  have hl := log_le_sub_one_of_pos hp
  have hn := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hn
  rw [uTerm,abs_of_nonpos (by linarith [pow_nonneg hx (j+1)])]
  refine hn.trans ?_
  rw [inv_eq_one_div,div_sub_one hp.ne',sub_sub_cancel]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem U_sum : Summable (uTerm x) := by
  have he := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hx hu)
  exact Summable.of_norm_bounded (he.div_const (1-x)) (fun j => by
    rw [Real.norm_eq_abs]; exact uTerm_bound hx hu j)

end Quantitative.Lambert
#print axioms Quantitative.Lambert.U_sum
#print axioms Quantitative.Lambert.V_sum

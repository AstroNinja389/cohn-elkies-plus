import StrongLambertSeries

noncomputable section
open Real Set
namespace Quantitative.Lambert

theorem index_le (j : ℕ) : (j:ℝ)+3 ≤ 3*2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]

variable {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.0184)
include hx hu

theorem V_tail : (∑' j, vTerm x (j+2)) ≤ 3.2*x^3 := by
  have hh : x < 1 := by linarith
  have ht := ((hasSum_geometric_of_lt_one (show 0 ≤ 2*x by positivity)
    (by linarith)).mul_left (3.07*x^3))
  refine le_trans (Summable.tsum_le_tsum ?_ ((summable_nat_add_iff 2).mpr
    (V_sum hx hh)) ht.summable) ?_
  · intro j
    have hl := power_le hx hh (j+2)
    unfold vTerm
    rw [div_le_iff₀ (by linarith)]
    have he : 3 ≤ 3.07*(1-x^(j+2+1)) := by linarith
    have hp := mul_le_mul_of_nonneg_right he (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)
    have hq := mul_le_mul_of_nonneg_right ((index_le j).trans hp) (pow_nonneg hx (j+2+1))
    push_cast
    rw [mul_pow]
    convert hq using 1 <;> ring
  rw [ht.tsum_eq,← div_eq_mul_inv,div_le_iff₀ (by linarith)]
  linarith only [mul_nonneg (show 0 ≤ 3.2*(1-2*x)-3.07 by linarith) (pow_nonneg hx 3)]

theorem V_first :
    x+3*x^2 ≤ vTerm x 0+vTerm x 1 ∧ vTerm x 0+vTerm x 1 ≤ x+3*x^2+1.8*x^3 := by
  have h₀ : 0 < 1-x := by linarith
  have h₁ : 0 < 1-x^2 := by nlinarith
  have he : vTerm x 0+vTerm x 1 =
      x+3*x^2+x^3/(1-x)+2*x^4/(1-x^2) := by
    norm_num [vTerm]
    field_simp
    ring
  have ha : x^3/(1-x) ≤ 1.1*x^3 := by
    rw [div_le_iff₀ h₀]
    linarith only [mul_nonneg (show 0 ≤ 1.1*(1-x)-1 by linarith) (pow_nonneg hx 3)]
  have hb : 2*x^4/(1-x^2) ≤ 0.7*x^3 := by
    rw [div_le_iff₀ h₁]
    linarith only [mul_nonneg (show 0 ≤ 0.7*(1-x^2)-2*x by nlinarith) (pow_nonneg hx 3)]
  rw [he]
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
    (by positivity)),by linarith⟩

theorem V_range : x+3*x^2 ≤ V x ∧ V x ≤ x+3*x^2+5*x^3 := by
  have hh : x < 1 := by linarith
  rw [V,← (V_sum hx hh).sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_one]
  have hp : 0 ≤ ∑' j, vTerm x (j+2) := tsum_nonneg (fun j => vTerm_nn hx hh (j+2))
  constructor <;> linarith only [hp,(V_first hx hu).1,(V_first hx hu).2,V_tail hx hu]

theorem V_simple : 0 ≤ V x ∧ V x ≤ x+4*x^2 := by
  obtain ⟨hl,hh⟩ := V_range hx hu
  constructor
  · exact le_trans (by positivity) hl
  linarith only [hh,mul_nonneg (show 0 ≤ 1-5*x by linarith) (sq_nonneg x)]

theorem data : Data x (V x) (V (x^2)) (V (x^4)) := by
  have hh : x^2 ≤ 0.0184 := by nlinarith
  have he : x^4 ≤ 0.0184 := by nlinarith [sq_nonneg x]
  obtain ⟨hl,hr⟩ := V_simple (sq_nonneg x) hh
  obtain ⟨h₁,h₂⟩ := V_simple (pow_nonneg hx 4) he
  refine ⟨hx,hu,(V_range hx hu).1,(V_range hx hu).2,?_,?_,h₁,?_⟩
  · linarith only [(V_range (sq_nonneg x) hh).1,sq_nonneg (x^2)]
  · linarith only [hr]
  linarith only [h₂,mul_nonneg (show 0 ≤ 1-4*x^4 by linarith) (pow_nonneg hx 4)]

end Quantitative.Lambert
#print axioms Quantitative.Lambert.V_range
#print axioms Quantitative.Lambert.data

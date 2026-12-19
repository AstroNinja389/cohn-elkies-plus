import StrongLambertSeries

noncomputable section
open Real
namespace Quantitative.Lambert

def matrix (x : ℝ) (i j : ℕ) :=
  (i+1:ℝ) * (x^(i+1))^(j+1)

def wTerm (x : ℝ) (j : ℕ) := x^(j+1)/(1-x^(j+1))^2

variable {x : ℝ} (hx : 0 ≤ x) (hu : x < 1)
include hx hu

theorem row (i : ℕ) : HasSum (matrix x i) (vTerm x i) := by
  have hh := hasSum_geometric_of_lt_one (pow_nonneg hx (i+1))
    ((power_le hx hu i).trans_lt hu)
  have he := hh.mul_left ((i+1:ℝ)*x^(i+1))
  convert he using 1
  · ext j
    unfold matrix
    rw [pow_succ]
    ring
  · rw [vTerm,div_eq_mul_inv]

theorem column (j : ℕ) : HasSum (fun i => matrix x i j) (wTerm x j) := by
  have he := hasSum_coe_mul_geometric_of_norm_lt_one (r := x^(j+1))
    (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (power_le hx hu j).trans_lt hu)
  have ht := (hasSum_nat_add_iff' 1).mpr he
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero] at ht
  convert ht using 1
  · ext i
    simp only [matrix,← pow_mul,Nat.cast_add,Nat.cast_one,mul_comm (i+1) (j+1)]
  · rfl

theorem swapped : HasSum (wTerm x) (V x) := by
  have he : Summable (Function.uncurry (matrix x)) := by
    refine (summable_prod_of_nonneg (fun p => ?_)).mpr ⟨fun i => (row hx hu i).summable,?_⟩
    · exact mul_nonneg (by positivity) (pow_nonneg (pow_nonneg hx _) _)
    · change Summable fun i => ∑' j, matrix x i j
      simpa only [(row hx hu _).tsum_eq] using V_sum hx hu
  have ht := he.prod_symm.prod
  have hd := he.tsum_comm
  simp only [(column hx hu _).tsum_eq,(row hx hu _).tsum_eq] at hd
  rw [V,← hd]
  apply Summable.hasSum
  change Summable (fun j => ∑' i, matrix x i j) at ht
  simpa only [(column hx hu _).tsum_eq] using ht

end Quantitative.Lambert
#print axioms Quantitative.Lambert.swapped

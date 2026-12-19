import StrongZonalWeights

/-! Quadratic weights on a finite run of consecutive degrees. -/
noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

def arch (m j : ℕ) := (j:ℝ)*(m+2-j)
def factor (m : ℕ) := 2-2/((m:ℝ)+1)
def coeff (m : ℕ) (r : ℝ) (j : ℕ) := arch m (j+1)/r^j

theorem arch_min {m j : ℕ} (hj : j ≤ m) : (m:ℝ)+1 ≤ arch m (j+1) := by
  have hh : (j:ℝ) ≤ m := by exact_mod_cast hj
  unfold arch
  push_cast
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hh)]

theorem coeff_nn {m j : ℕ} {r : ℝ} (hr : 0 < r) (hj : j ∈ range (m+1)) :
    0 ≤ coeff m r j := by
  have hh := arch_min (Nat.le_of_lt_succ (mem_range.mp hj))
  exact div_nonneg (le_trans (by positivity) hh) (by positivity)

theorem arch_bound {m j : ℕ} (hj : j ≤ m) :
    factor m*arch m (j+1) ≤ arch m j+arch m (j+2) := by
  have hw : 2 ≤ 2/(m+1:ℝ)*arch m (j+1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [arch_min hj]
  rw [factor,sub_mul]
  unfold arch at *
  push_cast at *
  linarith only [hw]

theorem arch_left (m : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ range (m+1), arch m i*f (i+1) ≤
      ∑ i ∈ range (m+1), arch m (i+1)*f (i+2) := by
  rw [sum_range_succ',sum_range_succ (fun i => arch m (i+1)*f (i+2)) m]
  rw [show arch m 0 = 0 by simp [arch],zero_mul,add_zero]
  have hh := arch_min (le_refl m)
  exact le_add_of_nonneg_right (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (hf _))

theorem arch_right (m : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ range (m+1), arch m (i+2)*f (i+1) ≤
      ∑ i ∈ range (m+1), arch m (i+1)*f i := by
  rw [sum_range_succ,sum_range_succ' (fun i => arch m (i+1)*f i) m]
  rw [show arch m (m+2) = 0 by simp [arch],zero_mul,add_zero]
  have hh := arch_min (Nat.zero_le m)
  exact le_add_of_nonneg_right (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (hf _))

theorem arch_sum (m : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    factor m * (∑ i ∈ range (m+1), arch m (i+1)*f (i+1)) ≤
      ∑ i ∈ range (m+1), arch m (i+1)*(f (i+2)+f i) := by
  rw [mul_sum]
  simp only [mul_add,sum_add_distrib]
  refine le_trans ?_ (add_le_add (arch_left m hf) (arch_right m hf))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (arch_bound (Nat.le_of_lt_succ (mem_range.mp hi))) (hf _)

end Quantitative.Zonal
#print axioms Quantitative.Zonal.arch_sum

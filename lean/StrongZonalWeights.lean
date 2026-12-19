import StrongZonalRec

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

def α (n k : ℕ) := den n k/gap n k
def β (n k : ℕ) := (k:ℝ)/gap n k
def b (n k : ℕ) := β n k*α n (k-1)

def weight (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => weight n k*α n k
def baseMass (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => baseMass n k*b n (k+1)

theorem b_zero (n : ℕ) : b n 0 = 0 := by simp [b,β]
theorem b_succ (n k : ℕ) : b n (k+1) = ((k:ℝ)+1)*den n k/(gap n (k+1)*gap n k) := by
  simp only [b,β,α,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,div_mul_div_comm]

variable (hn : 4 ≤ n)
include hn

theorem α_pos (k : ℕ) : 0 < α n k := div_pos (den_pos hn k) (gap_pos hn k)
theorem α_le (k : ℕ) : α n k ≤ 1 := by
  rw [α,div_le_one (gap_pos hn k)]
  unfold den gap
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem weight_pos (k : ℕ) : 0 < weight n k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact mul_pos ih (α_pos hn k)

theorem weight_mono : Antitone (weight n) := by
  apply antitone_nat_of_succ_le
  intro i
  exact mul_le_of_le_one_right (weight_pos hn i).le (α_le hn i)

theorem b_pos (k : ℕ) : 0 < b n (k+1) :=
  mul_pos (div_pos (by positivity) (gap_pos hn _)) (α_pos hn _)

theorem base_pos (k : ℕ) : 0 < baseMass n k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact mul_pos ih (b_pos hn k)

theorem b_id (k : ℕ) :
    4*b n (k+1) = 1-((n:ℝ)-2)*(n-4)/(gap n (k+1)*gap n k) := by
  rw [b_succ]
  field_simp [(gap_pos hn (k+1)).ne',(gap_pos hn k).ne']
  unfold gap den
  push_cast
  ring

theorem b_mono : Monotone (b n) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => rw [b_zero]; exact (b_pos hn _).le
  | succ k =>
    have h₀ : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hh (i : ℕ) : gap n i ≤ gap n (i+1) := by unfold gap; push_cast; linarith
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
    rw [b_id hn,b_id hn]
    exact sub_le_sub_left (div_le_div_of_nonneg_left
      (mul_nonneg (by linarith) (by linarith)) (mul_pos (gap_pos hn _) (gap_pos hn _))
      (mul_le_mul (hh _) (hh _) (gap_pos hn _).le (gap_pos hn _).le)) _

end Quantitative.Zonal
#print axioms Quantitative.Zonal.b_mono
#print axioms Quantitative.Zonal.base_pos

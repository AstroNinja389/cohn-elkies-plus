import StrongLambertWeights

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

def expense (t : ℝ) (N : ℕ) :=
  (∑ i ∈ range (N+1), entropy (odd t i)) - ∑ i ∈ range N, entropy (even t i)

def gain (t : ℝ) (N : ℕ) :=
  (∑ i ∈ range (N+1), weight t N i*speed (odd t i))/A t

variable {t : ℝ} (ht : 0 < t)
include ht

theorem expense_limit : Tendsto (expense t) atTop (𝓝 (F t)) := by
  have he := (mesh_odd (sum_entropy ht) (sum_entropy (show 0 < 2*t by positivity))).summable
  have hl := (sum_F ht).tendsto_sum_nat.add he.tendsto_atTop_zero
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  rw [expense,sum_range_succ,sum_sub_distrib]
  ring

theorem speed_bound (N : ℕ) : 0 < speed (odd t N) ∧ speed (odd t N) ≤ 1 := by
  have hp := cosh_pos (odd t N)
  have he := sinh_pos_iff.mpr (odd_pos ht N)
  rw [speed]
  exact ⟨by positivity, (div_le_one hp).mpr (by nlinarith [cosh_sq (odd t N)])⟩

theorem gain_limit : Tendsto (gain t) atTop (𝓝 (1-B t/A t)) := by
  have he : Tendsto (fun n => tail t n*speed (odd t n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail_limit ht)
      (fun n => mul_nonneg (tail_pos ht n).le (speed_bound ht n).1.le)
      (fun n => mul_le_of_le_one_right (tail_pos ht n).le (speed_bound ht n).2)
  have hl := (((sum_A ht).sub (sum_B ht)).tendsto_sum_nat.add he).div_const (A t)
  rw [add_zero,sub_div,div_self (A_pos ht).ne'] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [gain,weighted,wt,speed_eq (odd_pos ht _)]

end Quantitative.Lambert
#print axioms Quantitative.Lambert.expense_limit
#print axioms Quantitative.Lambert.gain_limit

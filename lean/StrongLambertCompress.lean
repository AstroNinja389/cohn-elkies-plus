import StrongLambertZeros

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

def tail (t : ℝ) (N : ℕ) := A t - ∑ i ∈ range N, wt t i

def compressed (t : ℝ) (N : ℕ) (y : ℝ) :=
  transform t N y + tail t N/(y-pole t N)

variable {t : ℝ} (ht : 0 < t)
include ht

theorem wt_sum : HasSum (wt t) (A t) := sum_A ht

theorem tail_pos (N : ℕ) : 0 < tail t N := by
  have he := (hasSum_nat_add_iff' N).mpr (wt_sum ht)
  unfold tail
  rw [← he.tsum_eq]
  exact he.summable.tsum_pos (fun i => (wt_pos ht (i+N)).le) 0 (wt_pos ht _)

theorem tail_limit : Tendsto (tail t) atTop (𝓝 0) := by
  unfold tail
  simpa only [sub_self] using (wt_sum ht).tendsto_sum_nat.const_sub (A t)

theorem compress_le (N n : ℕ) (hn : N ≤ n) {y : ℝ} (hy : pole t N < y) :
    transform t n y ≤ transform t N y +
      ((∑ i ∈ range n, wt t i) - ∑ i ∈ range N, wt t i)/(y-pole t N) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hh := (pole_anti ht).antitone h
    have hu := div_le_div_of_nonneg_left (wt_pos ht n).le (sub_pos.mpr hy)
      (sub_le_sub_left hh y)
    rw [show transform t (n+1) y = transform t n y+wt t n/(y-pole t n) by
      unfold transform; rw [sum_range_succ],sum_range_succ,add_sub_right_comm,add_div,← add_assoc]
    exact add_le_add ih hu

theorem compressed_sign {N j : ℕ} (hj : j < N) : 0 ≤ compressed t N (target t j) := by
  have hh := ((pole_anti ht).antitone (show j+1 ≤ N from hj)).trans_lt (right ht j)
  have he := ((wt_sum ht).tendsto_sum_nat.sub_const (∑ i ∈ range N, wt t i)).div_const
    (target t j-pole t N)
  exact le_of_tendsto_of_tendsto (transform_zero ht j)
    (he.const_add (transform t N (target t j)))
    ((eventually_ge_atTop N).mono (fun n hn => compress_le ht N n hn hh))

end Quantitative.Lambert
#print axioms Quantitative.Lambert.compressed_sign

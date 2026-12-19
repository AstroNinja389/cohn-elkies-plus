import StrongLambertCompress

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

def weight (t : ℝ) (N i : ℕ) := if i=N then tail t N else wt t i

theorem weighted (t : ℝ) (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (N+1), weight t N i*f i =
    ∑ i ∈ range N, wt t i*f i + tail t N*f N := by
  rw [sum_range_succ,show weight t N N = tail t N by simp [weight]]
  refine congrArg (· + tail t N*f N) (sum_congr rfl fun i hi => ?_)
  rw [weight,ite_eq_right (mem_range.mp hi).ne]

theorem weight_sum (t : ℝ) (N : ℕ) : ∑ i ∈ range (N+1), weight t N i = A t := by
  simpa only [mul_one,tail,add_sub_cancel] using weighted t N (fun _ => 1)

theorem weight_transform (t : ℝ) (N : ℕ) (y : ℝ) :
    ∑ i ∈ range (N+1), weight t N i/(y-pole t i) = compressed t N y := by
  simpa only [compressed,transform,div_eq_mul_inv] using weighted t N (fun i => (y-pole t i)⁻¹)

theorem weight_pos {t : ℝ} (ht : 0 < t) (N i : ℕ) : 0 < weight t N i := by
  unfold weight
  split
  · exact tail_pos ht N
  exact wt_pos ht i

theorem A_pos {t : ℝ} (ht : 0 < t) : 0 < A t := by
  simpa only [tail,range_zero,sum_empty,sub_zero] using tail_pos ht 0

end Quantitative.Lambert
#print axioms Quantitative.Lambert.weight_sum
#print axioms Quantitative.Lambert.weight_transform

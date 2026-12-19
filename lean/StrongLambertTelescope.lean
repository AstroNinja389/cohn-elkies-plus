import StrongLambertResolvent

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

def csch (t : ℝ) (i : ℕ) := 1/sinh (odd t i)

theorem shift_cancel (t : ℝ) (j n : ℕ) :
    ∑ i ∈ range (n+(j+1)), (1/sinh (odd t i-even t j)-1/sinh (odd t i+even t j)) =
      -∑ i ∈ range (2*(j+1)), csch t (n+i) := by
  let k := j+1
  let p := fun i => 1/sinh (odd t i-even t j)
  have he (i : ℕ) : 1/sinh (odd t i+even t j) = csch t (k+i) := by
    unfold csch
    rw [show odd t i+even t j = odd t (k+i) by unfold k odd even mesh; push_cast; ring]
  have hp (i : ℕ) : p (k+i) = csch t i := by
    unfold p csch
    rw [show odd t (k+i)-even t j = odd t i by unfold k odd even mesh; push_cast; ring]
  have hn : ∑ i ∈ range k, p i = -∑ i ∈ range k, csch t i := by
    rw [← sum_range_reflect p k,← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hh : odd t (k-1-i)-even t j = -odd t i := by
      unfold odd even mesh
      rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)]
      unfold k
      push_cast
      ring
    simp only [p,csch,hh,sinh_neg,div_neg]
  simp_rw [he]
  rw [sum_sub_distrib]
  change ∑ i ∈ range (n+k), p i - ∑ i ∈ range (n+k), csch t (k+i) =
    -∑ i ∈ range (2*k), csch t (n+i)
  have hu := sum_range_add (csch t) k (n+k)
  rw [show k+(n+k) = n+2*k by omega,sum_range_add] at hu
  rw [show ∑ i ∈ range (n+k), p i = ∑ i ∈ range (k+n), p i by rw [Nat.add_comm n k],
    sum_range_add,hn]
  simp_rw [hp]
  linarith

end Quantitative.Lambert
#print axioms Quantitative.Lambert.shift_cancel

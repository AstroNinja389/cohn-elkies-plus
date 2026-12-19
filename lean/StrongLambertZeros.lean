import StrongLambertTelescope

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

def wt (t : ℝ) (i : ℕ) := massAt (odd t i)
def pole (t : ℝ) (i : ℕ) := node (odd t i)
def target (t : ℝ) (j : ℕ) := node (even t j)
def transform (t : ℝ) (n : ℕ) (y : ℝ) := ∑ i ∈ range n, wt t i/(y-pole t i)

variable {t : ℝ} (ht : 0 < t)
include ht

theorem csch_limit : Tendsto (csch t) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => (n:ℝ)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have hs : Tendsto (fun n => sinh (odd t n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => le_trans ?_
      (self_le_sinh_iff.mpr (odd_pos ht n).le)) he
    unfold odd mesh
    apply mul_le_mul_of_nonneg_right _ ht.le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold csch
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs

theorem transform_zero (j : ℕ) : Tendsto (fun n => transform t n (target t j)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat (j+1)).mp
  have he := tendsto_finsetSum (f := fun i n => csch t (n+i)) (a := fun _ => 0)
    (range (2*(j+1))) (fun i _ => (tendsto_add_atTop_iff_nat i).mpr (csch_limit ht))
  simp only [transform,wt,pole,target,resolvent_mesh ht,← mul_sum,shift_cancel]
  simpa only [sum_const_zero,neg_zero,mul_zero] using
    he.neg.const_mul (2*sinh (even t j))

theorem pole_anti : StrictAnti (pole t) := fun i _ h => node_anti (odd_pos ht i) (odd_inc ht h)
theorem left (j : ℕ) : target t j < pole t j := node_anti (odd_pos ht j) (odd_even ht j)
theorem right (j : ℕ) : pole t (j+1) < target t j := node_anti (even_pos ht j) (even_odd ht j)
theorem wt_pos (i : ℕ) : 0 < wt t i := mass_pos (odd_pos ht i)

end Quantitative.Lambert
#print axioms Quantitative.Lambert.transform_zero

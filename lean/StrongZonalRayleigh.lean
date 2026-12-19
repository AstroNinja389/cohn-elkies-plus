import StrongZonalBand

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

variable {I : Type} [Fintype I] (v : I → Vec n) (hn : 4 ≤ n) (hv : ∀ i, len (v i) = 1)
include hn hv

theorem score_up (k m : ℕ) (r : ℝ) (l : ℕ) :
    (∑ i, ∑ j, Q (l+1) (v i) (v j)*(prod (v i) (v j)*band k m r (v i) (v j))) =
      score v k m r (l+2)+b n (l+1)*score v k m r l := by
  simp only [score,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,mul_comm (Q _ _ _),Q_step hn (hv i) (hv j),Nat.add_sub_cancel]
  ring

theorem rayleigh (k m : ℕ) {r : ℝ} (hr : 0 < r) (hb : r^2 ≤ b n (k+1)) :
    factor m*r*square v k m r ≤ ∑ i, ∑ j,
      prod (v i) (v j)*(band k m r (v i) (v j))^2 := by
  have he (x y : Vec n) : prod x y*(band k m r x y)^2 =
      band k m r x y*(prod x y*band k m r x y) := by ring
  simp_rw [he]
  rw [band_sum v k m r (fun x y => prod x y*band k m r x y),square_eq]
  have hh := blend_shift hr m (F := fun j => score v k m r (k+j))
    (fun j => score_nn v hn k m hr (k+j))
  simp only [← Nat.add_assoc] at hh
  refine hh.trans (blend_mono hr ?_)
  intro j
  rw [score_up v hn hv]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hb.trans (b_mono hn (by omega))) (score_nn v hn k m hr _))

end Quantitative.Zonal
#print axioms Quantitative.Zonal.rayleigh

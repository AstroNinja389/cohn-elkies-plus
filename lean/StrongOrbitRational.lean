import OpenMetric00

noncomputable section
open Real Finset Polynomial
namespace Quantitative.Orbit

variable {N : ℕ}

def den (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :=
  ∏ k ∈ univ.erase i, (X - C (x k))

theorem den_degree (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : (den x i).natDegree = N := by
  simp [den,natDegree_finsetProd_X_sub_C_eq_card]

theorem den_coeff (x : Fin (N+1) → ℝ) (i : Fin (N+1)) : (den x i).coeff N = 1 := by
  simpa only [den_degree] using (show (den x i).Monic from
    monic_prod_X_sub_C x (univ.erase i)).coeff_natDegree

theorem partial_fraction (x r : Fin (N+1) → ℝ) (y : Fin N → ℝ)
    (hy : Function.Injective y) (hne : ∀ j i, y j ≠ x i)
    (hz : ∀ j, ∑ i, r i / (y j - x i) = 0) :
    (∑ i, C (r i) * den x i) = C (∑ i, r i) * ∏ j, (X-C (y j)) := by
  let Q := ∏ j, (X-C (y j))
  have hdeg : Q.natDegree = N := by simp [Q,natDegree_finsetProd_X_sub_C_eq_card]
  have hcoeff : Q.coeff N = 1 := by
    simpa only [hdeg] using (show Q.Monic from monic_prod_X_sub_C y univ).coeff_natDegree
  apply eq_of_degree_sub_lt_of_eval_index_eq univ hy.injOn
  · rw [card_univ,Fintype.card_fin,degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with rfl|hm
    · rw [coeff_sub,finsetSum_coeff,coeff_C_mul,hcoeff]
      simp only [coeff_C_mul,den_coeff,mul_one,sub_self]
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt _ hm
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
        (natDegree_C_mul_le _ _).trans (den_degree x i).le))
      ((natDegree_C_mul_le _ _).trans hdeg.le))
  intro j _
  rw [eval_mul,eval_C,eval_prod,prod_eq_zero (mem_univ j) (by simp),mul_zero,eval_finsetSum]
  let Z := ∏ i, (y j-x i)
  calc
    _ = ∑ i, (r i/(y j-x i))*Z := by
      apply sum_congr rfl
      intro i _
      have hZ : Z = (y j-x i) * ∏ k ∈ univ.erase i, (y j-x k) :=
        (mul_prod_erase _ (fun k => y j-x k) (mem_univ i)).symm
      rw [eval_mul,eval_C,den,eval_prod,hZ,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (hne j i))]
      simp
    _ = 0 := by rw [← sum_mul,hz,zero_mul]

end Quantitative.Orbit
#print axioms Quantitative.Orbit.partial_fraction

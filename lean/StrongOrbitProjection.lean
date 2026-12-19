import StrongOrbitAxis

/-! Elimination of one linear equation, without dividing by the pivot. -/
noncomputable section
open Real Matrix
namespace Quantitative.Orbit

variable {J : Type} [Fintype J] {P : Matrix J J ℝ} {c k : ℝ}

structure Scaled (P : Matrix J J ℝ) (c k : ℝ) : Prop where
  symm : Pᵀ = P
  sq : P * P = c • P
  tr : trace P = c*k
  nn : 0 ≤ c

def pivot (P : Matrix J J ℝ) (w : J → ℝ) := (P *ᵥ w) ⬝ᵥ w
def remove (P : Matrix J J ℝ) (w : J → ℝ) :=
  pivot P w • P - vecMulVec (P *ᵥ w) (P *ᵥ w)

theorem Scaled.flip (h : Scaled P c k) (v w : J → ℝ) :
    (P *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (P *ᵥ w) := by
  rw [dotProduct_mulVec,← mulVec_transpose,h.symm]

theorem Scaled.norm (h : Scaled P c k) (w : J → ℝ) :
    (P *ᵥ w) ⬝ᵥ (P *ᵥ w) = c * pivot P w := by
  rw [← h.flip,mulVec_mulVec,h.sq,smul_mulVec,smul_dotProduct]
  rfl

theorem Scaled.vanish (h : Scaled P c k) (hc : c = 0) : P = 0 := by
  classical
  have he (w : J → ℝ) : P *ᵥ w = 0 :=
    dotProduct_self_eq_zero.mp (by rw [h.norm,hc,zero_mul])
  ext i j
  simpa using congrFun (he (Pi.single j 1)) i

theorem Scaled.pivot_pos (h : Scaled P c k) {w : J → ℝ} (hw : P *ᵥ w ≠ 0) :
    0 < pivot P w * c := by
  rw [mul_comm,← h.norm]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hw))

theorem Scaled.eliminate (h : Scaled P c k) (w : J → ℝ) :
    Scaled (remove P w) (pivot P w * c) (k-1) := by
  let u := P *ᵥ w
  have hu : P *ᵥ u = c • u := by
    unfold u
    rw [mulVec_mulVec,h.sq,smul_mulVec]
  have hv : u ᵥ* P = c • u := by rw [← mulVec_transpose,h.symm,hu]
  refine ⟨?_,?_,?_,?_⟩
  · rw [remove,transpose_sub,transpose_smul,h.symm,transpose_vecMulVec]
  · change (pivot P w • P - vecMulVec u u) * (pivot P w • P - vecMulVec u u) =
      _ • (pivot P w • P - vecMulVec u u)
    rw [sub_mul,mul_sub,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,h.sq,mul_vecMulVec,vecMulVec_mul,hu,hv,smul_vecMulVec,
      vecMulVec_smul,vecMulVec_mul_vecMulVec,vecMulVec_smul,show u ⬝ᵥ u = _ from h.norm w]
    simp only [smul_sub,smul_smul,mul_comm (pivot P w) c,mul_assoc]
    rw [mul_left_comm (pivot P w) c]
    abel
  · rw [remove,trace_sub,trace_smul,trace_vecMulVec,h.norm,h.tr,smul_eq_mul]
    ring
  · rw [mul_comm,← h.norm]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem apply_remove (P : Matrix J J ℝ) (w v : J → ℝ) :
    remove P w *ᵥ v = pivot P w • (P *ᵥ v) - ((P *ᵥ w) ⬝ᵥ v) • (P *ᵥ w) := by
  rw [remove,sub_mulVec,smul_mulVec,vecMulVec_mulVec]
  congr 1
  ext i
  exact mul_comm _ _

theorem remove_self (P : Matrix J J ℝ) (w : J → ℝ) : remove P w *ᵥ w = 0 := by
  rw [apply_remove,pivot,sub_self]

theorem Scaled.remove_zero (h : Scaled P c k) (w v : J → ℝ) (hv : P *ᵥ v = 0) :
    remove P w *ᵥ v = 0 := by
  rw [apply_remove,h.flip,hv,dotProduct_zero,zero_smul,smul_zero,sub_zero]

theorem Scaled.remove_keep (h : Scaled P c k) (w v : J → ℝ)
    (hv : P *ᵥ v = c • v) (hw : w ⬝ᵥ v = 0) :
    remove P w *ᵥ v = (pivot P w * c) • v := by
  rw [apply_remove,h.flip,hv,dotProduct_smul,hw,smul_zero,zero_smul,sub_zero,smul_smul]

end Quantitative.Orbit
#print axioms Quantitative.Orbit.Scaled.eliminate
#print axioms Quantitative.Orbit.Scaled.remove_keep

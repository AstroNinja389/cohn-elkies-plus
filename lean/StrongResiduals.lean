import StrongArea
import Mathlib.Data.Fin.VecNotation

/-! Explicit coefficients for the three successive residuals. -/
noncomputable section
open Real Quantitative.Angle
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def four (u w c d : V) : Fin 4 → V := ![u+w,u-w,c,d]

def firstVector (u w : V) : Coeff4 :=
  ![-along (u-w) (u+w),1,0,0]

def secondVector (u w c : V) : Coeff4 :=
  ![-(along c u + along c w)/2, -(along c u - along c w)/2,1,0]

def lastVector (u w c d : V) : Coeff4 :=
  ![-(along d u + along d w)/2, -(along d u - along d w)/2,0,1] -
    along (removeTwo d u w) (removeTwo c u w) • secondVector u w c

theorem first_residual (u w : V) : Residual 1 (firstVector u w) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  fin_cases i <;> first | rfl | (exfalso; revert hi; decide)

theorem second_residual (u w c : V) : Residual 2 (secondVector u w c) := by
  refine ⟨rfl,?_⟩
  intro i hi
  fin_cases i <;> first | rfl | (exfalso; revert hi; decide)

theorem last_residual (u w c d : V) : Residual 3 (lastVector u w c d) := by
  refine ⟨?_,fun i hi => by omega⟩
  change 1 - _ * (0:ℝ) = 1
  ring

theorem first_eq (u w c d : V) :
    linear4 (four u w c d) (firstVector u w) = away (u-w) (u+w) := by
  simp [linear4,four,firstVector,Fin.sum_univ_succ,away]
  module

theorem second_eq (u w c d : V) :
    linear4 (four u w c d) (secondVector u w c) = removeTwo c u w := by
  simp [linear4,four,secondVector,Fin.sum_univ_succ,removeTwo,away]
  module

theorem last_eq (u w c d : V) :
    linear4 (four u w c d) (lastVector u w c d) =
      away (removeTwo d u w) (removeTwo c u w) := by
  unfold lastVector
  have he (v : Fin 4 → V) (a b : Coeff4) (r : ℝ) :
      linear4 v (a-r • b) = linear4 v a - r • linear4 v b := by
    simp only [linear4, Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,
      Finset.sum_sub_distrib,Finset.smul_sum,mul_smul]
  rw [he,second_eq]
  unfold away
  congr 1
  simp [linear4,four,Fin.sum_univ_succ,removeTwo,away]
  module

theorem length_eq (v : Fin 4 → V) (a : Coeff4) :
    form (matrix v) a a = ‖linear4 v a‖^2 := by rw [form_matrix,real_inner_self_eq_norm_sq]

end Quantitative.Code
#print axioms Quantitative.Code.first_residual
#print axioms Quantitative.Code.second_residual
#print axioms Quantitative.Code.last_residual
#print axioms Quantitative.Code.first_eq
#print axioms Quantitative.Code.second_eq
#print axioms Quantitative.Code.last_eq

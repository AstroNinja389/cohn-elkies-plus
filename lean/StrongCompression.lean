import StrongFourCenters
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-! Compact representatives of Gram matrices. This choice never needs
to be continuous or measurable. -/
noncomputable section
open Real
open scoped RealInnerProductSpace MatrixOrder
namespace Quantitative.Code

abbrev Quad := Fin 4 → EuclideanSpace ℝ (Fin 4)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem compressible (v : Fin 4 → V) : ∃ u : Quad, matrix u = matrix v := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.posSemidef_gram ℝ v).nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => B j i),?_⟩
  funext i j
  change _ = Matrix.gram ℝ v i j
  rw [hB,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  unfold matrix
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [RCLike.inner_apply,mul_comm]

def compress (v : Fin 4 → V) : Quad := Classical.choose (compressible v)

theorem compressed (v : Fin 4 → V) : matrix (compress v) = matrix v :=
  Classical.choose_spec (compressible v)

theorem same_length (v : Fin 4 → V) (u : Coeff4) :
    ‖linear4 (compress v) u‖^2 = ‖linear4 v u‖^2 := by
  rw [← length_eq,← length_eq,compressed]

theorem same_norm (v : Fin 4 → V) (i : Fin 4) :
    ‖compress v i‖^2 = ‖v i‖^2 := by
  have hh := congrFun (congrFun (compressed v) i) i
  simpa only [matrix,real_inner_self_eq_norm_sq] using hh

theorem same_sum (v : Fin 4 → V) (i j : Fin 4) :
    ‖compress v i + compress v j‖^2 = ‖v i + v j‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,same_norm,same_norm]
  exact congrArg (fun z : ℝ => ‖v i‖^2 + 2*z + ‖v j‖^2)
    (congrFun (congrFun (compressed v) i) j)

theorem error_eq (v : Fin 4 → V) :
    linear4 v ![1,1,-1,-1] = v 0 + v 1 - (v 2 + v 3) := by
  simp [linear4,Fin.sum_univ_succ]
  abel

theorem same_error (v : Fin 4 → V) :
    ‖compress v 0 + compress v 1 - (compress v 2 + compress v 3)‖^2 =
    ‖v 0 + v 1 - (v 2 + v 3)‖^2 := by
  have h := same_length v ![1,1,-1,-1]
  rwa [error_eq,error_eq] at h

end Quantitative.Code
#print axioms Quantitative.Code.compressible
#print axioms Quantitative.Code.same_norm
#print axioms Quantitative.Code.same_sum
#print axioms Quantitative.Code.same_error

import StrongZonalAtoms

noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative.Zonal
variable {n : ℕ}

def slope (f : Vec n → ℝ) (x : Vec n) (i : Fin n) :=
  fderiv ℝ f x (Pi.single i (1:ℝ))

theorem slope_smooth {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => slope f x i) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const

theorem slope_deriv {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Vec n) (i : Fin n) :
    HasDerivAt (fun t => f (move x i t)) (slope f x i) 0 := by
  have hh : HasDerivAt (move x i) (Pi.single i (1:ℝ)) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add x)
  have he := ((hf.differentiable (by simp)) (move x i 0)).hasFDerivAt.comp_hasDerivAt _ hh
  rw [move_zero] at he
  exact he

def Gram (p : Form n) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Vec n → ℝ), (∀ j, ContDiff ℝ ∞ (f j)) ∧
    ∀ x y, p.val x y = ∑ j, f j x*f j y

theorem one_gram (n : ℕ) : Gram (one n) := by
  refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ => contDiff_const,?_⟩
  intro x y
  simp [one]

variable {I : Type} [Fintype I] {f : I → Vec n → ℝ} {p : Form n}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (he : ∀ x y, p.val x y = ∑ j, f j x*f j y)
include hf he

theorem gram_grad (x y : Vec n) (i : Fin n) :
    p.grad x y i = ∑ j, slope (f j) x i*f j y := by
  apply (p.first x y i).unique
  simp_rw [he]
  exact HasDerivAt.fun_sum fun j _ => (slope_deriv (hf j) x i).mul_const _

theorem gram_diag (x y : Vec n) (i : Fin n) :
    p.diag x y i = ∑ j, slope (f j) x i*slope (f j) y i := by
  apply (p.mixed x y i).unique
  simp_rw [gram_grad hf he]
  exact HasDerivAt.fun_sum fun j _ => (slope_deriv (hf j) y i).const_mul _

end Quantitative.Zonal
#print axioms Quantitative.Zonal.gram_diag
#print axioms Quantitative.Zonal.slope_smooth

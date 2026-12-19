import StrongZonalFeature
import StrongZonalStep

/-! Raising one degree by multiplying a feature by a coordinate
and subtracting its derivative times the squared radius. -/
noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative.Zonal
variable {n : ℕ}

def lift (a : ℝ) (f : Vec n → ℝ) (i : Fin n) (x : Vec n) :=
  x i*f x-a*len x*slope f x i

theorem lift_smooth (a : ℝ) {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (lift a f i) :=
  ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).mul hf).sub
    ((contDiff_const.mul len_smooth).mul (slope_smooth hf i))

variable {I : Type} [Fintype I] {f : I → Vec n → ℝ} {p q : Form n}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (he : ∀ x y, p.val x y = ∑ j, f j x*f j y)
include hf he

theorem lift_coord (a : ℝ) (x y : Vec n) (i : Fin n) :
    ∑ j, lift a (f j) i x*lift a (f j) i y =
    x i*y i*p.val x y-a*len x*(p.grad x y i*y i)-
      a*len y*(p.grad y x i*x i)+a^2*len x*len y*p.diag x y i := by
  rw [he,gram_grad hf he,gram_grad hf he,gram_diag hf he]
  simp only [sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold lift
  ring

theorem lift_total (a : ℝ) (x y : Vec n) :
    ∑ i, ∑ j, lift a (f j) i x*lift a (f j) i y =
    prod x y*p.val x y-a*len x*p.gradDot x y y-
      a*len y*p.gradDot y x x+a^2*len x*len y*p.trace x y := by
  simp_rw [lift_coord hf he]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,prod,
    Form.trace,Form.gradDot]

omit hf he in
theorem Gram.step {k : ℕ} (h : Gram p) (hi : Identities k p q) (hn : 4 ≤ n) :
    Gram (raise k p q) := by
  obtain ⟨J,t,g,hg,hh⟩ := h
  let c := √(gap n k/den n k)
  refine ⟨Fin n × J,inferInstance,
    fun ij x => c*lift (gap n k)⁻¹ (g ij.2) ij.1 x,fun ij =>
      contDiff_const.mul (lift_smooth _ (hg _) _),?_⟩
  intro x y
  rw [Fintype.sum_prod_type,raise_val]
  have hc : c^2 = gap n k/den n k := sq_sqrt (div_pos (gap_pos hn k) (den_pos hn k)).le
  simp_rw [show ∀ u v : ℝ, c*u*(c*v) = c^2*(u*v) from fun u v => by ring,
    ← mul_sum,hc,lift_total hg hh,hi.cross,hi.trace,q.sym y x]
  field_simp [(gap_pos hn k).ne',(den_pos hn k).ne']
  ring

omit hf he in
theorem gram (hn : 4 ≤ n) (k : ℕ) : Gram (pair n k).1 := by
  induction k with
  | zero => exact one_gram n
  | succ k ih => exact ih.step (identities hn k) hn

end Quantitative.Zonal
#print axioms Quantitative.Zonal.gram

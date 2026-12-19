import StrongSigned

/-! Scale by the inverse diameter and include the space isometrically
in the nearest even dimension. -/
noncomputable section
open Real Quantitative.FourPoint
open scoped RealInnerProductSpace
namespace Quantitative.Code

structure Inclusion (d n : ℕ) where
  f : Quantitative.Space d → Quantitative.Space n
  sub : ∀ x y, f (x-y) = f x - f y
  norm : ∀ x, ‖f x‖ = ‖x‖

def extend (d : ℕ) (x : Quantitative.Space d) : Quantitative.Space (d+1) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.ofLp)

theorem inclusion {d n : ℕ} (h : d ≤ n) (hu : n ≤ d+1) : Nonempty (Inclusion d n) := by
  rcases (show n = d ∨ n = d+1 by omega) with rfl | rfl
  · exact ⟨id,fun _ _ => rfl,fun _ => rfl⟩
  refine ⟨extend d,?_,?_⟩
  · intro x y
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [extend]
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply x x]
    simp [extend]

variable {d n : ℕ}

def scaled (e : Inclusion d n) (x : Quantitative.Space d) : Quantitative.Space n :=
  (π / √(d:ℝ)) • e.f x

theorem scaled_sub (e : Inclusion d n) (x y : Quantitative.Space d) :
    scaled e x - scaled e y = scaled e (x-y) := by
  unfold scaled
  rw [e.sub,smul_sub]

theorem scaled_norm (e : Inclusion d n) (x : Quantitative.Space d) :
    ‖scaled e x‖^2 = π^2*‖x‖^2/d := by
  rw [scaled,norm_smul,e.norm,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,sq_sqrt (by positivity)]
  ring

theorem scaled_sep (e : Inclusion d n) (hd : 0 < d) {x y : Quantitative.Space d}
    (h : 2*radius d ≤ dist x y) : 1 ≤ ‖scaled e x-scaled e y‖^2 := by
  rw [scaled_sub,scaled_norm,le_div_iff₀ (by positivity)]
  rw [radius,dist_eq_norm] at h
  have hh : √(d:ℝ) ≤ π * ‖x-y‖ := by field_simp at h; linarith
  have ht := pow_le_pow_left₀ (sqrt_nonneg _) hh 2
  rw [one_mul]
  rwa [sq_sqrt (by positivity),mul_pow] at ht

theorem scaled_error (e : Inclusion d n) {a : ℝ} (ha : 0 < a) (x : Quantitative.Space d)
    (y : ℝ) :
    |‖scaled e x‖^2 - π*y/(4*a)| = π/(4*a) * |scaledSq d a x 0 - y| := by
  rw [scaled_norm,scaledSq,zero_sub,norm_neg,
    show π^2*‖x‖^2/d - π*y/(4*a) = π/(4*a)*(4*π*a*‖x‖^2/d-y) by field_simp,
    abs_mul,abs_of_pos (by positivity)]

end Quantitative.Code
#print axioms Quantitative.Code.inclusion
#print axioms Quantitative.Code.scaled_sep
#print axioms Quantitative.Code.scaled_error

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset InnerProductSpace Matrix Submodule
open scoped RealInnerProductSpace

/-! The determinant argument in section III and the displacement term in (Q8)–(Q9).
All identities are finite. The target and the signed sites are in the same length units.
The orthogonalization may have zero residuals. -/

namespace GaussianPacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

/-- Changing the columns by a coefficient matrix multiplies squared volume by
the square of its determinant. The ambient dimension need not equal the column count. -/
theorem gram_det_change (x y : Fin n → E) (A : Matrix (Fin n) (Fin n) ℝ)
    (hy : ∀ j, y j = ∑ i, A i j • x i) :
    (gram ℝ y).det = A.det ^ 2 * (gram ℝ x).det := by
  have h : gram ℝ y = Aᵀ * gram ℝ x * A := by
    ext i j
    rw [gram_apply, hy i, hy j, inner_sum, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, sum_inner, Matrix.mul_apply, mul_comm]
    simp only [transpose_apply, gram_apply, real_inner_smul_left]
  rw [h, det_mul, det_mul, det_transpose]
  ring

/-- Gram–Schmidt computes squared volume for every finite list, including
dependent lists, in an arbitrary real inner product space. -/
theorem gram_det_eq_prod (x : Fin n → E) :
    (gram ℝ x).det = ∏ i, ‖gramSchmidt ℝ x i‖ ^ 2 := by
  let g := gramSchmidt ℝ x
  let c := fun i j => ⟪g i, x j⟫ / ‖g i‖ ^ 2
  let A : Matrix (Fin n) (Fin n) ℝ :=
    1 + Matrix.of fun i j => if i < j then c i j else 0
  have ha : ∀ j, x j = ∑ i, A i j • g i := by
    intro j
    have hI : (univ.filter fun i => i < j) = Iio j := by ext; simp
    have hc : x j = g j + ∑ i ∈ Iio j, c i j • g i := by
      simpa [c, g] using gramSchmidt_def'' ℝ x j
    simp only [A, Matrix.add_apply, of_apply, add_smul, sum_add_distrib, Matrix.one_apply,
      ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter (fun i => i < j), hI]
    simpa using hc
  have ht : A.BlockTriangular id := by
    intro i j hij
    have hj : j < i := hij
    simp [A, hj.ne', hj.not_gt]
  have hd : A.det = 1 := by
    rw [det_of_isUpperTriangular ht]
    simp [A]
  have hg : gram ℝ g = diagonal (fun i => ‖g i‖ ^ 2) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, g, gramSchmidt_orthogonal ℝ x h]
  rw [gram_det_change g x A ha, hd, hg, det_diagonal]
  simp [g]

/-- The first vector can be shifted by the span of the other vectors without
changing the Gram determinant. -/
theorem gram_det_cons_add (x : Fin n → E) (u v : E)
    (hv : v ∈ span ℝ (Set.range x)) :
    (gram ℝ (Fin.cons (u + v) x)).det = (gram ℝ (Fin.cons u x)).det := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hv
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => if j = 0 then Fin.cons (α := fun _ => ℝ) 1 c i else if i = j then 1 else 0
  have ht : A.IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) h).ne'
    simp [A, hj, h.ne]
  have hd : A.det = 1 := by
    rw [det_of_isLowerTriangular A ht]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = 0 <;> simp [hi, A]
  have hy : ∀ j : Fin (n + 1),
      Fin.cons (α := fun _ => E) (u + ∑ i, c i • x i) x j =
        ∑ i, A i j • Fin.cons (α := fun _ => E) u x i := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Fin.sum_univ_succ]
      simp [A]
    · simp [A, ite_smul]
  rw [gram_det_change (Fin.cons u x) _ A hy, hd]
  simp

/-- Expansion along a vector orthogonal to the rest. -/
theorem gram_det_cons_orthogonal (x : Fin n → E) (u : E)
    (hu : ∀ j, ⟪u, x j⟫ = 0) :
    (gram ℝ (Fin.cons u x)).det = ‖u‖ ^ 2 * (gram ℝ x).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (gram ℝ (Fin.cons u x)).submatrix Fin.succ Fin.succ = gram ℝ x := by
    ext i j
    simp
  simp [hu, hsub]

/-- Hadamard's one-vector estimate, retaining the determinant of the other sites. -/
theorem gram_det_cons_le (x : Fin n → E) (u : E) :
    (gram ℝ (Fin.cons u x)).det ≤ ‖u‖ ^ 2 * (gram ℝ x).det := by
  let S := span ℝ (Set.range x)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let r := u - S.starProjection u
  have hr : ∀ j, ⟪r, x j⟫ = 0 :=
    fun j => starProjection_inner_eq_zero (K := S) u (x j) (subset_span (Set.mem_range_self j))
  have hnorm : ‖r‖ ≤ ‖u‖ := by
    simpa [r] using Sᗮ.norm_starProjection_apply_le u
  have he := gram_det_cons_add x r _ (S.starProjection_apply_mem u)
  rw [show r + S.starProjection u = u from sub_add_cancel _ _, gram_det_cons_orthogonal x r hr] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    (posSemidef_gram ℝ x).det_nonneg

/-- Simultaneous last pair. The prefix `x` includes the target. The residuals
`a` and `b` are characterized by the two span and two orthogonality conditions.
The factor in parentheses is the squared area of the projected pair. -/
theorem gram_det_last_pair (x : Fin n → E) (u v a b : E)
    (ha : u - a ∈ span ℝ (Set.range x)) (hb : v - b ∈ span ℝ (Set.range x))
    (oa : a ∈ (span ℝ (Set.range x))ᗮ) (ob : b ∈ (span ℝ (Set.range x))ᗮ) :
    (gram ℝ (Fin.cons u (Fin.cons v x))).det =
      (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) * (gram ℝ x).det := by
  let S := span ℝ (Set.range x)
  let y : Fin (n + 1) → E := Fin.cons v x
  let T := span ℝ (Set.range y)
  have hST : S ≤ T := by
    apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, by simp [y]⟩
  have hv : v ∈ T := subset_span ⟨0, by simp [y]⟩
  have hbT : b ∈ T := by
    simpa using T.sub_mem hv (hST hb)
  let c := ⟪a, b⟫ / ‖b‖ ^ 2
  let r := a - c • b
  have hc : c * ‖b‖ ^ 2 = ⟪a, b⟫ := by
    by_cases h : b = 0
    · simp [h]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))
  have hrb : ⟪r, b⟫ = 0 := by
    rw [show r = a - c • b from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hc, sub_self]
  have hr : r ∈ Sᗮ := Sᗮ.sub_mem oa (Sᗮ.smul_mem c ob)
  have hry : ∀ i, ⟪r, y i⟫ = 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := (mem_orthogonal' S r).mp hr _ hb
      rw [inner_sub_right, hrb, sub_zero] at h
      simpa [y] using h
    · simpa [y] using (mem_orthogonal' S r).mp hr (x j) (subset_span (Set.mem_range_self j))
  have hshift : u - r ∈ T := by
    simpa only [r, sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
      using T.add_mem (hST ha) (T.smul_mem c hbT)
  have hu := gram_det_cons_add y r (u - r) hshift
  rw [add_comm r, sub_add_cancel, gram_det_cons_orthogonal y r hry] at hu
  have hv' := gram_det_cons_add x b (v - b) hb
  have hbx : ∀ j, ⟪b, x j⟫ = 0 :=
    fun j => (mem_orthogonal' S b).mp ob (x j) (subset_span (Set.mem_range_self j))
  rw [add_comm b, sub_add_cancel, gram_det_cons_orthogonal x b hbx] at hv'
  have hnorm : ‖r‖ ^ 2 = ‖a‖ ^ 2 - c * ⟪a, b⟫ := by
    rw [← real_inner_self_eq_norm_sq, show r = a - c • b from rfl, inner_sub_right,
      inner_smul_right, show ⟪a - c • b, b⟫ = 0 from hrb, mul_zero, sub_zero, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm b a]
  change (gram ℝ (Fin.cons u y)).det = _
  change (gram ℝ y).det = _ at hv'
  rw [hu, hv', hnorm, ← mul_assoc, sub_mul, mul_right_comm c, hc]
  ring

/-- Hadamard's inequality specialized to columns in a ball. -/
theorem gram_det_le_radius (x : Fin n → E) (P : ℝ) (hx : ∀ i, ‖x i‖ ≤ P) :
    (gram ℝ x).det ≤ (P ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y := fun i : Fin n => x i.succ
    have he : Fin.cons (α := fun _ => E) (x 0) y = x := by
      ext i
      exact Fin.cases (by simp) (fun k => by simp [y]) i
    have h := gram_det_cons_le y (x 0)
    rw [he] at h
    rw [pow_succ']
    exact h.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hx 0) 2)
      (ih y (fun i => hx i.succ)) (posSemidef_gram ℝ y).det_nonneg (sq_nonneg _))

/-- Separate the target length from the residual lengths. -/
theorem gram_det_cons_eq_prod (x : Fin n → E) (W : E) :
    (gram ℝ (Fin.cons W x)).det =
      ‖W‖ ^ 2 * (∏ i : Fin n, ‖gramSchmidt ℝ (Fin.cons W x) i.succ‖ ^ 2) := by
  have hzero : gramSchmidt ℝ (Fin.cons W x) 0 = W := by
    change gramSchmidt ℝ (Fin.cons W x) ⊥ = W
    rw [gramSchmidt_bot]
    exact Fin.cons_zero (α := fun _ => E) W x
  rw [gram_det_eq_prod, Fin.prod_univ_succ, hzero]

/-- The target `W` comes first in the orthogonalization. The remaining columns are the
chosen sites `x`. The omitted site `z` and the displacement `e` enter only once. -/
theorem target_gram_identity (x : Fin n → E) (W z e : E)
    (hW : W = z + e + ∑ i, x i) :
    ‖W‖ ^ 2 * (∏ i : Fin n, ‖gramSchmidt ℝ (Fin.cons W x) i.succ‖ ^ 2) =
      (gram ℝ (Fin.cons (z + e) x)).det := by
  have hv : ∑ i, x i ∈ span ℝ (Set.range x) :=
    Submodule.sum_mem _ fun i _ => subset_span (Set.mem_range_self i)
  have h := gram_det_cons_add x (z + e) _ hv
  rwa [← hW, gram_det_cons_eq_prod] at h

/-- Squared volume bound used before (Q9). No divisions or independence assumptions. -/
theorem target_gram_le (x : Fin n → E) (W z e : E)
    (hW : W = z + e + ∑ i, x i) :
    ‖W‖ ^ 2 * (∏ i : Fin n, ‖gramSchmidt ℝ (Fin.cons W x) i.succ‖ ^ 2) ≤
      ‖z + e‖ ^ 2 * (gram ℝ x).det :=
  (target_gram_identity x W z e hW).trans_le (gram_det_cons_le x (z + e))

/-- Reindex the three distinguished vectors so that the target is first. -/
private theorem gram_det_front_cycle (x : Fin n → E) (u v W : E) :
    (gram ℝ (Fin.cons u (Fin.cons v (Fin.cons W x)))).det =
      (gram ℝ (Fin.cons W (Fin.cons u (Fin.cons v x)))).det := by
  let p := vecCons u (vecCons v (vecCons W x))
  let q := vecCons u (vecCons W (vecCons v x))
  have h₁ := det_submatrix_equiv_self
    (Equiv.swap (0 : Fin (n + 2)).succ (1 : Fin (n + 2)).succ) (gram ℝ p)
  have h₂ := det_submatrix_equiv_self (Equiv.swap 0 1) (gram ℝ q)
  rw [submatrix_gram] at h₁
  change (gram ℝ (vecCons u (vecCons v (vecCons W x)) ∘ _)).det = _ at h₁
  rw [← Matrix.cons_swap, Matrix.cons_cons_comp_swap_zero_one] at h₁
  rw [submatrix_gram] at h₂
  change (gram ℝ (vecCons u (vecCons W (vecCons v x)) ∘ _)).det = _ at h₂
  rw [Matrix.cons_cons_comp_swap_zero_one] at h₂
  exact h₁.symm.trans h₂.symm

/-- Full product estimate for the simultaneous last pair in section III and (Q9).
`x` is the family chosen successively. The next two sites `u` and `v` are both
projected off the target and `x`, yielding the residuals `a` and `b`. -/
theorem target_pair_le (x : Fin n → E) (W u v z e a b : E)
    (hW : W = z + e + (u + (v + ∑ i, x i)))
    (ha : u - a ∈ span ℝ (Set.range (Fin.cons W x)))
    (hb : v - b ∈ span ℝ (Set.range (Fin.cons W x)))
    (oa : a ∈ (span ℝ (Set.range (Fin.cons W x)))ᗮ)
    (ob : b ∈ (span ℝ (Set.range (Fin.cons W x)))ᗮ) :
    (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) *
      (‖W‖ ^ 2 * ∏ i : Fin n, ‖gramSchmidt ℝ (Fin.cons W x) i.succ‖ ^ 2) ≤
      ‖z + e‖ ^ 2 * (gram ℝ (Fin.cons u (Fin.cons v x))).det := by
  let y : Fin (n + 2) → E := Fin.cons u (Fin.cons v x)
  have hy : W = z + e + ∑ i, y i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simpa [y] using hW
  have hs : ∑ i, y i ∈ span ℝ (Set.range y) :=
    Submodule.sum_mem _ fun i _ => subset_span (Set.mem_range_self i)
  have ht := gram_det_cons_add y (z + e) _ hs
  rw [← hy] at ht
  rw [← gram_det_cons_eq_prod, ← gram_det_last_pair _ _ _ _ _ ha hb oa ob,
    gram_det_front_cycle, ht]
  exact gram_det_cons_le y (z + e)

section Averaging
variable {ι : Type*} [Fintype ι]

/-- (Q8) with the difference in squared lengths of the two sums kept explicit. -/
theorem displacement_identity (x : ι → E) (W e : E)
    (hW : W = (∑ i, x i) + e) :
    2 * ⟪∑ i, x i, e⟫ = ‖W‖ ^ 2 - ‖∑ i, x i‖ ^ 2 - ‖e‖ ^ 2 := by
  rw [hW, norm_add_sq_real]
  ring

/-- Uniform omission. The two possible sources of bin error are explicit, so this
also applies to a shell of nonzero width. Nonvanishing is used for the logarithm. -/
theorem log_omitted_sum_le (x : ι → E) (W e : E)
    (hW : W = (∑ i, x i) + e) (hne : ∀ i, x i + e ≠ 0) :
    2 * (∑ i, Real.log ‖x i + e‖) ≤
      (∑ i, (‖x i‖ ^ 2 - 1)) + (‖W‖ ^ 2 - ‖∑ i, x i‖ ^ 2) +
        ((Fintype.card ι : ℝ) - 1) * ‖e‖ ^ 2 := by
  calc
    _ ≤ ∑ i, ((‖x i‖ ^ 2 - 1) + 2 * ⟪x i, e⟫ + ‖e‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h := Real.log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr (hne i)) 2)
      rw [Real.log_pow, norm_add_sq_real] at h
      norm_num at h
      linarith
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
        displacement_identity x W e hW, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Equal lengths and unit sites yield the sharper factor `(k - 1) / (2k)` in front
of the squared displacement when averaging over the omitted index. -/
theorem log_omitted_average_le (x : ι → E) (W e : E)
    (hW : W = (∑ i, x i) + e) (hlen : ‖W‖ = ‖∑ i, x i‖)
    (hx : ∀ i, ‖x i‖ = 1) (hne : ∀ i, x i + e ≠ 0) :
    (∑ i, Real.log ‖x i + e‖) / (Fintype.card ι : ℝ) ≤
      ((Fintype.card ι : ℝ) - 1) * ‖e‖ ^ 2 / (2 * Fintype.card ι) := by
  have h := log_omitted_sum_le x W e hW hne
  simp only [hx, one_pow, sub_self, sum_const_zero, zero_add, hlen] at h
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- When the two sums have equal length, some site has nonpositive inner product
with the displacement. -/
theorem exists_nonpos_inner [Nonempty ι] (x : ι → E) (W e : E)
    (hW : W = (∑ i, x i) + e) (hlen : ‖W‖ = ‖∑ i, x i‖) :
    ∃ z, ⟪x z, e⟫ ≤ 0 := by
  have h := displacement_identity x W e hW
  rw [sum_inner, hlen, sub_self] at h
  by_contra! hpos
  have hsum : 0 < ∑ i, ⟪x i, e⟫ := sum_pos (fun i _ => hpos i) univ_nonempty
  linarith [sq_nonneg ‖e‖]

/-- Choosing the omitted site to remove the linear displacement cost. The
Gram matrix on the right is the principal minor deleting the chosen index. -/
theorem exists_omission_le (x : Fin (n + 1) → E) (W e : E)
    (hW : W = (∑ i, x i) + e) (hlen : ‖W‖ = ‖∑ i, x i‖) :
    ∃ z : Fin (n + 1), ⟪x z, e⟫ ≤ 0 ∧
      ‖W‖ ^ 2 * (∏ i : Fin n,
        ‖gramSchmidt ℝ (Fin.cons W (x ∘ z.succAbove)) i.succ‖ ^ 2) ≤
      (‖x z‖ ^ 2 + ‖e‖ ^ 2) * (gram ℝ (x ∘ z.succAbove)).det := by
  obtain ⟨z, hz⟩ := exists_nonpos_inner x W e hW hlen
  refine ⟨z, hz, ?_⟩
  have hdecomp : W = x z + e + ∑ i, (x ∘ z.succAbove) i := by
    rw [hW, Fin.sum_univ_succAbove x z, add_right_comm]
    rfl
  refine (target_gram_le _ _ _ _ hdecomp).trans ?_
  apply mul_le_mul_of_nonneg_right _ (posSemidef_gram ℝ _).det_nonneg
  rw [norm_add_sq_real]
  linarith

/-- A bound with no accumulated displacement loss. This applies in the units
of the short proof, with every signed site in the ball of radius `P`. -/
theorem exists_omission_radius (x : Fin (n + 1) → E) (W e : E) (P : ℝ)
    (hW : W = (∑ i, x i) + e) (hlen : ‖W‖ = ‖∑ i, x i‖) (hx : ∀ i, ‖x i‖ ≤ P) :
    ∃ z : Fin (n + 1),
      ‖W‖ ^ 2 * (∏ i : Fin n,
        ‖gramSchmidt ℝ (Fin.cons W (x ∘ z.succAbove)) i.succ‖ ^ 2) ≤
      (P ^ 2 + ‖e‖ ^ 2) * (P ^ 2) ^ n := by
  obtain ⟨z, _, hz⟩ := exists_omission_le x W e hW hlen
  refine ⟨z, hz.trans ?_⟩
  exact mul_le_mul (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hx z) 2) le_rfl)
    (gram_det_le_radius _ P (fun i => hx (z.succAbove i)))
    (posSemidef_gram ℝ _).det_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Averaging

end GaussianPacking

#print axioms GaussianPacking.target_gram_identity
#print axioms GaussianPacking.target_gram_le
#print axioms GaussianPacking.displacement_identity
#print axioms GaussianPacking.log_omitted_average_le
#print axioms GaussianPacking.exists_omission_le

#print axioms GaussianPacking.exists_omission_radius
#print axioms GaussianPacking.target_pair_le
#print axioms GaussianPacking.gram_det_last_pair

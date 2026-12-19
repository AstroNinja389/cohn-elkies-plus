/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 9–11, 52–56, 682–1005, 45972–46551, 22113–22322.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Chebyshev

set_option maxHeartbeats 800000

namespace MetricCodes
noncomputable section
instance numeralTwoAtLeast : Nat.AtLeastTwo 2 := ⟨by decide⟩

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
def sphericalEntropy (u : ℝ) : ℝ :=
  (1 + u) * Real.logb 2 (1 + u) - u * Real.logb 2 u

@[simp] theorem sphericalEntropy_zero : sphericalEntropy 0 = 0 := by
  simp [sphericalEntropy]
end
noncomputable section

open scoped BigOperators Matrix InnerProductSpace

structure ProjectionFamily (X : Type*) (D d : ℕ) where
  projection : X → Matrix (Fin D) (Fin D) ℝ
  symmetric : ∀ x, (projection x)ᵀ = projection x
  idempotent : ∀ x, projection x * projection x = projection x
  trace_eq : ∀ x, Matrix.trace (projection x) = (d : ℝ)

namespace ProjectionFamily

variable {X : Type*} {D d : ℕ}

def overlap (P : ProjectionFamily X D d) (x y : X) : ℝ :=
  Matrix.trace (P.projection x * P.projection y)

@[simp] theorem overlap_self (P : ProjectionFamily X D d) (x : X) :
    P.overlap x x = (d : ℝ) := by
  unfold overlap
  rw [P.idempotent x, P.trace_eq x]

theorem overlap_eq_trace_sq (P : ProjectionFamily X D d) (x y : X) :
    P.overlap x y =
      Matrix.trace
        ((P.projection x * P.projection y)ᴴ *
          (P.projection x * P.projection y)) := by
  unfold overlap
  rw [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    P.symmetric x, P.symmetric y]
  symm
  calc
    Matrix.trace
        ((P.projection y * P.projection x) *
          (P.projection x * P.projection y)) =
        Matrix.trace
          ((P.projection y * (P.projection x * P.projection x)) *
            P.projection y) := by
          congr 1
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace
          ((P.projection y * P.projection x) * P.projection y) := by
          rw [P.idempotent x]
    _ = Matrix.trace
          (P.projection y * (P.projection x * P.projection y)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace
          ((P.projection x * P.projection y) * P.projection y) := by
          exact Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          (P.projection x * (P.projection y * P.projection y)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace (P.projection x * P.projection y) := by
          rw [P.idempotent y]

theorem overlap_nonneg (P : ProjectionFamily X D d) (x y : X) :
    0 ≤ P.overlap x y := by
  rw [P.overlap_eq_trace_sq]
  exact
    (Matrix.posSemidef_conjTranspose_mul_self
      (P.projection x * P.projection y)).trace_nonneg

theorem sq_trace_le_dimension_mul_trace_sq
    (A : Matrix (Fin D) (Fin D) ℝ) :
    (Matrix.trace A) ^ 2 ≤
      (D : ℝ) * Matrix.trace (Aᵀ * A) := by
  classical
  have hdiag :
      (Matrix.trace A) ^ 2 ≤
        (D : ℝ) * ∑ i : Fin D, (A i i) ^ 2 := by
    simpa [Matrix.trace] using
      (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin D)))
        (f := fun i : Fin D => A i i))
  have hterm (i : Fin D) :
      (A i i) ^ 2 ≤ ∑ j : Fin D, (A i j) ^ 2 :=
    Finset.single_le_sum
      (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hsum :
      (∑ i : Fin D, (A i i) ^ 2) ≤
        ∑ i : Fin D, ∑ j : Fin D, (A i j) ^ 2 :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have htrace :
      Matrix.trace (Aᵀ * A) =
        ∑ i : Fin D, ∑ j : Fin D, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, pow_two]
    rw [Finset.sum_comm]
  calc
    (Matrix.trace A) ^ 2 ≤
        (D : ℝ) * ∑ i : Fin D, (A i i) ^ 2 := hdiag
    _ ≤ (D : ℝ) *
        (∑ i : Fin D, ∑ j : Fin D, (A i j) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D)
    _ = (D : ℝ) * Matrix.trace (Aᵀ * A) := by rw [htrace]

theorem sum_symmetric (P : ProjectionFamily X D d)
    (C : Finset X) :
    (∑ x ∈ C, P.projection x)ᵀ =
      ∑ x ∈ C, P.projection x := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  have h := congrFun (congrFun (P.symmetric x) i) j
  simpa [Matrix.transpose_apply] using h

theorem sum_overlap_eq_trace_mul_sum (P : ProjectionFamily X D d)
    (C : Finset X) :
    (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) =
      Matrix.trace
        ((∑ x ∈ C, P.projection x) *
          (∑ y ∈ C, P.projection y)) := by
  classical
  simp only [overlap, Matrix.trace_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem card_mul_rank_sq_le_dimension_mul_sum_overlap
    (P : ProjectionFamily X D d) (C : Finset X) :
    ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
      (D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) := by
  classical
  let A : Matrix (Fin D) (Fin D) ℝ :=
    ∑ x ∈ C, P.projection x
  have htrace : Matrix.trace A = (C.card : ℝ) * (d : ℝ) := by
    dsimp [A]
    simp [Matrix.trace_sum, P.trace_eq]
  have hsym : Aᵀ = A := P.sum_symmetric C
  have hcs := sq_trace_le_dimension_mul_trace_sq A
  rw [htrace, hsym, ← P.sum_overlap_eq_trace_mul_sum C] at hcs
  exact hcs

end ProjectionFamily

section Gram

variable {X E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_double_sum_nonneg (C : Finset X) (q : X → E) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ := by
  classical
  calc
    0 ≤ ⟪∑ x ∈ C, q x, ∑ x ∈ C, q x⟫_ℝ :=
      real_inner_self_nonneg
    _ = ∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ := by
      simp only [sum_inner, inner_sum]
      rw [Finset.sum_comm]

end Gram

section Certificate

variable {X E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D d : ℕ}

theorem projection_certificate_mul
    (P : ProjectionFamily X D d)
    (C : Finset X)
    (t : X → X → ℝ)
    (q : X → E)
    {s lam : ℝ}
    (hd : 0 < d)
    (hs : s < 1)
    (hgap : s < lam)
    (hdiag : ∀ x ∈ C, t x x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → t x y ≤ s)
    (hgram : ∀ x ∈ C, ∀ y ∈ C,
      ⟪q x, q y⟫_ℝ = (t x y - lam) * P.overlap x y) :
    (C.card : ℝ) * (lam - s) * (d : ℝ) ≤
      (1 - s) * (D : ℝ) := by
  classical
  let f : X → X → ℝ :=
    fun x y => (t x y - s) * P.overlap x y
  have hfeature (x : X) (hx : x ∈ C)
      (y : X) (hy : y ∈ C) :
      f x y =
        (lam - s) * P.overlap x y + ⟪q x, q y⟫_ℝ := by
    dsimp [f]
    rw [hgram x hx y hy]
    ring
  have hgram_nonneg :
      0 ≤ ∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ :=
    gram_double_sum_nonneg C q
  have hfeature_sum :
      (∑ x ∈ C, ∑ y ∈ C, f x y) =
        (lam - s) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) +
          (∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ) := by
    calc
      (∑ x ∈ C, ∑ y ∈ C, f x y) =
          ∑ x ∈ C, ∑ y ∈ C,
            ((lam - s) * P.overlap x y + ⟪q x, q y⟫_ℝ) := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y hy
              exact hfeature x hx y hy
      _ = (lam - s) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) +
          (∑ x ∈ C, ∑ y ∈ C, ⟪q x, q y⟫_ℝ) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlower :
      (lam - s) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) ≤
        ∑ x ∈ C, ∑ y ∈ C, f x y := by
    rw [hfeature_sum]
    exact le_add_of_nonneg_right hgram_nonneg
  have hrow (x : X) (hx : x ∈ C) :
      (∑ y ∈ C, f x y) ≤ (1 - s) * (d : ℝ) := by
    calc
      (∑ y ∈ C, f x y) ≤
          ∑ y ∈ C, if y = x then f x x else 0 := by
            apply Finset.sum_le_sum
            intro y hy
            by_cases hyx : y = x
            · subst y
              simp
            · have hnonpos : f x y ≤ 0 := by
                exact mul_nonpos_of_nonpos_of_nonneg
                  (sub_nonpos.mpr
                    (hsep x hx y hy (Ne.symm hyx)))
                  (P.overlap_nonneg x y)
              simpa [hyx] using hnonpos
      _ = f x x := by simp [hx]
      _ = (1 - s) * (d : ℝ) := by
        dsimp [f]
        rw [hdiag x hx, P.overlap_self x]
  have hupper :
      (∑ x ∈ C, ∑ y ∈ C, f x y) ≤
        (C.card : ℝ) * (1 - s) * (d : ℝ) := by
    calc
      (∑ x ∈ C, ∑ y ∈ C, f x y) ≤
          ∑ x ∈ C, (1 - s) * (d : ℝ) :=
            Finset.sum_le_sum (fun x hx => hrow x hx)
      _ = (C.card : ℝ) * (1 - s) * (d : ℝ) := by
        simp
        ring
  have hoverlap :
      ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
        (D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y) :=
    P.card_mul_rank_sq_le_dimension_mul_sum_overlap C
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hgap_pos : 0 < lam - s := sub_pos.mpr hgap
  have hmain :
      (lam - s) * ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
        (D : ℝ) * ((C.card : ℝ) * (1 - s) * (d : ℝ)) := by
    calc
      (lam - s) * ((C.card : ℝ) * (d : ℝ)) ^ 2 ≤
          (lam - s) *
            ((D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, P.overlap x y)) :=
              mul_le_mul_of_nonneg_left hoverlap hgap_pos.le
      _ = (D : ℝ) *
          ((lam - s) *
            (∑ x ∈ C, ∑ y ∈ C, P.overlap x y)) := by ring
      _ ≤ (D : ℝ) * (∑ x ∈ C, ∑ y ∈ C, f x y) :=
        mul_le_mul_of_nonneg_left hlower hD
      _ ≤ (D : ℝ) *
          ((C.card : ℝ) * (1 - s) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hupper hD
  by_cases hC : C.Nonempty
  · have hcard : 0 < (C.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hC
    have hrank : 0 < (d : ℝ) := by exact_mod_cast hd
    have hcancel :
        ((C.card : ℝ) * (d : ℝ)) *
            ((C.card : ℝ) * (lam - s) * (d : ℝ)) ≤
          ((C.card : ℝ) * (d : ℝ)) *
            ((1 - s) * (D : ℝ)) := by
      calc
        ((C.card : ℝ) * (d : ℝ)) *
            ((C.card : ℝ) * (lam - s) * (d : ℝ)) =
            (lam - s) * ((C.card : ℝ) * (d : ℝ)) ^ 2 := by ring
        _ ≤ (D : ℝ) *
            ((C.card : ℝ) * (1 - s) * (d : ℝ)) := hmain
        _ = ((C.card : ℝ) * (d : ℝ)) *
            ((1 - s) * (D : ℝ)) := by ring
    exact le_of_mul_le_mul_left hcancel (mul_pos hcard hrank)
  · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst C
    simpa using
      (mul_nonneg (sub_nonneg.mpr hs.le) (Nat.cast_nonneg D))

theorem projection_certificate
    (P : ProjectionFamily X D d)
    (C : Finset X)
    (t : X → X → ℝ)
    (q : X → E)
    {s lam : ℝ}
    (hd : 0 < d)
    (hs : s < 1)
    (hgap : s < lam)
    (hdiag : ∀ x ∈ C, t x x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → t x y ≤ s)
    (hgram : ∀ x ∈ C, ∀ y ∈ C,
      ⟪q x, q y⟫_ℝ = (t x y - lam) * P.overlap x y) :
    (C.card : ℝ) ≤
      ((1 - s) / (lam - s)) * ((D : ℝ) / (d : ℝ)) := by
  have hrank : 0 < (d : ℝ) := by exact_mod_cast hd
  have hgap_pos : 0 < lam - s := sub_pos.mpr hgap
  have hmul :=
    projection_certificate_mul P C t q hd hs hgap hdiag hsep hgram
  have hdiv :
      (C.card : ℝ) * (d : ℝ) ≤
        ((1 - s) * (D : ℝ)) / (lam - s) := by
    apply (le_div_iff₀ hgap_pos).2
    calc
      ((C.card : ℝ) * (d : ℝ)) * (lam - s) =
          (C.card : ℝ) * (lam - s) * (d : ℝ) := by ring
      _ ≤ (1 - s) * (D : ℝ) := hmul
  calc
    (C.card : ℝ) ≤
        (((1 - s) / (lam - s)) * (D : ℝ)) / (d : ℝ) := by
          apply (le_div_iff₀ hrank).2
          calc
            (C.card : ℝ) * (d : ℝ) ≤
                ((1 - s) * (D : ℝ)) / (lam - s) := hdiv
            _ = ((1 - s) / (lam - s)) * (D : ℝ) := by ring
    _ = ((1 - s) / (lam - s)) * ((D : ℝ) / (d : ℝ)) := by ring

end Certificate

end
noncomputable section

open scoped BigOperators Matrix InnerProductSpace

namespace HigherProjectionGraph

variable {I X : Type*} [Fintype I] [DecidableEq I]

structure Data (I X : Type*) [Fintype I] [DecidableEq I]
    (D d Q : ℕ) where
  dimension : I → ℕ
  dimension_pos : ∀ i, 0 < dimension i
  block : I → Matrix (Fin D) (Fin D) ℝ
  block_symmetric : ∀ i, (block i)ᵀ = block i
  block_idempotent : ∀ i, block i * block i = block i
  block_orthogonal : ∀ i j, i ≠ j → block i * block j = 0
  block_complete : (∑ i, block i) = 1
  block_trace : ∀ i, Matrix.trace (block i) = (dimension i : ℝ)
  fibre : I → X → Matrix (Fin D) (Fin d) ℝ
  fibre_isometry : ∀ i x, (fibre i x)ᵀ * fibre i x = 1
  fibre_support : ∀ i x, block i * fibre i x = fibre i x
  correlation : X → X → ℝ
  axis : X → Matrix (Fin Q) (Fin D) ℝ
  axis_inner : ∀ x y,
    (axis x)ᵀ * axis y = correlation x y • (1 : Matrix (Fin D) (Fin D) ℝ)
  probability : I → I → ℝ
  probability_nonneg : ∀ target source, 0 ≤ probability target source
  balance : ∀ target source,
    (dimension target : ℝ) * probability target source =
      (dimension source : ℝ) * probability source target
  channel : I → I → Matrix (Fin Q) (Fin D) ℝ
  channel_isometry : ∀ target source,
    (channel target source)ᵀ * channel target source =
      if 0 < probability target source then block source else 0
  channel_orthogonal : ∀ target source target' source',
    (target, source) ≠ (target', source') →
      (channel target source)ᵀ * channel target' source' = 0
  channel_axis : ∀ target source j x,
    (channel target source)ᵀ * axis x * fibre j x =
      if target = j then
        Real.sqrt (probability target source) • fibre source x
      else 0
  eigenvalue : ℝ
  eigenvalue_pos : 0 < eigenvalue
  eigenvector : I → ℝ
  eigenvector_pos : ∀ i, 0 < eigenvector i
  eigenvector_unit : (∑ i, eigenvector i ^ 2) = 1
  eigenvector_equation : ∀ i,
    (∑ j, Real.sqrt (probability i j * probability j i) * eigenvector j) =
      eigenvalue * eigenvector i

namespace Data

variable {D d Q : ℕ} (A : Data I X D d Q)

def weight (i : I) : ℝ :=
  Real.sqrt (A.dimension i : ℝ) * A.eigenvector i

theorem weight_pos (i : I) : 0 < A.weight i := by
  exact mul_pos
    (Real.sqrt_pos.2 (by exact_mod_cast A.dimension_pos i))
    (A.eigenvector_pos i)

def normalization : ℝ := ∑ i, A.weight i

theorem normalization_pos [Nonempty I] : 0 < A.normalization := by
  unfold normalization
  exact Finset.sum_pos (fun i _ => A.weight_pos i) Finset.univ_nonempty

theorem sqrt_dimension_mul_symmetric_edge (target source : I) :
    Real.sqrt (A.dimension source : ℝ) *
        Real.sqrt
          (A.probability source target * A.probability target source) =
      A.probability target source * Real.sqrt (A.dimension target : ℝ) := by
  have hs : 0 ≤ (A.dimension source : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (A.dimension target : ℝ) := Nat.cast_nonneg _
  have hpst := A.probability_nonneg source target
  have hpts := A.probability_nonneg target source
  have hsquare :
      (Real.sqrt (A.dimension source : ℝ) *
        Real.sqrt
          (A.probability source target * A.probability target source)) ^ 2 =
      (A.probability target source *
        Real.sqrt (A.dimension target : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs,
      Real.sq_sqrt (mul_nonneg hpst hpts),
      mul_pow, Real.sq_sqrt ht]
    have hb := A.balance target source
    nlinarith
  nlinarith [Real.sqrt_nonneg (A.dimension source : ℝ),
    Real.sqrt_nonneg
      (A.probability source target * A.probability target source),
    Real.sqrt_nonneg (A.dimension target : ℝ),
    mul_nonneg hpts (Real.sqrt_nonneg (A.dimension target : ℝ)),
    mul_nonneg (Real.sqrt_nonneg (A.dimension source : ℝ))
      (Real.sqrt_nonneg
        (A.probability source target * A.probability target source))]

theorem weighted_eigenvector_equation (source : I) :
    (∑ target, A.probability target source * A.weight target) =
      A.eigenvalue * A.weight source := by
  calc
    (∑ target, A.probability target source * A.weight target) =
        ∑ target,
          Real.sqrt (A.dimension source : ℝ) *
            (Real.sqrt
              (A.probability source target *
                A.probability target source) * A.eigenvector target) := by
          apply Finset.sum_congr rfl
          intro target _
          change
            A.probability target source *
                (Real.sqrt (A.dimension target : ℝ) *
                  A.eigenvector target) = _
          calc
            A.probability target source *
                (Real.sqrt (A.dimension target : ℝ) *
                  A.eigenvector target) =
                (A.probability target source *
                  Real.sqrt (A.dimension target : ℝ)) *
                    A.eigenvector target := by ring
            _ = (Real.sqrt (A.dimension source : ℝ) *
                  Real.sqrt
                    (A.probability source target *
                      A.probability target source)) *
                    A.eigenvector target := by
                  rw [A.sqrt_dimension_mul_symmetric_edge target source]
            _ = _ := by ring
    _ = Real.sqrt (A.dimension source : ℝ) *
          (∑ target,
            Real.sqrt
              (A.probability source target *
                A.probability target source) * A.eigenvector target) := by
          rw [Finset.mul_sum]
    _ = A.eigenvalue * A.weight source := by
          rw [A.eigenvector_equation source]
          change
            Real.sqrt (A.dimension source : ℝ) *
                (A.eigenvalue * A.eigenvector source) =
              A.eigenvalue *
                (Real.sqrt (A.dimension source : ℝ) *
                  A.eigenvector source)
          ring

def amplitude (i : I) : ℝ :=
  Real.sqrt (A.weight i / A.normalization)

theorem amplitude_pos [Nonempty I] (i : I) : 0 < A.amplitude i := by
  unfold amplitude
  exact Real.sqrt_pos.2
    (div_pos (A.weight_pos i) A.normalization_pos)

theorem amplitude_sq [Nonempty I] (i : I) :
    A.amplitude i ^ 2 = A.weight i / A.normalization := by
  unfold amplitude
  exact Real.sq_sqrt
    (div_nonneg (A.weight_pos i).le A.normalization_pos.le)

theorem amplitude_sq_sum [Nonempty I] :
    (∑ i, A.amplitude i ^ 2) = 1 := by
  simp_rw [A.amplitude_sq]
  rw [← Finset.sum_div]
  exact div_self A.normalization_pos.ne'

theorem amplitude_eigenvector_equation [Nonempty I] (source : I) :
    (∑ target,
      A.probability target source * A.amplitude target ^ 2) =
      A.eigenvalue * A.amplitude source ^ 2 := by
  simp_rw [A.amplitude_sq]
  calc
    (∑ target,
      A.probability target source *
        (A.weight target / A.normalization)) =
        (∑ target, A.probability target source * A.weight target) /
          A.normalization := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro target _
            ring
    _ = A.eigenvalue * (A.weight source / A.normalization) := by
          rw [A.weighted_eigenvector_equation source]
          ring

theorem fibre_orthogonal {i j : I} (hij : i ≠ j) (x y : X) :
    (A.fibre i x)ᵀ * A.fibre j y = 0 := by
  have hleft : (A.fibre i x)ᵀ * A.block i = (A.fibre i x)ᵀ := by
    have h := congrArg Matrix.transpose (A.fibre_support i x)
    simpa [Matrix.transpose_mul, A.block_symmetric i] using h
  calc
    (A.fibre i x)ᵀ * A.fibre j y =
        ((A.fibre i x)ᵀ * A.block i) *
          (A.block j * A.fibre j y) := by
            rw [hleft, A.fibre_support j y]
    _ = (A.fibre i x)ᵀ *
          ((A.block i * A.block j) * A.fibre j y) := by
            simp only [Matrix.mul_assoc]
    _ = 0 := by rw [A.block_orthogonal i j hij]; simp

def combinedFibre (x : X) : Matrix (Fin D) (Fin d) ℝ :=
  ∑ i, A.amplitude i • A.fibre i x

private theorem weighted_matrix_transpose_mul_metriccodes2_81758290
    {ι m n : Type*} [Fintype ι] [Fintype m]
    (c e : ι → ℝ) (U V : ι → Matrix m n ℝ) :
    (∑ i, c i • U i)ᵀ * (∑ j, e j • V j) =
      ∑ i, ∑ j, (c i * e j) • ((U i)ᵀ * V j) := by
  classical
  simp only [Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem combinedFibre_isometry [Nonempty I] (x : X) :
    (A.combinedFibre x)ᵀ * A.combinedFibre x = 1 := by
  classical
  unfold combinedFibre
  rw [weighted_matrix_transpose_mul_metriccodes2_81758290]
  have hcross (i j : I) :
      (A.fibre i x)ᵀ * A.fibre j x =
        if i = j then 1 else 0 := by
    split_ifs with h
    · subst j
      exact A.fibre_isometry i x
    · exact A.fibre_orthogonal h x x
  simp_rw [hcross]
  simp only [smul_ite, smul_zero]
  have hsum := A.amplitude_sq_sum
  simpa [pow_two, ← Finset.sum_smul] using
    congrArg (fun r : ℝ => r • (1 : Matrix (Fin d) (Fin d) ℝ)) hsum

def combinedProjection (x : X) : Matrix (Fin D) (Fin D) ℝ :=
  A.combinedFibre x * (A.combinedFibre x)ᵀ

theorem combinedProjection_symmetric (x : X) :
    (A.combinedProjection x)ᵀ = A.combinedProjection x := by
  simp [combinedProjection, Matrix.transpose_mul]

theorem combinedProjection_idempotent [Nonempty I] (x : X) :
    A.combinedProjection x * A.combinedProjection x =
      A.combinedProjection x := by
  unfold combinedProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A.combinedFibre x)ᵀ,
    A.combinedFibre_isometry x]
  simp

theorem combinedProjection_trace [Nonempty I] (x : X) :
    Matrix.trace (A.combinedProjection x) = (d : ℝ) := by
  unfold combinedProjection
  rw [Matrix.trace_mul_comm, A.combinedFibre_isometry x,
    Matrix.trace_one]
  simp

def projectionFamily [Nonempty I] : MetricCodes.ProjectionFamily X D d where
  projection := A.combinedProjection
  symmetric := A.combinedProjection_symmetric
  idempotent := A.combinedProjection_idempotent
  trace_eq := A.combinedProjection_trace

def edgeCoefficient [Nonempty I] (target source : I) : ℝ :=
  Real.sqrt (A.probability target source) * A.amplitude target /
    (Real.sqrt A.eigenvalue * A.amplitude source)

theorem edgeCoefficient_sq [Nonempty I] (target source : I) :
    A.edgeCoefficient target source ^ 2 =
      A.probability target source * A.amplitude target ^ 2 /
        (A.eigenvalue * A.amplitude source ^ 2) := by
  unfold edgeCoefficient
  rw [div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (A.probability_nonneg target source),
    Real.sq_sqrt A.eigenvalue_pos.le]

theorem edgeCoefficient_sq_sum [Nonempty I] (source : I) :
    (∑ target, A.edgeCoefficient target source ^ 2) = 1 := by
  simp_rw [A.edgeCoefficient_sq]
  rw [← Finset.sum_div, A.amplitude_eigenvector_equation]
  exact div_self
    (mul_ne_zero A.eigenvalue_pos.ne'
      (pow_ne_zero _ (A.amplitude_pos source).ne'))

def assembledChannel [Nonempty I] : Matrix (Fin Q) (Fin D) ℝ :=
  ∑ e : I × I, A.edgeCoefficient e.1 e.2 • A.channel e.1 e.2

theorem edgeCoefficient_smul_channelGram [Nonempty I]
    (target source : I) :
    (A.edgeCoefficient target source ^ 2) •
      (if 0 < A.probability target source then A.block source else 0) =
        (A.edgeCoefficient target source ^ 2) • A.block source := by
  split_ifs with hp
  · rfl
  · have hzero : A.probability target source = 0 :=
      le_antisymm (le_of_not_gt hp)
        (A.probability_nonneg target source)
    simp [edgeCoefficient, hzero]

theorem assembledChannel_isometry [Nonempty I] :
    (A.assembledChannel)ᵀ * A.assembledChannel =
      (1 : Matrix (Fin D) (Fin D) ℝ) := by
  classical
  unfold assembledChannel
  rw [weighted_matrix_transpose_mul_metriccodes2_81758290]
  have hcross (e f : I × I) :
      (A.channel e.1 e.2)ᵀ * A.channel f.1 f.2 =
        if e = f then
          if 0 < A.probability e.1 e.2 then A.block e.2 else 0
        else 0 := by
    by_cases hef : e = f
    · subst f
      simp [A.channel_isometry]
    · simp [hef,
        A.channel_orthogonal e.1 e.2 f.1 f.2
          (by simpa using hef)]
  simp_rw [hcross]
  simp only [smul_ite, smul_zero]
  simp only [Fintype.sum_ite_eq]
  have hedge (target source : I) :
      (if 0 < A.probability target source then
        (A.edgeCoefficient target source ^ 2) • A.block source
      else 0) =
        (A.edgeCoefficient target source ^ 2) • A.block source := by
    simpa [smul_ite] using
      A.edgeCoefficient_smul_channelGram target source
  simp_rw [← pow_two, hedge]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    (∑ source, ∑ target,
      A.edgeCoefficient target source ^ 2 • A.block source) =
        ∑ source,
          (∑ target, A.edgeCoefficient target source ^ 2) •
            A.block source := by
              simp_rw [Finset.sum_smul]
    _ = ∑ source, A.block source := by
          simp_rw [A.edgeCoefficient_sq_sum, one_smul]
    _ = 1 := A.block_complete

theorem edgeCoefficient_axis_scalar [Nonempty I]
    (target source : I) :
    A.edgeCoefficient target source * A.amplitude target *
        Real.sqrt (A.probability target source) =
      A.probability target source * A.amplitude target ^ 2 /
        (Real.sqrt A.eigenvalue * A.amplitude source) := by
  unfold edgeCoefficient
  have hp := A.probability_nonneg target source
  have he : Real.sqrt A.eigenvalue ≠ 0 :=
    (Real.sqrt_pos.2 A.eigenvalue_pos).ne'
  have ha : A.amplitude source ≠ 0 :=
    (A.amplitude_pos source).ne'
  field_simp
  nlinarith [Real.sq_sqrt hp]

theorem edgeCoefficient_axis_sum [Nonempty I] (source : I) :
    (∑ target,
      A.edgeCoefficient target source * A.amplitude target *
        Real.sqrt (A.probability target source)) =
      Real.sqrt A.eigenvalue * A.amplitude source := by
  simp_rw [A.edgeCoefficient_axis_scalar]
  rw [← Finset.sum_div, A.amplitude_eigenvector_equation]
  have he : Real.sqrt A.eigenvalue ≠ 0 :=
    (Real.sqrt_pos.2 A.eigenvalue_pos).ne'
  have ha : A.amplitude source ≠ 0 :=
    (A.amplitude_pos source).ne'
  field_simp
  nlinarith [Real.sq_sqrt A.eigenvalue_pos.le]

theorem assembledChannel_axis [Nonempty I] (x : X) :
    (A.assembledChannel)ᵀ * A.axis x * A.combinedFibre x =
      Real.sqrt A.eigenvalue • A.combinedFibre x := by
  classical
  unfold assembledChannel combinedFibre
  simp only [Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  simp_rw [A.channel_axis]
  simp only [smul_ite, smul_zero]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [smul_ite, smul_zero]
  calc
    (∑ target, ∑ j, ∑ source,
        if target = j then
          A.amplitude j •
            (A.edgeCoefficient target source *
              Real.sqrt (A.probability target source)) •
                A.fibre source x
        else 0) =
        ∑ target, ∑ source,
          (A.amplitude target *
            (A.edgeCoefficient target source *
              Real.sqrt (A.probability target source))) •
                A.fibre source x := by
          apply Finset.sum_congr rfl
          intro target _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro source _
          simp [smul_smul]
    _ = ∑ source,
          (Real.sqrt A.eigenvalue * A.amplitude source) •
            A.fibre source x := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro source _
          rw [← Finset.sum_smul]
          congr 1
          calc
            (∑ target,
              A.amplitude target *
                (A.edgeCoefficient target source *
                  Real.sqrt (A.probability target source))) =
                ∑ target,
                  A.edgeCoefficient target source * A.amplitude target *
                    Real.sqrt (A.probability target source) := by
                    apply Finset.sum_congr rfl
                    intro target _
                    ring
            _ = _ := A.edgeCoefficient_axis_sum source

theorem assembledChannel_axis_projection [Nonempty I] (x : X) :
    (A.assembledChannel)ᵀ * A.axis x * A.combinedProjection x =
      Real.sqrt A.eigenvalue • A.combinedProjection x := by
  unfold combinedProjection
  rw [← Matrix.mul_assoc,
    A.assembledChannel_axis x, Matrix.smul_mul]

theorem projection_axis_transpose_assembled [Nonempty I] (x : X) :
    A.combinedProjection x * (A.axis x)ᵀ * A.assembledChannel =
      Real.sqrt A.eigenvalue • A.combinedProjection x := by
  have h := congrArg Matrix.transpose
    (A.assembledChannel_axis_projection x)
  simpa [Matrix.transpose_mul,
    A.combinedProjection_symmetric x, Matrix.mul_assoc] using h

def lift [Nonempty I] (x : X) : Matrix (Fin Q) (Fin D) ℝ :=
  A.axis x * A.combinedProjection x

def bulk [Nonempty I] (x : X) : Matrix (Fin Q) (Fin D) ℝ :=
  A.assembledChannel * A.combinedProjection x

def remainder [Nonempty I] (x : X) : Matrix (Fin Q) (Fin D) ℝ :=
  A.lift x - Real.sqrt A.eigenvalue • A.bulk x

theorem lift_transpose_mul_lift [Nonempty I] (x y : X) :
    (A.lift x)ᵀ * A.lift y =
      A.correlation x y •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold lift
  rw [Matrix.transpose_mul, A.combinedProjection_symmetric x,
    Matrix.mul_assoc, ← Matrix.mul_assoc (A.axis x)ᵀ,
    A.axis_inner x y]
  simp

theorem bulk_transpose_mul_bulk [Nonempty I] (x y : X) :
    (A.bulk x)ᵀ * A.bulk y =
      A.combinedProjection x * A.combinedProjection y := by
  unfold bulk
  rw [Matrix.transpose_mul, A.combinedProjection_symmetric x,
    Matrix.mul_assoc,
    ← Matrix.mul_assoc (A.assembledChannel)ᵀ,
    A.assembledChannel_isometry]
  simp

theorem lift_transpose_mul_bulk [Nonempty I] (x y : X) :
    (A.lift x)ᵀ * A.bulk y =
      Real.sqrt A.eigenvalue •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold lift bulk
  calc
    (A.axis x * A.combinedProjection x)ᵀ *
        (A.assembledChannel * A.combinedProjection y) =
      (A.combinedProjection x * (A.axis x)ᵀ *
        A.assembledChannel) * A.combinedProjection y := by
          simp [Matrix.transpose_mul,
            A.combinedProjection_symmetric x, Matrix.mul_assoc]
    _ = _ := by
      rw [A.projection_axis_transpose_assembled x,
        Matrix.smul_mul]

theorem bulk_transpose_mul_lift [Nonempty I] (x y : X) :
    (A.bulk x)ᵀ * A.lift y =
      Real.sqrt A.eigenvalue •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold bulk lift
  calc
    (A.assembledChannel * A.combinedProjection x)ᵀ *
        (A.axis y * A.combinedProjection y) =
      A.combinedProjection x *
        ((A.assembledChannel)ᵀ * A.axis y *
          A.combinedProjection y) := by
          simp [Matrix.transpose_mul,
            A.combinedProjection_symmetric x, Matrix.mul_assoc]
    _ = _ := by
      rw [A.assembledChannel_axis_projection y,
        Matrix.mul_smul]

theorem remainder_transpose_mul [Nonempty I] (x y : X) :
    (A.remainder x)ᵀ * A.remainder y =
      (A.correlation x y - A.eigenvalue) •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold remainder
  simp only [Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul]
  rw [A.lift_transpose_mul_lift x y,
    A.lift_transpose_mul_bulk x y,
    A.bulk_transpose_mul_lift x y,
    A.bulk_transpose_mul_bulk x y]
  have hroot := Real.sq_sqrt A.eigenvalue_pos.le
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    A.correlation x y *
          (A.combinedProjection x * A.combinedProjection y) i j -
        Real.sqrt A.eigenvalue *
          (Real.sqrt A.eigenvalue *
            (A.combinedProjection x * A.combinedProjection y) i j) -
        Real.sqrt A.eigenvalue *
          (Real.sqrt A.eigenvalue *
              (A.combinedProjection x * A.combinedProjection y) i j -
            Real.sqrt A.eigenvalue *
              (A.combinedProjection x * A.combinedProjection y) i j) =
        (A.correlation x y - Real.sqrt A.eigenvalue ^ 2) *
          (A.combinedProjection x * A.combinedProjection y) i j := by ring
    _ = _ := by rw [hroot]

def matrixFeature (M : Matrix (Fin Q) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin Q × Fin D) :=
  WithLp.toLp 2 (fun i : Fin Q × Fin D => M i.1 i.2)

theorem matrixFeature_inner (M N : Matrix (Fin Q) (Fin D) ℝ) :
    ⟪matrixFeature M, matrixFeature N⟫_ℝ =
      Matrix.trace (Mᵀ * N) := by
  rw [PiLp.inner_apply]
  simp only [matrixFeature, WithLp.ofLp_toLp, Real.inner_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

def remainderFeature [Nonempty I] (x : X) :
    EuclideanSpace ℝ (Fin Q × Fin D) :=
  matrixFeature (A.remainder x)

theorem remainderFeature_inner [Nonempty I] (x y : X) :
    ⟪A.remainderFeature x, A.remainderFeature y⟫_ℝ =
      (A.correlation x y - A.eigenvalue) *
        (A.projectionFamily).overlap x y := by
  unfold remainderFeature
  rw [matrixFeature_inner, A.remainder_transpose_mul]
  simp [MetricCodes.ProjectionFamily.overlap,
    projectionFamily, Matrix.trace_smul]

theorem ambientDimension_eq_sum :
    (D : ℝ) = ∑ i, (A.dimension i : ℝ) := by
  have h := congrArg Matrix.trace A.block_complete
  simpa [Matrix.trace_sum, A.block_trace] using h.symm

theorem code_bound [Nonempty I]
    (C : Finset X) {s : ℝ}
    (hd : 0 < d)
    (hs : s < 1)
    (hgap : s < A.eigenvalue)
    (hdiag : ∀ x ∈ C, A.correlation x x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C,
      x ≠ y → A.correlation x y ≤ s) :
    (C.card : ℝ) ≤
      ((1 - s) / (A.eigenvalue - s)) *
        ((∑ i, (A.dimension i : ℝ)) / (d : ℝ)) := by
  have h := MetricCodes.projection_certificate
    A.projectionFamily C A.correlation A.remainderFeature
    hd hs hgap hdiag hsep
    (fun x _ y _ => A.remainderFeature_inner x y)
  rw [A.ambientDimension_eq_sum] at h
  exact h

end Data

end HigherProjectionGraph

end
namespace Spherical
noncomputable section

open scoped BigOperators

namespace HigherHierarchy

def quadraticCoordinate (u : ℝ) : ℝ := u * (1 + u)

def spectralAtom (u : ℝ) : ℝ :=
  Real.sqrt (quadraticCoordinate u) / (1 + 2 * u)

def Interlacing {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : Prop :=
  0 ≤ a (Fin.last r) ∧
    ∀ i : Fin r, a i.castSucc > b i ∧ b i > a i.succ

def lagrangeNumerator {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (ℓ : Fin (r + 1)) : ℝ :=
  ∏ m : Fin r, (quadraticCoordinate (a ℓ) - quadraticCoordinate (b m))

def lagrangeDenominator {r : ℕ}
    (a : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) : ℝ :=
  ∏ m : Fin r,
    (quadraticCoordinate (a ℓ) - quadraticCoordinate (a (ℓ.succAbove m)))

def lagrangeWeight {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (ℓ : Fin (r + 1)) : ℝ :=
  lagrangeNumerator a b ℓ / lagrangeDenominator a ℓ

def Gamma {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  ∑ ℓ : Fin (r + 1), lagrangeWeight a b ℓ * spectralAtom (a ℓ)

def Phi {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  (∑ ℓ : Fin (r + 1), MetricCodes.sphericalEntropy (a ℓ)) -
    ∑ m : Fin r, MetricCodes.sphericalEntropy (b m)

theorem Interlacing.strictAnti_ambient {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) : StrictAnti a := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  exact (h.2 i).2.trans (h.2 i).1

theorem Interlacing.ambient_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin (r + 1)) : 0 ≤ a i := by
  exact h.1.trans (h.strictAnti_ambient.antitone i.le_last)

theorem Interlacing.stabilizer_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) : 0 < b i :=
  (h.ambient_nonneg i.succ).trans_lt (h.2 i).2

theorem quadraticCoordinate_strictMonoOn :
    StrictMonoOn quadraticCoordinate (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  dsimp [quadraticCoordinate]
  nlinarith [mul_pos (sub_pos.mpr hxy) (by linarith : 0 < 1 + x + y)]

theorem Interlacing.quadratic_injective {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    Function.Injective (fun i => quadraticCoordinate (a i)) := by
  intro i j hij
  apply h.strictAnti_ambient.injective
  exact quadraticCoordinate_strictMonoOn.injOn
    (h.ambient_nonneg i) (h.ambient_nonneg j) hij

theorem lagrangeDenominator_eq_prod_erase {r : ℕ}
    (a : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    lagrangeDenominator a ℓ =
      ∏ j ∈ Finset.univ.erase ℓ,
        (quadraticCoordinate (a ℓ) - quadraticCoordinate (a j)) := by
  unfold lagrangeDenominator
  classical
  refine Finset.prod_bij (fun j _ => ℓ.succAbove j)
    (fun j _ => ?_) (fun i _ j _ hij => ?_) (fun j hj => ?_)
    (fun _ _ => rfl)
  · simp [Fin.succAbove_ne]
  · exact Fin.succAbove_right_injective hij
  · obtain ⟨hj', _⟩ := Finset.mem_erase.mp hj
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨i, Finset.mem_univ i, hi⟩

theorem Interlacing.lagrangeDenominator_ne_zero {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) :
    lagrangeDenominator a ℓ ≠ 0 := by
  unfold lagrangeDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact sub_ne_zero.mpr
    (fun heq => Fin.ne_succAbove ℓ i (h.quadratic_injective heq))

theorem Interlacing.lagrangeFactor_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) (m : Fin r) :
    0 < (quadraticCoordinate (a ℓ) - quadraticCoordinate (b m)) /
      (quadraticCoordinate (a ℓ) -
        quadraticCoordinate (a (ℓ.succAbove m))) := by
  by_cases hm : m.castSucc < ℓ
  · rw [Fin.succAbove_of_castSucc_lt ℓ m hm]
    have hmiddle : a ℓ < b m := by
      exact
        (h.strictAnti_ambient.antitone (Fin.castSucc_lt_iff_succ_le.mp hm)).trans_lt
          (h.2 m).2
    have hleft :
        quadraticCoordinate (a ℓ) < quadraticCoordinate (b m) :=
      quadraticCoordinate_strictMonoOn (h.ambient_nonneg ℓ)
        (h.stabilizer_pos m).le hmiddle
    have hright :
        quadraticCoordinate (a ℓ) <
          quadraticCoordinate (a m.castSucc) :=
      quadraticCoordinate_strictMonoOn (h.ambient_nonneg ℓ)
        (h.ambient_nonneg m.castSucc) (h.strictAnti_ambient hm)
    exact div_pos_of_neg_of_neg (sub_neg.mpr hleft) (sub_neg.mpr hright)
  · have hm' : ℓ ≤ m.castSucc := le_of_not_gt hm
    rw [Fin.succAbove_of_le_castSucc ℓ m hm']
    have hmiddle : b m < a ℓ := by
      exact (h.2 m).1.trans_le (h.strictAnti_ambient.antitone hm')
    have hleft :
        quadraticCoordinate (b m) < quadraticCoordinate (a ℓ) :=
      quadraticCoordinate_strictMonoOn (h.stabilizer_pos m).le
        (h.ambient_nonneg ℓ) hmiddle
    have hright :
        quadraticCoordinate (a m.succ) < quadraticCoordinate (a ℓ) :=
      quadraticCoordinate_strictMonoOn (h.ambient_nonneg m.succ)
        (h.ambient_nonneg ℓ)
        (h.strictAnti_ambient (Fin.le_castSucc_iff.mp hm'))
    exact div_pos (sub_pos.mpr hleft) (sub_pos.mpr hright)

theorem Interlacing.lagrangeWeight_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) :
    0 < lagrangeWeight a b ℓ := by
  unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_pos fun i _ => h.lagrangeFactor_pos ℓ i

theorem Interlacing.lagrangeWeight_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) :
    0 ≤ lagrangeWeight a b ℓ := (h.lagrangeWeight_pos ℓ).le

def stabilizerPolynomial {r : ℕ} (b : Fin r → ℝ) : Polynomial ℝ :=
  ∏ m : Fin r, (Polynomial.X - Polynomial.C (quadraticCoordinate (b m)))

theorem stabilizerPolynomial_monic {r : ℕ} (b : Fin r → ℝ) :
    (stabilizerPolynomial b).Monic := by
  exact Polynomial.monic_prod_X_sub_C
    (fun m : Fin r => quadraticCoordinate (b m)) Finset.univ

theorem stabilizerPolynomial_natDegree {r : ℕ} (b : Fin r → ℝ) :
    (stabilizerPolynomial b).natDegree = r := by
  simp [stabilizerPolynomial,
    Polynomial.natDegree_finsetProd_X_sub_C_eq_card]

theorem stabilizerPolynomial_eval {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (ℓ : Fin (r + 1)) :
    (stabilizerPolynomial b).eval (quadraticCoordinate (a ℓ)) =
      lagrangeNumerator a b ℓ := by
  unfold stabilizerPolynomial lagrangeNumerator
  rw [Polynomial.eval_prod]
  simp

theorem Interlacing.sum_lagrangeWeight {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    (∑ ℓ : Fin (r + 1), lagrangeWeight a b ℓ) = 1 := by
  classical
  let P : Polynomial ℝ := stabilizerPolynomial b
  have hmonic : P.Monic := stabilizerPolynomial_monic b
  have hdegree : P.natDegree = r := stabilizerPolynomial_natDegree b
  have hdegree' :
      P.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdegree]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact_mod_cast Nat.lt_succ_self r
  have hlagrange := Lagrange.coeff_eq_sum
    (s := (Finset.univ : Finset (Fin (r + 1))))
    (v := fun ℓ : Fin (r + 1) => quadraticCoordinate (a ℓ))
    (P := P) h.quadratic_injective.injOn hdegree'
  have hcoeff : P.coeff r = 1 := by
    simpa [hdegree] using hmonic.coeff_natDegree
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    hcoeff] at hlagrange
  symm
  calc
    1 = ∑ ℓ : Fin (r + 1),
        P.eval (quadraticCoordinate (a ℓ)) /
          ∏ j ∈ Finset.univ.erase ℓ,
            (quadraticCoordinate (a ℓ) - quadraticCoordinate (a j)) := by
          simpa using hlagrange
    _ = ∑ ℓ : Fin (r + 1), lagrangeWeight a b ℓ := by
          apply Finset.sum_congr rfl
          intro ℓ _
          rw [lagrangeWeight, lagrangeDenominator_eq_prod_erase,
            ← stabilizerPolynomial_eval]

theorem spectralAtom_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ spectralAtom u := by
  unfold spectralAtom quadraticCoordinate
  positivity

#print axioms spectralAtom_nonneg

end HigherHierarchy
end
end Spherical
end MetricCodes

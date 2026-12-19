/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 102708–106625.
-/
import OpenMetric17

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankOrthogonalTensorPieriCoefficient

open MetricCodes.Spherical.HigherWeylBinomialDeterminant

def orthogonalTensorPieriCoefficient (n : ℕ) (z j : ℤ) : ℤ :=
  orthogonalCompleteSymmetricCoefficient n (z + j) -
    orthogonalCompleteSymmetricCoefficient n (z - j - 2)

theorem orthogonalTensorPieriCoefficient_row_shift
    (n : ℕ) (z j : ℤ) :
    orthogonalTensorPieriCoefficient n (z + 1) j +
        orthogonalTensorPieriCoefficient n (z - 1) j =
      orthogonalTensorPieriCoefficient n z (j + 1) +
        orthogonalTensorPieriCoefficient n z (j - 1) := by
  unfold orthogonalTensorPieriCoefficient
  have h₁ : z + 1 + j = z + (j + 1) := by ring
  have h₂ : z + 1 - j - 2 = z - (j - 1) - 2 := by ring
  have h₃ : z - 1 + j = z + (j - 1) := by ring
  have h₄ : z - 1 - j - 2 = z - (j + 1) - 2 := by ring
  rw [h₁, h₂, h₃, h₄]
  ring

@[simp] theorem orthogonalTensorPieriCoefficient_neg_one
    (n : ℕ) (z : ℤ) :
    orthogonalTensorPieriCoefficient n z (-1) = 0 := by
  unfold orthogonalTensorPieriCoefficient
  have h : z - (-1) - 2 = z + (-1) := by ring
  rw [h]
  ring

theorem orthogonalTensorPieriCoefficient_padded_zero_lt
    (n r j : ℕ) (hj : j < r) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) (j : ℤ) = 0 := by
  unfold orthogonalTensorPieriCoefficient
  have hj' : (j : ℤ) < (r : ℤ) := by exact_mod_cast hj
  have hfirst : -(r : ℤ) + (j : ℤ) < 0 := by omega
  have hsecond : -(r : ℤ) - (j : ℤ) - 2 < 0 := by omega
  rw [orthogonalCompleteSymmetricCoefficient_of_neg n hfirst,
    orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  rfl

@[simp] theorem orthogonalTensorPieriCoefficient_padded_zero_self
    (n r : ℕ) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) (r : ℤ) = 1 := by
  unfold orthogonalTensorPieriCoefficient
  have hfirst : -(r : ℤ) + (r : ℤ) = 0 := by ring
  have hsecond : -(r : ℤ) - (r : ℤ) - 2 < 0 := by omega
  rw [hfirst, orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  simp [orthogonalCompleteSymmetricCoefficient]

@[simp] theorem orthogonalTensorPieriCoefficient_padded_zero_succ
    (n r : ℕ) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) ((r + 1 : ℕ) : ℤ) =
      (n : ℤ) := by
  unfold orthogonalTensorPieriCoefficient
  have hfirst : -(r : ℤ) + ((r + 1 : ℕ) : ℤ) = 1 := by omega
  have hsecond : -(r : ℤ) - ((r + 1 : ℕ) : ℤ) - 2 < 0 := by omega
  rw [hfirst, orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  norm_num [orthogonalCompleteSymmetricCoefficient, Nat.choose_one_right]

theorem orthogonalTensorPieriCoefficient_padded_zero_fin
    (n r : ℕ) (j : Fin (r + 1)) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) (j.val : ℤ) =
      if j.val = r then 1 else 0 := by
  split_ifs with h
  · simpa [h] using orthogonalTensorPieriCoefficient_padded_zero_self n r
  · apply orthogonalTensorPieriCoefficient_padded_zero_lt n r j.val
    have hj := j.isLt
    omega

theorem orthogonalTensorPieriCoefficient_padded_zero_pred_fin
    (n r : ℕ) (j : Fin (r + 1)) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ) - 1) (j.val : ℤ) = 0 := by
  unfold orthogonalTensorPieriCoefficient
  have hj := j.isLt
  have hfirst : -(r : ℤ) - 1 + (j.val : ℤ) < 0 := by omega
  have hsecond : -(r : ℤ) - 1 - (j.val : ℤ) - 2 < 0 := by omega
  rw [orthogonalCompleteSymmetricCoefficient_of_neg n hfirst,
    orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  rfl

theorem orthogonalTensorPieriCoefficient_eq_matrix
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n lam i j =
      orthogonalTensorPieriCoefficient n
        ((lam i : ℤ) - (i.val : ℤ)) (j.val : ℤ) := by
  simp [orthogonalJacobiTrudiMatrix, orthogonalTensorPieriCoefficient]

theorem orthogonalTensorPieriCoefficient_raise_row
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n
        (Function.update lam i (lam i + 1)) i j =
      orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ) := by
  rw [orthogonalTensorPieriCoefficient_eq_matrix]
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem orthogonalTensorPieriCoefficient_lower_row
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hi : 0 < lam i) :
    orthogonalJacobiTrudiMatrix n
        (Function.update lam i (lam i - 1)) i j =
      orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ) := by
  rw [orthogonalTensorPieriCoefficient_eq_matrix]
  simp only [Function.update_self]
  rw [Nat.cast_sub (show 1 ≤ lam i by omega)]
  norm_num
  congr 1
  ring

theorem orthogonalTensorPieriCoefficient_update_row_ne
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i ell j : Fin (r + 1)) (m : ℕ) (hi : i ≠ ell) :
    orthogonalJacobiTrudiMatrix n (Function.update lam ell m) i j =
      orthogonalJacobiTrudiMatrix n lam i j := by
  simp [orthogonalJacobiTrudiMatrix, Function.update_of_ne hi]

end HigherYoungAllRankOrthogonalTensorPieriCoefficient

namespace HigherYoungAllRankOrthogonalTensorPieriInvalidRows

open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriCoefficient

theorem orthogonalJacobiTrudiMatrix_raiseWeight_eq_updateRow
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n (raiseWeight lam i) =
      (orthogonalJacobiTrudiMatrix n lam).updateRow i
        (fun j => orthogonalTensorPieriCoefficient n
          (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ)) := by
  ext k j
  by_cases hk : k = i
  · subst k
    simp [Matrix.updateRow_self,
      orthogonalTensorPieriCoefficient_raise_row, raiseWeight]
  · simp [Matrix.updateRow_ne hk, raiseWeight,
      orthogonalTensorPieriCoefficient_update_row_ne n lam k i j
        (lam i + 1) hk]

theorem orthogonalJacobiTrudiMatrix_lowered_eq_updateRow
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) (hi : 0 < lam i) :
    orthogonalJacobiTrudiMatrix n (loweredInternalYoungWeight lam i) =
      (orthogonalJacobiTrudiMatrix n lam).updateRow i
        (fun j => orthogonalTensorPieriCoefficient n
          (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ)) := by
  ext k j
  by_cases hk : k = i
  · subst k
    simp [Matrix.updateRow_self,
      orthogonalTensorPieriCoefficient_lower_row n lam i j hi,
      loweredInternalYoungWeight]
  · simp [Matrix.updateRow_ne hk, loweredInternalYoungWeight,
      orthogonalTensorPieriCoefficient_update_row_ne n lam k i j
        (lam i - 1) hk]

theorem orthogonalJacobiTrudiDimension_raiseWeight_eq_zero_of_not_antitone
    {r : ℕ} (n : ℕ) {lam : Fin (r + 1) → ℕ}
    (hlam : Antitone lam) (i : Fin (r + 1))
    (hbad : ¬ Antitone (raiseWeight lam i)) :
    orthogonalJacobiTrudiDimension n (raiseWeight lam i) = 0 := by
  classical
  have hviol : ∃ j : Fin r,
      raiseWeight lam i j.castSucc < raiseWeight lam i j.succ := by
    have hnot : ¬ ∀ j : Fin r,
        raiseWeight lam i j.succ ≤ raiseWeight lam i j.castSucc := by
      intro h
      exact hbad (Fin.antitone_iff_succ_le.mpr h)
    push Not at hnot
    exact hnot
  obtain ⟨j, hlt⟩ := hviol
  have hdom := hlam (Fin.castSucc_le_succ j)
  have hji : j.succ = i := by
    by_contra hsucc
    by_cases hcast : j.castSucc = i
    · subst i
      simp [raiseWeight, hsucc] at hlt
      omega
    · simp [raiseWeight, hcast, hsucc] at hlt
      omega
  subst i
  have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
  have heq : lam j.castSucc = lam j.succ := by
    simp [raiseWeight, hne] at hlt
    omega
  unfold orthogonalJacobiTrudiDimension
  apply Matrix.det_zero_of_row_eq hne
  funext k
  rw [orthogonalTensorPieriCoefficient_eq_matrix,
    orthogonalTensorPieriCoefficient_eq_matrix]
  have hshift :
      ((raiseWeight lam j.succ j.castSucc : ℤ) -
          (j.castSucc.val : ℤ)) =
        ((raiseWeight lam j.succ j.succ : ℤ) -
          (j.succ.val : ℤ)) := by
    simp [raiseWeight, hne, heq]
  rw [hshift]

theorem orthogonalJacobiTrudiDimension_lowered_eq_zero_of_not_antitone
    {r : ℕ} (n : ℕ) {lam : Fin (r + 1) → ℕ}
    (hlam : Antitone lam) (i : Fin (r + 1))
    (hbad : ¬ Antitone (loweredInternalYoungWeight lam i)) :
    orthogonalJacobiTrudiDimension n (loweredInternalYoungWeight lam i) = 0 := by
  classical
  have hviol : ∃ j : Fin r,
      loweredInternalYoungWeight lam i j.castSucc <
        loweredInternalYoungWeight lam i j.succ := by
    have hnot : ¬ ∀ j : Fin r,
        loweredInternalYoungWeight lam i j.succ ≤
          loweredInternalYoungWeight lam i j.castSucc := by
      intro h
      exact hbad (Fin.antitone_iff_succ_le.mpr h)
    push Not at hnot
    exact hnot
  obtain ⟨j, hlt⟩ := hviol
  have hdom := hlam (Fin.castSucc_le_succ j)
  have hji : j.castSucc = i := by
    by_contra hcast
    by_cases hsucc : j.succ = i
    · subst i
      simp [loweredInternalYoungWeight, hcast] at hlt
      omega
    · simp [loweredInternalYoungWeight, hcast, hsucc] at hlt
      omega
  subst i
  have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
  have hne' : j.succ ≠ j.castSucc := Ne.symm hne
  have hpos : 0 < lam j.castSucc := by
    simp [loweredInternalYoungWeight, hne'] at hlt
    omega
  have heq : lam j.castSucc = lam j.succ := by
    simp [loweredInternalYoungWeight, hne'] at hlt
    omega
  unfold orthogonalJacobiTrudiDimension
  apply Matrix.det_zero_of_row_eq hne
  funext k
  rw [orthogonalTensorPieriCoefficient_eq_matrix,
    orthogonalTensorPieriCoefficient_eq_matrix]
  have hshift :
      ((loweredInternalYoungWeight lam j.castSucc j.castSucc : ℤ) -
          (j.castSucc.val : ℤ)) =
        ((loweredInternalYoungWeight lam j.castSucc j.succ : ℤ) -
          (j.succ.val : ℤ)) := by
    simp [loweredInternalYoungWeight, hne']
    rw [Nat.cast_sub (show 1 ≤ lam j.castSucc by omega)]
    push_cast
    have heq' : (lam j.castSucc : ℤ) = (lam j.succ : ℤ) := by
      exact_mod_cast heq
    omega
  rw [hshift]

theorem orthogonalJacobiTrudiMatrix_signed_lower_update_det_eq_zero
    {r : ℕ} (n : ℕ) {lam : Fin (r + 1) → ℕ}
    (hlam : Antitone lam) (i : Fin (r + 1)) (hi : lam i = 0) :
    ((orthogonalJacobiTrudiMatrix n lam).updateRow i
      (fun j => orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ))).det = 0 := by
  classical
  by_cases hilast : i = Fin.last r
  · subst i
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last r)
    intro j
    rw [Matrix.updateRow_self]
    simpa [hi] using
      orthogonalTensorPieriCoefficient_padded_zero_pred_fin n r j
  · have hilt : i < Fin.last r := Fin.lt_last_iff_ne_last.mpr hilast
    let next : Fin (r + 1) :=
      ⟨i.val + 1, by have h := hilt; omega⟩
    have hinext : i < next := by
      change i.val < i.val + 1
      omega
    have hnext : lam next = 0 := by
      have h := hlam hinext.le
      omega
    apply Matrix.det_zero_of_row_eq (ne_of_lt hinext)
    funext j
    rw [Matrix.updateRow_self,
      Matrix.updateRow_ne (Ne.symm (ne_of_lt hinext)),
      orthogonalTensorPieriCoefficient_eq_matrix]
    congr 1
    simp [hi, hnext, next]
    push_cast
    ring

end HigherYoungAllRankOrthogonalTensorPieriInvalidRows

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankOrthogonalTensorPieriRowFiltering

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriCoefficient
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriInvalidRows
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def orthogonalTensorPieriRaiseRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun j => orthogonalTensorPieriCoefficient n
    (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ)

def orthogonalTensorPieriLowerRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun j => orthogonalTensorPieriCoefficient n
    (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ)

theorem sum_eq_subtype_of_eq_zero
    {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (P : ι → Prop) [DecidablePred P]
    (f : ι → A) (hzero : ∀ i : ι, ¬ P i → f i = 0) :
    (∑ i : ι, f i) = ∑ i : {i : ι // P i}, f i.val := by
  classical
  calc
    (∑ i : ι, f i) = ∑ i : ι, if P i then f i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i
      · simp [hi]
      · simp [hi, hzero i hi]
    _ = ∑ i : {i : ι // P i}, f i.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter P) (by simp) f

theorem sum_det_updateRow_raise_eq_dominant_subtype
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hlam : Antitone lam) :
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriRaiseRow n lam i)).det) =
      ∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
        orthogonalJacobiTrudiDimension n (raiseWeight lam i.val) := by
  classical
  have hterm (i : Fin (r + 1)) :
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriRaiseRow n lam i)).det =
        orthogonalJacobiTrudiDimension n (raiseWeight lam i) := by
    unfold orthogonalJacobiTrudiDimension orthogonalTensorPieriRaiseRow
    rw [orthogonalJacobiTrudiMatrix_raiseWeight_eq_updateRow]
  calc
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriRaiseRow n lam i)).det) =
        ∑ i : Fin (r + 1),
          orthogonalJacobiTrudiDimension n (raiseWeight lam i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hterm i
    _ = ∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
          orthogonalJacobiTrudiDimension n (raiseWeight lam i.val) := by
            apply sum_eq_subtype_of_eq_zero
              (fun i : Fin (r + 1) => Antitone (raiseWeight lam i))
            intro i hbad
            exact orthogonalJacobiTrudiDimension_raiseWeight_eq_zero_of_not_antitone
              n hlam i hbad

theorem sum_det_updateRow_lower_eq_positive_dominant_subtype
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hlam : Antitone lam) :
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriLowerRow n lam i)).det) =
      ∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        orthogonalJacobiTrudiDimension n
          (loweredInternalYoungWeight lam i.val) := by
  classical
  let P : Fin (r + 1) → Prop :=
    fun i => 0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)
  let f : Fin (r + 1) → ℤ := fun i =>
    ((orthogonalJacobiTrudiMatrix n lam).updateRow i
      (orthogonalTensorPieriLowerRow n lam i)).det
  have hpositive (i : Fin (r + 1)) (hi : 0 < lam i) :
      f i = orthogonalJacobiTrudiDimension n
        (loweredInternalYoungWeight lam i) := by
    dsimp [f]
    unfold orthogonalJacobiTrudiDimension orthogonalTensorPieriLowerRow
    rw [orthogonalJacobiTrudiMatrix_lowered_eq_updateRow n lam i hi]
  have hzero (i : Fin (r + 1)) (hi : ¬ P i) : f i = 0 := by
    by_cases hpos : 0 < lam i
    · have hbad : ¬ Antitone (loweredInternalYoungWeight lam i) := by
        intro hdom
        exact hi ⟨hpos, hdom⟩
      rw [hpositive i hpos]
      exact orthogonalJacobiTrudiDimension_lowered_eq_zero_of_not_antitone
        n hlam i hbad
    · have hweight : lam i = 0 := by omega
      exact orthogonalJacobiTrudiMatrix_signed_lower_update_det_eq_zero
        n hlam i hweight
  change (∑ i : Fin (r + 1), f i) =
    ∑ i : {i : Fin (r + 1) // P i},
      orthogonalJacobiTrudiDimension n
        (loweredInternalYoungWeight lam i.val)
  rw [sum_eq_subtype_of_eq_zero P f hzero]
  apply Finset.sum_congr rfl
  intro i _
  exact hpositive i.val i.property.1

end HigherYoungAllRankOrthogonalTensorPieriRowFiltering

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def PaddedPieriRaiseRow {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  {i : Fin (r + 1) // Antitone (raiseWeight lam i)}

noncomputable instance paddedPieriRaiseRowFintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (PaddedPieriRaiseRow lam) := by
  classical
  unfold PaddedPieriRaiseRow
  infer_instance

def PaddedPieriLowerRow {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  {i : Fin (r + 1) //
    0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)}

noncomputable instance paddedPieriLowerRowFintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (PaddedPieriLowerRow lam) := by
  classical
  unfold PaddedPieriLowerRow
  infer_instance

def PaddedPieriChannel {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  PaddedPieriRaiseRow lam ⊕ PaddedPieriLowerRow lam

noncomputable instance paddedPieriChannelFintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (PaddedPieriChannel lam) := by
  unfold PaddedPieriChannel
  infer_instance

def paddedPieriSource {r : ℕ} (lam : Fin (r + 1) → ℕ) :
    PaddedPieriChannel lam → Fin (r + 1) → ℕ :=
  Sum.elim
    (fun i : PaddedPieriRaiseRow lam => raiseWeight lam i.val)
    (fun i : PaddedPieriLowerRow lam =>
      loweredInternalYoungWeight lam i.val)

@[simp] theorem paddedPieriSource_inl {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : PaddedPieriRaiseRow lam) :
    paddedPieriSource lam (Sum.inl i) = raiseWeight lam i.val := rfl

@[simp] theorem paddedPieriSource_inr {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : PaddedPieriLowerRow lam) :
    paddedPieriSource lam (Sum.inr i) =
      loweredInternalYoungWeight lam i.val := rfl

theorem raiseWeight_row_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (raiseWeight lam) := by
  intro i j hij
  by_contra hne
  have hcoordinate := congrFun hij i
  simp [raiseWeight, hne] at hcoordinate

theorem loweredInternalYoungWeight_row_injective_of_positive {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    {i j : Fin (r + 1)} (hi : 0 < lam i)
    (hij : loweredInternalYoungWeight lam i =
      loweredInternalYoungWeight lam j) : i = j := by
  by_contra hne
  have hcoordinate := congrFun hij i
  simp [loweredInternalYoungWeight, hne] at hcoordinate
  omega

theorem raiseWeight_ne_loweredInternalYoungWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    raiseWeight lam i ≠ loweredInternalYoungWeight lam j := by
  intro hij
  have hcoordinate := congrFun hij i
  by_cases heq : i = j
  · subst j
    simp [raiseWeight, loweredInternalYoungWeight] at hcoordinate
    omega
  · simp [raiseWeight, loweredInternalYoungWeight, heq] at hcoordinate

theorem paddedPieriSource_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (paddedPieriSource lam) := by
  intro i j hij
  cases i with
  | inl a =>
      cases j with
      | inl b =>
          have hab : a.val = b.val :=
            raiseWeight_row_injective lam hij
          exact congrArg Sum.inl (Subtype.ext hab)
      | inr b =>
          exact False.elim
            (raiseWeight_ne_loweredInternalYoungWeight lam a.val b.val hij)
  | inr a =>
      cases j with
      | inl b =>
          exact False.elim
            (raiseWeight_ne_loweredInternalYoungWeight lam b.val a.val
              hij.symm)
      | inr b =>
          have hab : a.val = b.val :=
            loweredInternalYoungWeight_row_injective_of_positive lam
              a.property.1 hij
          exact congrArg Sum.inr (Subtype.ext hab)

theorem raiseWeight_loweredInternalYoungWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1))
    (hi : 0 < lam i) :
    raiseWeight (loweredInternalYoungWeight lam i) i = lam := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [raiseWeight, loweredInternalYoungWeight]
    omega
  · simp [raiseWeight, loweredInternalYoungWeight, hji]

theorem paddedPieriSource_isOneBoxNeighbor {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : PaddedPieriChannel lam) :
    IsAllRankOneBoxNeighbor lam (paddedPieriSource lam i) := by
  cases i with
  | inl a =>
      exact ⟨a.val, Or.inl rfl⟩
  | inr a =>
      exact ⟨a.val, Or.inr
        (raiseWeight_loweredInternalYoungWeight lam a.val a.property.1).symm⟩

end HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def normalizedPaddedPieriLower
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (row : Fin (r + 1))
    (hsource : Antitone (raiseWeight target row)) :
    HarmonicYoungSpace (n := n) (raiseWeight target row) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target) :=
  normalizedYoungClebschLower target (raiseWeight target row)
    (sum_raiseWeight target row) row
    (internalRowLowerGramScalar (raiseWeight target row) row)
    (internalRowLowerGramScalar_pos (raiseWeight target row) row
      (by simp [raiseWeight])
      (raiseWeight_strictly_removable target hdominant row))
    (youngClebschLower_inner_of_raisedSignature
      (raiseWeight target row) target row
      (loweredInternalYoungWeight_raiseWeight target row).symm
      (by simp [raiseWeight]) hsource
      (sum_raiseWeight target row))

@[simp] theorem normalizedPaddedPieriLower_toLinearMap
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (row : Fin (r + 1))
    (hsource : Antitone (raiseWeight target row)) :
    (normalizedPaddedPieriLower (n := n)
      target hdominant row hsource).toLinearMap =
      (Real.sqrt (internalRowLowerGramScalar
        (raiseWeight target row) row))⁻¹ •
        youngClebschLower target (raiseWeight target row)
          (sum_raiseWeight target row) row := rfl

theorem normalizedPaddedPieriLower_rotation_intertwine
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (row : Fin (r + 1))
    (hsource : Antitone (raiseWeight target row))
    (i j : Fin n) :
    (normalizedPaddedPieriLower (n := n)
      target hdominant row hsource).toLinearMap.comp
        (youngAmbientRotation (raiseWeight target row) i j) =
      (ClebschRotation.tensorAmbientRotation target i j).comp
        (normalizedPaddedPieriLower (n := n)
          target hdominant row hsource).toLinearMap := by
  exact boundaryNormalizedYoungClebschLower_rotation_intertwine
    target (raiseWeight target row) (sum_raiseWeight target row) row
    (internalRowLowerGramScalar (raiseWeight target row) row)
    (internalRowLowerGramScalar_pos (raiseWeight target row) row
      (by simp [raiseWeight])
      (raiseWeight_strictly_removable target hdominant row))
    (youngClebschLower_inner_of_raisedSignature
      (raiseWeight target row) target row
      (loweredInternalYoungWeight_raiseWeight target row).symm
      (by simp [raiseWeight]) hsource
      (sum_raiseWeight target row))
    i j

end HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankGTAppendedRowLegality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem appendZeroWeight_antitone {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Antitone (appendZeroWeight lam) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last (r + 1) := by
        apply Fin.ext
        have hbound := j.isLt
        change r + 1 ≤ j.val at hij
        change j.val = r + 1
        omega
      subst j
      exact le_rfl
  | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
          have hle : i ≤ j := by simpa using hij
          simpa using hdom hle

end HigherYoungAllRankGTAppendedRowLegality

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

namespace AllRankGTAppendedRowExclusion

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem appendedRowFullBranchSignature_terminal_pos
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 1)))) :
    0 < fullBranchSignature nu (Fin.last r).castSucc := by
  have hlast := fullBranchSignature_succ_le nu (Fin.last r)
  have hpositive : 1 ≤ fullBranchSignature nu (Fin.last r).castSucc := by
    simpa [raiseWeight] using hlast
  omega

theorem appendedRowFullBranchSignature_ne_appendZero
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    fullBranchSignature nu ≠ appendZeroWeight (appendZeroWeight mu) := by
  intro hsignature
  have hpositive := appendedRowFullBranchSignature_terminal_pos lam nu
  rw [hsignature] at hpositive
  simp at hpositive

end AllRankGTAppendedRowExclusion

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankTensorClebschCompleteness

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector

theorem actualTensorClebsch_iSup_range_eq_top_of_finrank
    {ι : Type*} [Fintype ι]
    {r n : ℕ} (hn : 2 * r + 2 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (source : ι → Fin (r + 1) → ℕ)
    (hsource : ∀ i, IsAllRankOneBoxNeighbor target (source i))
    (hinj : Function.Injective source)
    (A : (i : ι) → HarmonicYoungSpace (n := n) (source i) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ (i : ι) (a b : Fin n),
      (A i).toLinearMap.comp (youngAmbientRotation (source i) a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp
          (A i).toLinearMap)
    (hdim : n * Module.finrank ℝ (HarmonicYoungSpace (n := n) target) =
      ∑ i : ι, Module.finrank ℝ
        (HarmonicYoungSpace (n := n) (source i))) :
    (⨆ i : ι, LinearMap.range (A i).toLinearMap) =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) target)) := by
  apply orthogonalBranch_iSup_range_eq_top A
  · intro i j hij p q
    have hne : source i ≠ source j := fun h => hij (hinj h)
    have hzero := allRankYoungChannel_crossGram_eq_zero_of_oneBoxNeighbors
      hn target (source i) (source j) hdom (hsource i) (hsource j) hne
      (A i).toLinearMap (A j).toLinearMap (hA i) (hA j)
    calc
      ⟪A i p, A j q⟫_ℝ =
          ⟪p, (A i).toLinearMap.adjoint (A j q)⟫_ℝ :=
            (LinearMap.adjoint_inner_right (A i).toLinearMap p (A j q)).symm
      _ = 0 := by
        have hz : (A i).toLinearMap.adjoint (A j q) = 0 := by
          simpa using LinearMap.congr_fun hzero q
        rw [hz]
        exact @inner_zero_right ℝ
          (HarmonicYoungSpace (n := n) (source i)) _ _ _ p
  · rw [Module.finrank_tensorProduct]
    simpa [SpherePacking.Euclidean] using hdim

theorem orthogonalCompleteBranch_mem_selected_iSup
    {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (P : ι → Prop) [DecidablePred P]
    (x : V)
    (hexcluded : ∀ i : ι, ¬ P i → ∀ y : E i, ⟪x, A i y⟫_ℝ = 0) :
    x ∈ (⨆ i : {i : ι // P i}, LinearMap.range (A i.val).toLinearMap) := by
  classical
  have hsum := orthogonalBranch_sum_projection A horth hdim x
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : P i
  · exact
      (le_iSup
        (fun j : {i : ι // P i} =>
          LinearMap.range (A j.val).toLinearMap)
        ⟨i, hi⟩)
          (Submodule.starProjection_apply_mem
            (LinearMap.range (A i).toLinearMap) x)
  · have hzero :
        (LinearMap.range (A i).toLinearMap).starProjection x = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff
        (LinearMap.range (A i).toLinearMap)).mpr
      apply ((LinearMap.range (A i).toLinearMap).mem_orthogonal' x).mpr
      rintro _ ⟨y, rfl⟩
      exact hexcluded i hi y
    rw [hzero]
    exact Submodule.zero_mem _

end AllRankTensorClebschCompleteness

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTCompressedResolventSpectral

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedRowExclusion
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.ThreeRowYoungBranching

def gtSignedEigenvectorSpan {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  ⨆ z : Fin (r + 1) × Bool,
    Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
      (signedNode (HigherChannel.ambientShift n lam) z)

theorem gtChannelCharacteristic_eval_signedNode {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool) :
    (gtChannelCharacteristicPolynomial n lam).eval
      (signedNode (HigherChannel.ambientShift n lam) z) = 0 := by
  unfold gtChannelCharacteristicPolynomial signedAmbientCharacteristic
  exact Lagrange.eval_nodal_at_node (Finset.mem_univ z)

theorem gtChannelCharacteristic_aeval_apply_eigen {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : gtRelativeCasimir (n := n) lam v =
      signedNode (HigherChannel.ambientShift n lam) z • v) :
    Polynomial.aeval (gtRelativeCasimir (n := n) lam)
      (gtChannelCharacteristicPolynomial n lam) v = 0 := by
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hv,
    gtChannelCharacteristic_eval_signedNode lam z, zero_smul]

theorem gtSignedEigenspace_le_characteristic_ker {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool) :
    Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
        (signedNode (HigherChannel.ambientShift n lam) z) ≤
      LinearMap.ker
        (Polynomial.aeval (gtRelativeCasimir (n := n) lam)
          (gtChannelCharacteristicPolynomial n lam)) := by
  intro v hv
  exact gtChannelCharacteristic_aeval_apply_eigen lam z v
    ((Module.End.mem_eigenspace_iff).mp hv)

theorem gtSignedEigenvectorSpan_le_characteristic_ker {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    gtSignedEigenvectorSpan (n := n) lam ≤
      LinearMap.ker
        (Polynomial.aeval (gtRelativeCasimir (n := n) lam)
          (gtChannelCharacteristicPolynomial n lam)) := by
  unfold gtSignedEigenvectorSpan
  exact iSup_le (gtSignedEigenspace_le_characteristic_ker lam)

theorem gtSignedEigenvectorSpan_mem_of_orthogonalComplete_retained_channels
    {ι : Type*} [Fintype ι]
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (A : (i : ι) → E i →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam))
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) lam) =
      ∑ i : ι, Module.finrank ℝ (E i))
    (P : ι → Prop) [DecidablePred P]
    (heigen : ∀ i : ι, P i → ∃ z : Fin (r + 1) × Bool,
      ∀ q : E i,
        gtRelativeCasimir (n := n) lam (A i q) =
          signedNode (HigherChannel.ambientShift n lam) z • A i q)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hexcluded : ∀ i : ι, ¬ P i →
      ∀ q : E i, ⟪v, A i q⟫_ℝ = 0) :
    v ∈ gtSignedEigenvectorSpan (n := n) lam := by
  have hretained := orthogonalCompleteBranch_mem_selected_iSup
    A horth hdim P v hexcluded
  have hle :
      (⨆ i : {i : ι // P i}, LinearMap.range (A i.val).toLinearMap) ≤
        gtSignedEigenvectorSpan (n := n) lam := by
    apply iSup_le
    intro i
    rintro _ ⟨q, rfl⟩
    obtain ⟨z, hz⟩ := heigen i.val i.property
    apply Submodule.mem_iSup_of_mem z
    exact Module.End.mem_eigenspace_iff.mpr (hz q)
  exact hle hretained

theorem gtSignedEigenvectorSpan_gtRelativeCasimir_mem {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : v ∈ gtSignedEigenvectorSpan (n := n) lam) :
    gtRelativeCasimir (n := n) lam v ∈
      gtSignedEigenvectorSpan (n := n) lam := by
  change v ∈ ⨆ z : Fin (r + 1) × Bool,
    Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
      (signedNode (HigherChannel.ambientShift n lam) z) at hv
  change gtRelativeCasimir (n := n) lam v ∈
    ⨆ z : Fin (r + 1) × Bool,
      Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
        (signedNode (HigherChannel.ambientShift n lam) z)
  refine Submodule.iSup_induction
    (motive := fun w => gtRelativeCasimir (n := n) lam w ∈
      gtSignedEigenvectorSpan (n := n) lam) _ hv ?_ ?_ ?_
  · intro z w hw
    apply Submodule.mem_iSup_of_mem z
    rw [(Module.End.mem_eigenspace_iff).mp hw]
    exact (Module.End.eigenspace _ _).smul_mem _ hw
  · simp
  · intro v w hv hw
    rw [map_add]
    exact (gtSignedEigenvectorSpan (n := n) lam).add_mem hv hw

theorem gtSignedEigenvectorSpan_gtRelativeCasimir_iterate_mem
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : v ∈ gtSignedEigenvectorSpan (n := n) lam) (k : ℕ) :
    (gtRelativeCasimir (n := n) lam ^ k) v ∈
      gtSignedEigenvectorSpan (n := n) lam := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      exact gtSignedEigenvectorSpan_gtRelativeCasimir_mem lam _ ih

theorem gtChannelCharacteristic_aeval_apply_iterate_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : v ∈ gtSignedEigenvectorSpan (n := n) lam) (k : ℕ) :
    Polynomial.aeval (gtRelativeCasimir (n := n) lam)
        (gtChannelCharacteristicPolynomial n lam)
        ((gtRelativeCasimir (n := n) lam ^ k) v) = 0 :=
  gtSignedEigenvectorSpan_le_characteristic_ker lam
    (gtSignedEigenvectorSpan_gtRelativeCasimir_iterate_mem lam v hv k)

theorem gtChannelCharacteristic_aeval_apply_canonicalAxis_iterate_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu)
    (hp : canonicalGelfandTsetlinAxisTensor lam mu h hgram p ∈
      gtSignedEigenvectorSpan (n := n + 1) lam) (k : ℕ) :
    Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
        (gtChannelCharacteristicPolynomial (n + 1) lam)
        ((gtRelativeCasimir (n := n + 1) lam ^ k)
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)) = 0 :=
  gtChannelCharacteristic_aeval_apply_iterate_eq_zero lam _ hp k

end AllRankGTCompressedResolventSpectral

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankOrthogonalTensorPieriBoundaryColumn

theorem det_updateCol_of_row_delta
    {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (i : ι) (v : ι → R)
    (hrow : ∀ j, M i j = if j = i then 1 else 0) :
    (M.updateCol i v).det = v i * M.det := by
  classical
  let residual : ι → R := fun k => v k - v i * M k i
  have hv : v = v i • (fun k => M k i) + residual := by
    funext k
    simp [residual]
  have hzero : (M.updateCol i residual).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    by_cases hji : j = i
    · subst j
      simp [residual, hrow i]
    · simp [Matrix.updateCol, hji, hrow j]
  calc
    (M.updateCol i v).det =
        (M.updateCol i (v i • (fun k => M k i) + residual)).det := by
      exact congrArg (fun w => (M.updateCol i w).det) hv
    _ = (M.updateCol i (v i • (fun k => M k i))).det +
        (M.updateCol i residual).det :=
      Matrix.det_updateCol_add M i _ _
    _ = v i * M.det + (M.updateCol i residual).det := by
      rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    _ = v i * M.det := by rw [hzero, add_zero]

theorem det_updateCol_last_of_lastRow_delta
    {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (v : Fin (r + 1) → R)
    (hrow : ∀ j, M (Fin.last r) j = if j = Fin.last r then 1 else 0) :
    (M.updateCol (Fin.last r) v).det = v (Fin.last r) * M.det :=
  det_updateCol_of_row_delta M (Fin.last r) v hrow

end HigherYoungAllRankOrthogonalTensorPieriBoundaryColumn

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace AllRankOrthogonalTensorPieriDimension

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylAllRankJacobiTrudiWeylEvaluation
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriCoefficient
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriBoundaryColumn
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriRowFiltering
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def orthogonalTensorPieriSignedShiftMatrix {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  fun i j =>
    orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ) +
      orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ)

def orthogonalTensorPieriNextColumn {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (j : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun i => orthogonalTensorPieriCoefficient n
    ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) + 1)

def orthogonalTensorPieriPrevColumn {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (j : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun i => orthogonalTensorPieriCoefficient n
    ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) - 1)

theorem orthogonalTensorPieriSignedShiftMatrix_column
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) :
    (fun i => orthogonalTensorPieriSignedShiftMatrix n lam i j) =
      orthogonalTensorPieriNextColumn n lam j +
        orthogonalTensorPieriPrevColumn n lam j := by
  funext i
  exact orthogonalTensorPieriCoefficient_row_shift n
    ((lam i : ℤ) - (i.val : ℤ)) (j.val : ℤ)

theorem det_updateCol_orthogonalTensorPieriNextColumn_eq_zero
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) (hj : j ≠ Fin.last r) :
    ((orthogonalJacobiTrudiMatrix n lam).updateCol j
      (orthogonalTensorPieriNextColumn n lam j)).det = 0 := by
  have hlt : j.val < r := by
    have h := Fin.lt_last_iff_ne_last.mpr hj
    exact h
  let next : Fin (r + 1) := ⟨j.val + 1, by omega⟩
  have hne : next ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp [next] at hv
  have hcol : orthogonalTensorPieriNextColumn n lam j =
      (fun i => orthogonalJacobiTrudiMatrix n lam i next) := by
    funext i
    rw [orthogonalTensorPieriCoefficient_eq_matrix]
    change
      orthogonalTensorPieriCoefficient n
          ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) + 1) =
        orthogonalTensorPieriCoefficient n
          ((lam i : ℤ) - (i.val : ℤ)) (next.val : ℤ)
    simp [next]
  rw [hcol]
  exact Matrix.det_updateCol_eq_zero hne

theorem det_updateCol_orthogonalTensorPieriPrevColumn_eq_zero
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) :
    ((orthogonalJacobiTrudiMatrix n lam).updateCol j
      (orthogonalTensorPieriPrevColumn n lam j)).det = 0 := by
  by_cases hj : j.val = 0
  · apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    simp [orthogonalTensorPieriPrevColumn, hj,
      orthogonalTensorPieriCoefficient_neg_one]
  · have hpositive : 0 < j.val := Nat.pos_of_ne_zero hj
    let prev : Fin (r + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hne : prev ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      simp [prev] at hv
      omega
    have hcol : orthogonalTensorPieriPrevColumn n lam j =
        (fun i => orthogonalJacobiTrudiMatrix n lam i prev) := by
      funext i
      rw [orthogonalTensorPieriCoefficient_eq_matrix]
      change
        orthogonalTensorPieriCoefficient n
            ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) - 1) =
          orthogonalTensorPieriCoefficient n
            ((lam i : ℤ) - (i.val : ℤ)) (prev.val : ℤ)
      congr 1
      simp [prev, Nat.cast_sub (show 1 ≤ j.val by omega)]
    rw [hcol]
    exact Matrix.det_updateCol_eq_zero hne

theorem sum_det_updateCol_orthogonalTensorPieriSignedShiftMatrix
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    (∑ j : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateCol j
        (fun i => orthogonalTensorPieriSignedShiftMatrix n lam i j)).det) =
      ((orthogonalJacobiTrudiMatrix n lam).updateCol (Fin.last r)
        (orthogonalTensorPieriNextColumn n lam (Fin.last r))).det := by
  classical
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [orthogonalTensorPieriSignedShiftMatrix_column,
      Matrix.det_updateCol_add,
      det_updateCol_orthogonalTensorPieriPrevColumn_eq_zero,
      add_zero]
  · intro j _ hj
    rw [orthogonalTensorPieriSignedShiftMatrix_column,
      Matrix.det_updateCol_add,
      det_updateCol_orthogonalTensorPieriNextColumn_eq_zero n lam j hj,
      det_updateCol_orthogonalTensorPieriPrevColumn_eq_zero,
      add_zero]
  · simp

theorem sum_det_updateRow_eq_sum_det_updateCol
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M B : Matrix ι ι R) :
    (∑ i : ι, (M.updateRow i (B i)).det) =
      ∑ j : ι, (M.updateCol j (fun i => B i j)).det := by
  classical
  calc
    (∑ i : ι, (M.updateRow i (B i)).det) =
        ∑ i : ι, ∑ j : ι, M.adjugate j i * B i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.cramer_transpose_apply M (B i) i,
        Matrix.cramer_eq_adjugate_mulVec]
      simp [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose]
    _ = ∑ j : ι, ∑ i : ι, M.adjugate j i * B i j := by
      rw [Finset.sum_comm]
    _ = ∑ j : ι, (M.updateCol j (fun i => B i j)).det := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Matrix.cramer_apply M (fun i => B i j) j,
        Matrix.cramer_eq_adjugate_mulVec]
      simp [Matrix.mulVec, dotProduct]

theorem orthogonalJacobiTrudiMatrix_lastRow_delta
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hzero : lam (Fin.last r) = 0) (j : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n lam (Fin.last r) j =
      if j = Fin.last r then 1 else 0 := by
  rw [orthogonalTensorPieriCoefficient_eq_matrix]
  have harg :
      ((lam (Fin.last r) : ℤ) - ((Fin.last r).val : ℤ)) =
        -(r : ℤ) := by simp [hzero]
  rw [harg, orthogonalTensorPieriCoefficient_padded_zero_fin]
  by_cases hj : j = Fin.last r
  · subst j
    simp
  · have hval : j.val ≠ r := by
      intro heq
      apply hj
      apply Fin.ext
      simpa using heq
    simp [hj, hval]

theorem orthogonalTensorPieriNextColumn_last
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hzero : lam (Fin.last r) = 0) :
    orthogonalTensorPieriNextColumn n lam (Fin.last r)
      (Fin.last r) = (n : ℤ) := by
  unfold orthogonalTensorPieriNextColumn
  simp only [Fin.val_last]
  have harg : ((lam (Fin.last r) : ℤ) - (r : ℤ)) =
      -(r : ℤ) := by simp [hzero]
  rw [harg]
  convert orthogonalTensorPieriCoefficient_padded_zero_succ n r using 1
  push_cast
  ring

theorem sum_det_updateRow_orthogonalTensorPieriSignedShiftMatrix
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hzero : lam (Fin.last r) = 0) :
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
      (n : ℤ) * orthogonalJacobiTrudiDimension n lam := by
  calc
    (∑ i : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n lam).updateRow i
          (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
        ∑ j : Fin (r + 1),
          ((orthogonalJacobiTrudiMatrix n lam).updateCol j
            (fun i => orthogonalTensorPieriSignedShiftMatrix n lam i j)).det :=
      sum_det_updateRow_eq_sum_det_updateCol
        (orthogonalJacobiTrudiMatrix n lam)
        (orthogonalTensorPieriSignedShiftMatrix n lam)
    _ = ((orthogonalJacobiTrudiMatrix n lam).updateCol (Fin.last r)
          (orthogonalTensorPieriNextColumn n lam (Fin.last r))).det :=
      sum_det_updateCol_orthogonalTensorPieriSignedShiftMatrix n lam
    _ = orthogonalTensorPieriNextColumn n lam (Fin.last r)
          (Fin.last r) * (orthogonalJacobiTrudiMatrix n lam).det :=
      det_updateCol_last_of_lastRow_delta
        (orthogonalJacobiTrudiMatrix n lam)
        (orthogonalTensorPieriNextColumn n lam (Fin.last r))
        (orthogonalJacobiTrudiMatrix_lastRow_delta n lam hzero)
    _ = (n : ℤ) * orthogonalJacobiTrudiDimension n lam := by
      rw [orthogonalTensorPieriNextColumn_last n lam hzero]
      rfl

theorem orthogonalJacobiTrudiDimension_tensorPieri
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hzero : lam (Fin.last r) = 0) :
    (∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
      orthogonalJacobiTrudiDimension n (raiseWeight lam i.val)) +
      (∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        orthogonalJacobiTrudiDimension n
          (loweredInternalYoungWeight lam i.val)) =
      (n : ℤ) * orthogonalJacobiTrudiDimension n lam := by
  classical
  have hsplit :
      (∑ i : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n lam).updateRow i
          (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
        (∑ i : Fin (r + 1),
          ((orthogonalJacobiTrudiMatrix n lam).updateRow i
            (orthogonalTensorPieriRaiseRow n lam i)).det) +
        (∑ i : Fin (r + 1),
          ((orthogonalJacobiTrudiMatrix n lam).updateRow i
            (orthogonalTensorPieriLowerRow n lam i)).det) := by
    calc
      (∑ i : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n lam).updateRow i
          (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
          ∑ i : Fin (r + 1),
            (((orthogonalJacobiTrudiMatrix n lam).updateRow i
              (orthogonalTensorPieriRaiseRow n lam i)).det +
            ((orthogonalJacobiTrudiMatrix n lam).updateRow i
              (orthogonalTensorPieriLowerRow n lam i)).det) := by
        apply Finset.sum_congr rfl
        intro i _
        change
          ((orthogonalJacobiTrudiMatrix n lam).updateRow i
            (orthogonalTensorPieriRaiseRow n lam i +
              orthogonalTensorPieriLowerRow n lam i)).det = _
        exact Matrix.det_updateRow_add _ _ _ _
      _ = _ := by rw [Finset.sum_add_distrib]
  have hraw := sum_det_updateRow_orthogonalTensorPieriSignedShiftMatrix
    n lam hzero
  rw [hsplit,
    sum_det_updateRow_raise_eq_dominant_subtype n lam hdom,
    sum_det_updateRow_lower_eq_positive_dominant_subtype n lam hdom] at hraw
  exact hraw

theorem weyl_tensorPieri_dimension
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hzero : lam (Fin.last r) = 0) :
    (∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
      Weyl.dimension n (raiseWeight lam i.val)) +
      (∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        Weyl.dimension n (loweredInternalYoungWeight lam i.val)) =
      (n : ℝ) * Weyl.dimension n lam := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (orthogonalJacobiTrudiDimension_tensorPieri n lam hdom hzero)
  push_cast at h
  simpa only [orthogonalJacobiTrudiDimension_eq_weyl hn] using h

theorem finrank_harmonicYoung_tensorPieri
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hzero : lam (Fin.last r) = 0) :
    (∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
      Module.finrank ℝ
        (HarmonicYoungSpace (n := n) (raiseWeight lam i.val))) +
      (∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n)
            (loweredInternalYoungWeight lam i.val))) =
      n * Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) := by
  have h := weyl_tensorPieri_dimension hn lam hdom hzero
  have hreal :
      ((∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n) (raiseWeight lam i.val))) +
        (∑ i : {i : Fin (r + 1) //
          0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n)
              (loweredInternalYoungWeight lam i.val))) : ℕ) =
        ((n * Module.finrank ℝ
          (HarmonicYoungSpace (n := n) lam) : ℕ) : ℝ) := by
    push_cast
    convert h using 1
    · apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro i _
        exact (weyl_dimension_eq_finrank_harmonicYoung hn
          (raiseWeight lam i.val) i.property).symm
      · apply Finset.sum_congr rfl
        intro i _
        exact (weyl_dimension_eq_finrank_harmonicYoung hn
          (loweredInternalYoungWeight lam i.val) i.property.2).symm
    · rw [weyl_dimension_eq_finrank_harmonicYoung hn lam hdom]
  exact_mod_cast hreal

end AllRankOrthogonalTensorPieriDimension

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTensorPieriNormalizedChannels

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalEdgeRaisingGram
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisAssembly
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

private theorem target_tail_finiteInterlacing_metriccodes2_9210a270
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target) :
    FiniteInterlacing n target (fun i : Fin r => target i.succ) := by
  refine ⟨hn, ?_⟩
  intro i
  exact ⟨hdom (Fin.castSucc_le_succ i), le_rfl⟩

private theorem lowered_target_tail_finiteInterlacing_metriccodes2_9210a270
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : Fin (r + 1))
    (hlow : Antitone (loweredInternalYoungWeight target row)) :
    FiniteInterlacing n
      (loweredInternalYoungWeight target row)
      (fun i : Fin r => target i.succ) := by
  refine ⟨hn, ?_⟩
  intro i
  constructor
  · by_cases hrow : i.castSucc = row
    · have hnext : i.succ ≠ row := by
        rw [← hrow]
        exact ne_of_gt (Fin.castSucc_lt_succ (i := i))
      have h := hlow (Fin.castSucc_le_succ i)
      simpa [loweredInternalYoungWeight, hrow, hnext] using h
    · simpa [loweredInternalYoungWeight, hrow] using
        hdom (Fin.castSucc_le_succ i)
  · by_cases hrow : i.succ = row
    · simp [loweredInternalYoungWeight, hrow]
    · simp [loweredInternalYoungWeight, hrow]

private theorem existsNormalizedPaddedPieriRaising_metriccodes2_9210a270
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : PaddedPieriLowerRow target) :
    ∃ A : HarmonicYoungSpace (n := n)
        (loweredInternalYoungWeight target row.val) →ₗᵢ[ℝ]
          (SpherePacking.Euclidean n ⊗[ℝ]
            HarmonicYoungSpace (n := n) target),
      ∀ a b : Fin n,
        A.toLinearMap.comp
            (youngAmbientRotation
              (loweredInternalYoungWeight target row.val) a b) =
          (ClebschRotation.tensorAmbientRotation target a b).comp
            A.toLinearMap := by
  let low := loweredInternalYoungWeight target row.val
  let mu : Fin r → ℕ := fun i => target i.succ
  have hrecover : raiseWeight low row.val = target :=
    raiseWeight_loweredInternalYoungWeight target row.val row.property.1
  have htail : FiniteInterlacing n target mu :=
    target_tail_finiteInterlacing_metriccodes2_9210a270 hn target hdom
  have hlowtail : FiniteInterlacing n low mu :=
    lowered_target_tail_finiteInterlacing_metriccodes2_9210a270 hn target hdom
      row.val row.property.2
  obtain ⟨c, hc, hinner, _⟩ :=
    canonicalEdgeRaisingGram_of_signature_eq low target mu row.val
      hrecover.symm hlowtail htail
  let hdegree : (∑ i, target i) = (∑ i, low i) + 1 :=
    loweredInternalYoungWeight_sum_add_one target row.val row.property.1
  let A := normalizedYoungClebschRaise target low hdegree row.val c hc hinner
  refine ⟨A, ?_⟩
  intro a b
  exact boundaryNormalizedYoungClebschRaise_rotation_intertwine
    target low hdegree row.val c hc hinner a b

def normalizedPaddedPieriRaising
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : PaddedPieriLowerRow target) :
    HarmonicYoungSpace (n := n)
        (loweredInternalYoungWeight target row.val) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target) :=
  Classical.choose (existsNormalizedPaddedPieriRaising_metriccodes2_9210a270 hn target hdom row)

theorem normalizedPaddedPieriRaising_rotation_intertwine
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : PaddedPieriLowerRow target) (a b : Fin n) :
    (normalizedPaddedPieriRaising hn target hdom row).toLinearMap.comp
        (youngAmbientRotation
          (loweredInternalYoungWeight target row.val) a b) =
      (ClebschRotation.tensorAmbientRotation target a b).comp
        (normalizedPaddedPieriRaising hn target hdom row).toLinearMap :=
  Classical.choose_spec
    (existsNormalizedPaddedPieriRaising_metriccodes2_9210a270 hn target hdom row) a b

end AllRankGTTensorPieriNormalizedChannels

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankOrthogonalTensorPieriActualChannels

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalTensorPieriDimension
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTensorPieriNormalizedChannels
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschCompleteness
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity

def paddedOrthogonalTensorPieriChannel
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target) :
    (i : PaddedPieriChannel target) →
      HarmonicYoungSpace (n := n) (paddedPieriSource target i) →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) target)
  | Sum.inl row =>
      normalizedPaddedPieriLower target hdom row.val row.property
  | Sum.inr row =>
      normalizedPaddedPieriRaising hn target hdom row

theorem paddedOrthogonalTensorPieriChannel_rotation_intertwine
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (i : PaddedPieriChannel target) (a b : Fin n) :
    (paddedOrthogonalTensorPieriChannel hn target hdom i).toLinearMap.comp
        (youngAmbientRotation (paddedPieriSource target i) a b) =
      (ClebschRotation.tensorAmbientRotation target a b).comp
        (paddedOrthogonalTensorPieriChannel hn target hdom i).toLinearMap := by
  cases i with
  | inl row =>
      exact normalizedPaddedPieriLower_rotation_intertwine
        target hdom row.val row.property a b
  | inr row =>
      exact normalizedPaddedPieriRaising_rotation_intertwine
        hn target hdom row a b

theorem paddedOrthogonalTensorPieri_finrank
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (hzero : target (Fin.last r) = 0) :
    n * Module.finrank ℝ (HarmonicYoungSpace (n := n) target) =
      ∑ i : PaddedPieriChannel target,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n) (paddedPieriSource target i)) := by
  change
    n * Module.finrank ℝ (HarmonicYoungSpace (n := n) target) =
      ∑ i : PaddedPieriRaiseRow target ⊕ PaddedPieriLowerRow target,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n) (paddedPieriSource target i))
  rw [Fintype.sum_sum_type]
  exact (finrank_harmonicYoung_tensorPieri hn target hdom hzero).symm

theorem paddedOrthogonalTensorPieri_iSup_range_eq_top
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (hzero : target (Fin.last r) = 0) :
    (⨆ i : PaddedPieriChannel target,
      LinearMap.range
        (paddedOrthogonalTensorPieriChannel hn target hdom i).toLinearMap) =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) target)) := by
  apply actualTensorClebsch_iSup_range_eq_top_of_finrank
    (by omega) target hdom (paddedPieriSource target)
    (paddedPieriSource_isOneBoxNeighbor target)
    (paddedPieriSource_injective target)
    (paddedOrthogonalTensorPieriChannel hn target hdom)
    (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn target hdom)
  exact paddedOrthogonalTensorPieri_finrank hn target hdom hzero

end HigherYoungAllRankOrthogonalTensorPieriActualChannels

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankZeroRowTensorCasimirConjugacy

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

@[simp] theorem allRankCasimirEigenvalue_appendZeroWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    allRankCasimirEigenvalue n (appendZeroWeight lam) =
      allRankCasimirEigenvalue n lam := by
  unfold allRankCasimirEigenvalue
  rw [Fin.sum_univ_castSucc]
  simp

def zeroRowTensorIsometryEquiv {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) ≃ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :=
  (appendZeroRowIsometryEquiv (n := n) lam).lTensor
    (SpherePacking.Euclidean n)

@[simp] theorem zeroRowTensorIsometryEquiv_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    zeroRowTensorIsometryEquiv lam (v ⊗ₜ[ℝ] p) =
      v ⊗ₜ[ℝ] appendZeroRowIsometryEquiv lam p := rfl

@[simp] theorem zeroRowTensorIsometryEquiv_symm_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :
    (zeroRowTensorIsometryEquiv lam).symm (v ⊗ₜ[ℝ] p) =
      v ⊗ₜ[ℝ] (appendZeroRowIsometryEquiv lam).symm p := rfl

theorem zeroRowTensorIsometryEquiv_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (zeroRowTensorIsometryEquiv lam).toLinearMap.comp
        (tensorAmbientRotation lam a b) =
      (tensorAmbientRotation (appendZeroWeight lam) a b).comp
        (zeroRowTensorIsometryEquiv lam).toLinearMap := by
  apply TensorProduct.ext'
  intro v p
  change zeroRowTensorIsometryEquiv lam
      (tensorAmbientRotation lam a b (v ⊗ₜ[ℝ] p)) =
    tensorAmbientRotation (appendZeroWeight lam) a b
      (zeroRowTensorIsometryEquiv lam (v ⊗ₜ[ℝ] p))
  simp only [tensorAmbientRotation_tmul, map_add,
    zeroRowTensorIsometryEquiv_tmul]
  congr 1
  exact congrArg (fun q => v ⊗ₜ[ℝ] q)
    (LinearMap.congr_fun
      (appendZeroRowIsometryEquiv_rotation_intertwine lam a b) p)

theorem zeroRowTensorIsometryEquiv_symm_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (tensorAmbientRotation (appendZeroWeight lam) a b) =
      (tensorAmbientRotation lam a b).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply TensorProduct.ext'
  intro v p
  change (zeroRowTensorIsometryEquiv (n := n) lam).symm
      (tensorAmbientRotation (appendZeroWeight lam) a b (v ⊗ₜ[ℝ] p)) =
    tensorAmbientRotation lam a b
      ((zeroRowTensorIsometryEquiv (n := n) lam).symm (v ⊗ₜ[ℝ] p))
  simp only [tensorAmbientRotation_tmul, map_add,
    zeroRowTensorIsometryEquiv_symm_tmul]
  congr 1
  exact congrArg (fun q => v ⊗ₜ[ℝ] q)
    (LinearMap.congr_fun
      (appendZeroRowIsometryEquiv_symm_rotation_intertwine lam a b) p)

theorem zeroRowTensorIsometryEquiv_symm_tensorCasimir_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (gtTensorCasimir (appendZeroWeight lam)) =
      (gtTensorCasimir lam).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  have hrot (a b : Fin n)
      (y : SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :
      (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap
          (tensorAmbientRotation (appendZeroWeight lam) a b y) =
        tensorAmbientRotation lam a b
          ((zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap y) :=
    LinearMap.congr_fun
      (zeroRowTensorIsometryEquiv_symm_rotation_intertwine lam a b) y
  simp only [LinearMap.comp_apply, gtTensorCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, map_smul, map_sum, map_neg]
  simp_rw [hrot]

theorem zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (gtRelativeCasimir (appendZeroWeight lam)) =
      (gtRelativeCasimir lam).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun
    (zeroRowTensorIsometryEquiv_symm_tensorCasimir_intertwine lam) x
  simp only [LinearMap.comp_apply] at h
  simp only [gtRelativeCasimir, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub]
  rw [allRankCasimirEigenvalue_appendZeroWeight, h]

end AllRankZeroRowTensorCasimirConjugacy

namespace AllRankGTRelativeCasimirZeroRowTransport

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.ThreeRowYoungBranching

@[simp] theorem ambientShift_appendZeroWeight_castSucc
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    HigherChannel.ambientShift n (appendZeroWeight lam) i.castSucc =
      HigherChannel.ambientShift n lam i := by
  simp [HigherChannel.ambientShift]

def retainedPaddedPieriChannel {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    PaddedPieriChannel (appendZeroWeight lam) → Prop
  | Sum.inl row => row.val ≠ Fin.last (r + 1)
  | Sum.inr _ => True

theorem paddedPieriLowerRow_ne_last {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (row : PaddedPieriLowerRow (appendZeroWeight lam)) :
    row.val ≠ Fin.last (r + 1) := by
  intro h
  have hpos := row.property.1
  rw [h, appendZeroWeight_last] at hpos
  omega

theorem raiseWeight_appendZeroWeight_castSucc
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    raiseWeight (appendZeroWeight lam) row.castSucc =
      appendZeroWeight (raiseWeight lam row) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [raiseWeight, appendZeroWeight_last,
      Function.update_of_ne (Ne.symm (Fin.castSucc_ne_last row))]
  · by_cases h : j = row
    · subst j
      simp [raiseWeight]
    · have hcast : j.castSucc ≠ row.castSucc := by
        intro h'
        exact h (Fin.ext (congrArg (fun k : Fin (r + 2) => k.val) h'))
      simp [raiseWeight, h, hcast]

theorem loweredInternalYoungWeight_appendZeroWeight_castSucc
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    loweredInternalYoungWeight (appendZeroWeight lam) row.castSucc =
      appendZeroWeight (loweredInternalYoungWeight lam row) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [loweredInternalYoungWeight, appendZeroWeight_last,
      Function.update_of_ne (Ne.symm (Fin.castSucc_ne_last row))]
  · by_cases h : j = row
    · subst j
      simp [loweredInternalYoungWeight]
    · have hcast : j.castSucc ≠ row.castSucc := by
        intro h'
        exact h (Fin.ext (congrArg (fun k : Fin (r + 2) => k.val) h'))
      simp [loweredInternalYoungWeight, h, hcast]

def retainedPaddedPieriSignedNode {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    {i : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam i} → Fin (r + 1) × Bool
  | ⟨Sum.inl row, hrow⟩ => ⟨row.val.castPred hrow, true⟩
  | ⟨Sum.inr row, _⟩ =>
      ⟨row.val.castPred (paddedPieriLowerRow_ne_last lam row), false⟩

def retainedPaddedPieriPhysicalSource {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    {i : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam i} → Fin (r + 1) → ℕ
  | ⟨Sum.inl row, hrow⟩ =>
      raiseWeight lam (row.val.castPred hrow)
  | ⟨Sum.inr row, _⟩ =>
      loweredInternalYoungWeight lam
        (row.val.castPred (paddedPieriLowerRow_ne_last lam row))

theorem paddedPieriSource_retained_eq_appendZero
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i : {j : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam j}) :
    paddedPieriSource (appendZeroWeight lam) i.val =
      appendZeroWeight (retainedPaddedPieriPhysicalSource lam i) := by
  rcases i with ⟨(row | row), hrow⟩
  · change raiseWeight (appendZeroWeight lam) row.val =
      appendZeroWeight (raiseWeight lam (row.val.castPred hrow))
    calc
      raiseWeight (appendZeroWeight lam) row.val =
          raiseWeight (appendZeroWeight lam)
            (row.val.castPred hrow).castSucc := by
              erw [Fin.castSucc_castPred]
      _ = _ := raiseWeight_appendZeroWeight_castSucc lam _
  · change loweredInternalYoungWeight (appendZeroWeight lam) row.val =
      appendZeroWeight (loweredInternalYoungWeight lam
        (row.val.castPred (paddedPieriLowerRow_ne_last lam row)))
    calc
      loweredInternalYoungWeight (appendZeroWeight lam) row.val =
          loweredInternalYoungWeight (appendZeroWeight lam)
            (row.val.castPred
              (paddedPieriLowerRow_ne_last lam row)).castSucc := by
                erw [Fin.castSucc_castPred]
      _ = _ := loweredInternalYoungWeight_appendZeroWeight_castSucc lam _

theorem retainedPaddedPieriSignedNode_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (retainedPaddedPieriSignedNode lam) := by
  intro i j hij
  rcases i with ⟨(a | a), ha⟩
  · rcases j with ⟨(b | b), hb⟩
    · have hrow := congrArg Prod.fst hij
      change a.val.castPred ha = b.val.castPred hb at hrow
      have hab : a.val = b.val :=
        Fin.ext (congrArg (fun k : Fin (r + 1) => k.val) hrow)
      apply Subtype.ext
      exact congrArg Sum.inl (Subtype.ext hab)
    · have hsign := congrArg Prod.snd hij
      simp [retainedPaddedPieriSignedNode] at hsign
  · rcases j with ⟨(b | b), hb⟩
    · have hsign := congrArg Prod.snd hij
      simp [retainedPaddedPieriSignedNode] at hsign
    · have hrow := congrArg Prod.fst hij
      change a.val.castPred (paddedPieriLowerRow_ne_last lam a) =
        b.val.castPred (paddedPieriLowerRow_ne_last lam b) at hrow
      have hab : a.val = b.val :=
        Fin.ext (congrArg (fun k : Fin (r + 1) => k.val) hrow)
      apply Subtype.ext
      exact congrArg Sum.inr (Subtype.ext hab)

theorem signedNode_appendZeroWeight_retained_raise
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : PaddedPieriRaiseRow (appendZeroWeight lam))
    (hrow : row.val ≠ Fin.last (r + 1)) :
    signedNode (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, true) =
      signedNode (HigherChannel.ambientShift n lam)
        (retainedPaddedPieriSignedNode lam
          ⟨Sum.inl row, hrow⟩) := by
  change HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
    HigherChannel.ambientShift n lam (row.val.castPred hrow)
  calc
    HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
        HigherChannel.ambientShift n (appendZeroWeight lam)
          (row.val.castPred hrow).castSucc := by
            erw [Fin.castSucc_castPred]
    _ = _ := ambientShift_appendZeroWeight_castSucc lam _

theorem signedNode_appendZeroWeight_retained_lower
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : PaddedPieriLowerRow (appendZeroWeight lam)) :
    signedNode (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, false) =
      signedNode (HigherChannel.ambientShift n lam)
        (retainedPaddedPieriSignedNode lam
          ⟨Sum.inr row, trivial⟩) := by
  change -HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
    -HigherChannel.ambientShift n lam
      (row.val.castPred (paddedPieriLowerRow_ne_last lam row))
  congr 1
  calc
    HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
        HigherChannel.ambientShift n (appendZeroWeight lam)
          (row.val.castPred
            (paddedPieriLowerRow_ne_last lam row)).castSucc := by
              erw [Fin.castSucc_castPred]
    _ = _ := ambientShift_appendZeroWeight_castSucc lam _

def zeroRowTransportPaddedPieriChannel
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam))) :
    E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearIsometry.comp A

@[simp] theorem zeroRowTransportPaddedPieriChannel_apply
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam)))
    (p : E) :
    zeroRowTransportPaddedPieriChannel lam A p =
      (zeroRowTensorIsometryEquiv (n := n) lam).symm (A p) := rfl

theorem zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam)))
    (hconj :
      (gtRelativeCasimir (n := n) lam).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap =
      (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (gtRelativeCasimir (n := n) (appendZeroWeight lam)))
    (c : ℝ) (p : E)
    (heigen : gtRelativeCasimir (n := n) (appendZeroWeight lam) (A p) =
      c • A p) :
    gtRelativeCasimir (n := n) lam
        (zeroRowTransportPaddedPieriChannel lam A p) =
      c • zeroRowTransportPaddedPieriChannel lam A p := by
  have h := LinearMap.congr_fun hconj (A p)
  change gtRelativeCasimir (n := n) lam
      ((zeroRowTensorIsometryEquiv (n := n) lam).symm (A p)) =
    (zeroRowTensorIsometryEquiv (n := n) lam).symm
      (gtRelativeCasimir (n := n) (appendZeroWeight lam) (A p)) at h
  rw [heigen, map_smul] at h
  exact h

theorem transportedPaddedPieriChannel_eigen_of_retained
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i : {j : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam j})
    (p : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight lam) i.val)) :
    gtRelativeCasimir (n := n) lam
        (zeroRowTransportPaddedPieriChannel lam
          (paddedOrthogonalTensorPieriChannel
            hn (appendZeroWeight lam) hdom i.val) p) =
      signedNode (HigherChannel.ambientShift n lam)
          (retainedPaddedPieriSignedNode lam i) •
        zeroRowTransportPaddedPieriChannel lam
          (paddedOrthogonalTensorPieriChannel
            hn (appendZeroWeight lam) hdom i.val) p := by
  rcases i with ⟨(row | row), hrow⟩
  · have hchannel := gtRelativeCasimir_raise_channel
      (appendZeroWeight lam) row.val
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inl row)).toLinearMap
      (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
        (appendZeroWeight lam) hdom (Sum.inl row)) p
    have htransport := zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
      lam
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inl row))
      (zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine lam).symm
      (signedNode
        (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, true)) p hchannel
    rw [signedNode_appendZeroWeight_retained_raise lam row hrow]
      at htransport
    exact htransport
  · have hsource : appendZeroWeight lam =
        raiseWeight
          (paddedPieriSource (appendZeroWeight lam) (Sum.inr row)) row.val := by
      simpa using
        (raiseWeight_loweredInternalYoungWeight
          (appendZeroWeight lam) row.val row.property.1).symm
    have hchannel := gtRelativeCasimir_lower_channel
      (appendZeroWeight lam)
      (paddedPieriSource (appendZeroWeight lam) (Sum.inr row)) row.val
      hsource
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inr row)).toLinearMap
      (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
        (appendZeroWeight lam) hdom (Sum.inr row)) p
    have htransport := zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
      lam
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inr row))
      (zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine lam).symm
      (signedNode
        (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, false)) p hchannel
    rw [signedNode_appendZeroWeight_retained_lower lam row] at htransport
    exact htransport

end AllRankGTRelativeCasimirZeroRowTransport

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators

namespace HigherYoungAllRankGTArrowheadSchurComplement

open MetricCodes.Spherical.HigherChannel

def gtStabilizerArrowheadNode {r : ℕ} (rho : ℝ) (M : Fin r → ℝ) :
    Unit ⊕ (Fin r × Bool) → ℝ
  | .inl _ => -rho
  | .inr (m, true) => M m - 1 / 2
  | .inr (m, false) => -M m - 1 / 2

@[simp] theorem gtStabilizerArrowheadNode_pos {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) (m : Fin r) :
    gtStabilizerArrowheadNode rho M (.inr (m, true)) =
      M m - 1 / 2 := rfl

@[simp] theorem gtStabilizerArrowheadNode_neg {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) (m : Fin r) :
    gtStabilizerArrowheadNode rho M (.inr (m, false)) =
      -M m - 1 / 2 := rfl

def gtStabilizerArrowheadMinor {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) : Polynomial ℝ :=
  Lagrange.nodal
    (Finset.univ : Finset (Unit ⊕ (Fin r × Bool)))
    (gtStabilizerArrowheadNode rho M)

theorem gtStabilizerArrowheadMinor_eq_channelNumerator {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) :
    gtStabilizerArrowheadMinor rho M =
      channelNumeratorPolynomial rho M := by
  classical
  unfold gtStabilizerArrowheadMinor Lagrange.nodal
    channelNumeratorPolynomial
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique, Fintype.prod_prod_type,
    Fintype.prod_bool]
  congr 1
  · simp [gtStabilizerArrowheadNode]
  · apply Finset.prod_congr rfl
    intro m _
    simp only [gtStabilizerArrowheadNode, map_sub, map_neg, map_add]
    ring

end HigherYoungAllRankGTArrowheadSchurComplement

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators InnerProductSpace

namespace AllRankGTInvalidRowCharacteristicMinorVanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem not_interlaces_raiseWeight_iff_upperWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (row : Fin (r + 1)) :
    ¬ Interlaces lam (raiseWeight mu row) ↔
      lam row.castSucc = mu row := by
  constructor
  · intro hbad
    by_contra hne
    have hstrict : mu row < lam row.castSucc := by
      have hle := (h row).1
      omega
    apply hbad
    intro j
    by_cases hj : j = row
    · subst j
      simp only [raiseWeight, Function.update_self]
      constructor
      · omega
      · have hle := (h row).2
        omega
    · simpa [raiseWeight, hj] using h j
  · intro hwall hraise
    have hupper := (hraise row).1
    simp [raiseWeight, hwall] at hupper

theorem not_interlaces_loweredInternalYoungWeight_iff_lowerWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (row : Fin (r + 1))
    (hpositive : 0 < mu row) :
    ¬ Interlaces lam (loweredInternalYoungWeight mu row) ↔
      lam row.succ = mu row := by
  constructor
  · intro hbad
    by_contra hne
    have hstrict : lam row.succ < mu row := by
      have hle := (h row).2
      omega
    apply hbad
    intro j
    by_cases hj : j = row
    · subst j
      simp only [loweredInternalYoungWeight, Function.update_self]
      constructor
      · have hle := (h row).1
        omega
      · omega
    · simpa [loweredInternalYoungWeight, hj] using h j
  · intro hwall hlower
    have hlowerwall := (hlower row).2
    simp [loweredInternalYoungWeight, hwall] at hlowerwall
    omega

theorem negativeStabilizerNode_eq_negativeAmbient_of_upperWall
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.castSucc = mu row) :
    gtStabilizerArrowheadNode
        (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, false)) =
      signedNode (ambientShift (n + 1) lam)
        (row.castSucc, false) := by
  simp [gtStabilizerArrowheadNode_neg, signedNode,
    stabilizerShift, ambientShift, hwall]
  ring

theorem positiveStabilizerNode_eq_positiveAmbient_of_lowerWall
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.succ = mu row) :
    gtStabilizerArrowheadNode
        (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, true)) =
      signedNode (ambientShift (n + 1) lam) (row.succ, true) := by
  simp [gtStabilizerArrowheadNode_pos, signedNode,
    stabilizerShift, ambientShift, hwall]
  ring

theorem not_interlaces_raiseAmbient_of_lowerWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.succ = mu row) :
    ¬ Interlaces (raiseWeight lam row.succ) mu := by
  intro h
  have hbad := (h row).2
  simp [raiseWeight, hwall] at hbad

theorem not_interlaces_lowerAmbient_of_upperWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.castSucc = mu row)
    (hpositive : 0 < lam row.castSucc) :
    ¬ Interlaces (loweredInternalYoungWeight lam row.castSucc) mu := by
  intro h
  have hbad := (h row).1
  simp [loweredInternalYoungWeight, hwall] at hbad
  omega

theorem gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1)) (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, false))) =
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (signedNode (ambientShift (n + 1) lam)
            (row.castSucc, false)) *
        gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
          (row.castSucc, false) := by
  rw [negativeStabilizerNode_eq_negativeAmbient_of_upperWall lam mu row
    ((not_interlaces_raiseWeight_iff_upperWall lam mu h row).mp hbad)]
  exact gtAxisCompressedCharacteristicMinor_eval_signedNode
    lam mu h hgram hfinite p q (row.castSucc, false)

theorem lowerWall_of_invalid_lower_stabilizer
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row)) :
    lam row.succ = mu row := by
  rcases hbad with hzero | hnot
  · have hle := (h row).2
    omega
  · by_cases hzero : mu row = 0
    · have hle := (h row).2
      omega
    · exact
        (not_interlaces_loweredInternalYoungWeight_iff_lowerWall
          lam mu h row (Nat.pos_of_ne_zero hzero)).mp hnot

theorem gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, true))) =
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (signedNode (ambientShift (n + 1) lam) (row.succ, true)) *
        gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
          (row.succ, true) := by
  rw [positiveStabilizerNode_eq_positiveAmbient_of_lowerWall lam mu row
    (lowerWall_of_invalid_lower_stabilizer lam mu h row hbad)]
  exact gtAxisCompressedCharacteristicMinor_eval_signedNode
    lam mu h hgram hfinite p q (row.succ, true)

theorem gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1)) (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hzero : gtAxisCompressedSignedProjectorCoefficient
      lam mu h hgram p q (row.castSucc, false) = 0) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, false))) = 0 := by
  rw [gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode
    lam mu h hgram hfinite row hbad p q, hzero, mul_zero]

theorem gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hzero : gtAxisCompressedSignedProjectorCoefficient
      lam mu h hgram p q (row.succ, true) = 0) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, true))) = 0 := by
  rw [gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode
    lam mu h hgram hfinite row hbad p q, hzero, mul_zero]

end AllRankGTInvalidRowCharacteristicMinorVanishing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators InnerProductSpace

namespace AllRankTensorClebschSpectralProjection

open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation

theorem orthogonalChannelSelector_apply_eq_comp_adjoint_of_mem_span
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (P : Module.End ℝ V) (selected : ι)
    (hselector : ∀ (j : ι) (p : E j),
      P (A j p) = if selected = j then A j p else 0)
    (x : V)
    (hx : x ∈ (⨆ j : ι, LinearMap.range (A j).toLinearMap)) :
    P x =
      ((A selected).toLinearMap.comp
        (A selected).toLinearMap.adjoint) x := by
  have hadjoint_zero (i j : ι) (hij : i ≠ j) (p : E j) :
      (A i).toLinearMap.adjoint (A j p) = 0 := by
    apply ext_inner_left ℝ
    intro q
    rw [LinearMap.adjoint_inner_right, inner_zero_right]
    exact horth i j hij q p
  have hadjoint_self (i : ι) (p : E i) :
      (A i).toLinearMap.adjoint (A i p) = p :=
    LinearMap.congr_fun (A i).adjoint_comp_self' p
  let Q : Module.End ℝ V :=
    (A selected).toLinearMap.comp (A selected).toLinearMap.adjoint
  have hle : (⨆ j : ι, LinearMap.range (A j).toLinearMap) ≤
      LinearMap.ker (P - Q) := by
    apply iSup_le
    intro j
    rintro _ ⟨p, rfl⟩
    change (P - Q) (A j p) = 0
    simp only [LinearMap.sub_apply, Q, LinearMap.comp_apply]
    rw [hselector j p]
    by_cases h : selected = j
    · subst j
      simp [hadjoint_self]
    · simp [h, hadjoint_zero selected j h p]
  have hzero := hle hx
  change (P - Q) x = 0 at hzero
  exact sub_eq_zero.mp hzero

theorem cartanCharacteristicProjector_eq_channel_comp_adjoint_of_complete
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : ι → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hcomplete : (⨆ i : ι, LinearMap.range (A i).toLinearMap) = ⊤)
    (heigen : ∀ (i : ι) (p : E i), T (A i p) = nodes i • A i p)
    (selected : ι) :
    cartanCharacteristicInterpolationProjector nodes T selected =
      (A selected).toLinearMap.comp (A selected).toLinearMap.adjoint := by
  have hadjoint_zero (i j : ι) (hij : i ≠ j) (p : E j) :
      (A i).toLinearMap.adjoint (A j p) = 0 := by
    apply ext_inner_left ℝ
    intro q
    rw [LinearMap.adjoint_inner_right, inner_zero_right]
    exact horth i j hij q p
  have hadjoint_self (i : ι) (p : E i) :
      (A i).toLinearMap.adjoint (A i p) = p := by
    exact LinearMap.congr_fun (A i).adjoint_comp_self' p
  let P : Module.End ℝ V :=
    cartanCharacteristicInterpolationProjector nodes T selected
  let Q : Module.End ℝ V :=
    (A selected).toLinearMap.comp (A selected).toLinearMap.adjoint
  have hle : (⨆ j : ι, LinearMap.range (A j).toLinearMap) ≤
      LinearMap.ker (P - Q) := by
    apply iSup_le
    intro j
    rintro _ ⟨p, rfl⟩
    change (P - Q) (A j p) = 0
    simp only [LinearMap.sub_apply, P, Q, LinearMap.comp_apply]
    rw [cartanCharacteristicInterpolationProjector_apply_of_eigenvector
      nodes T hnode selected j (A j p) (heigen j p)]
    by_cases h : selected = j
    · subst j
      simp [hadjoint_self]
    · simp [h, hadjoint_zero selected j h p]
  rw [hcomplete] at hle
  apply LinearMap.ext
  intro x
  have hx := hle (show x ∈ (⊤ : Submodule ℝ V) from trivial)
  change (P - Q) x = 0 at hx
  exact sub_eq_zero.mp hx

end AllRankTensorClebschSpectralProjection

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAbsentSignedProjectorOnRetainedSpan

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschSpectralProjection
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherChannel

theorem cartanCharacteristicProjector_apply_eq_zero_of_absent_eigenchannel_span
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (nodes : κ → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V) (selected : κ)
    (channelIndex : ι → κ)
    (A : (i : ι) → E i →ₗ[ℝ] V)
    (heigen : ∀ (i : ι) (p : E i),
      T (A i p) = nodes (channelIndex i) • A i p)
    (habsent : ∀ i : ι, selected ≠ channelIndex i)
    (x : V) (hx : x ∈ (⨆ i : ι, LinearMap.range (A i))) :
    cartanCharacteristicInterpolationProjector nodes T selected x = 0 := by
  let P := cartanCharacteristicInterpolationProjector nodes T selected
  have hle : (⨆ i : ι, LinearMap.range (A i)) ≤ LinearMap.ker P := by
    apply iSup_le
    intro i
    rintro _ ⟨p, rfl⟩
    change P (A i p) = 0
    dsimp [P]
    rw [cartanCharacteristicInterpolationProjector_apply_of_eigenvector
      nodes T hnode selected (channelIndex i) (A i p) (heigen i p),
      if_neg (habsent i)]
  exact hle hx

theorem cartanCharacteristicProjector_apply_eq_zero_of_matching_adjoint_zero
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : κ → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V) (selected : κ)
    (channelIndex : ι → κ) (hindex : Function.Injective channelIndex)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (heigen : ∀ (i : ι) (p : E i),
      T (A i p) = nodes (channelIndex i) • A i p)
    (x : V)
    (hx : x ∈ (⨆ i : ι, LinearMap.range (A i).toLinearMap))
    (hzero : ∀ i : ι, channelIndex i = selected →
      (A i).toLinearMap.adjoint x = 0) :
    cartanCharacteristicInterpolationProjector nodes T selected x = 0 := by
  classical
  by_cases hmatch : ∃ i : ι, channelIndex i = selected
  · obtain ⟨i, hi⟩ := hmatch
    have hselector (j : ι) (p : E j) :
        cartanCharacteristicInterpolationProjector nodes T selected (A j p) =
          if i = j then A j p else 0 := by
      rw [cartanCharacteristicInterpolationProjector_apply_of_eigenvector
        nodes T hnode selected (channelIndex j) (A j p) (heigen j p)]
      by_cases hij : i = j
      · subst j
        simp [hi]
      · have hne : selected ≠ channelIndex j := by
          intro heq
          exact hij (hindex (hi.trans heq))
        simp [hij, hne]
    rw [orthogonalChannelSelector_apply_eq_comp_adjoint_of_mem_span
      A horth (cartanCharacteristicInterpolationProjector nodes T selected)
      i hselector x hx, LinearMap.comp_apply, hzero i hi, map_zero]
  · apply cartanCharacteristicProjector_apply_eq_zero_of_absent_eigenchannel_span
      nodes hnode T selected channelIndex (fun i => (A i).toLinearMap)
      heigen _ x hx
    intro i h
    exact hmatch ⟨i, h.symm⟩

theorem gtCharacteristicProjector_apply_eq_zero_of_matching_adjoint_zero
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n target mu)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (channelIndex : ι → Fin (r + 1) × Bool)
    (hindex : Function.Injective channelIndex)
    (A : (i : ι) → E i →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (heigen : ∀ (i : ι) (p : E i),
      gtRelativeCasimir target (A i p) =
        signedNode (ambientShift n target) (channelIndex i) • A i p)
    (selected : Fin (r + 1) × Bool)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target)
    (hx : x ∈ (⨆ i : ι, LinearMap.range (A i).toLinearMap))
    (hzero : ∀ i : ι, channelIndex i = selected →
      (A i).toLinearMap.adjoint x = 0) :
    gtCharacteristicProjector target selected x = 0 := by
  change cartanCharacteristicInterpolationProjector
    (signedNode (ambientShift n target))
      (gtRelativeCasimir target) selected x = 0
  apply cartanCharacteristicProjector_apply_eq_zero_of_matching_adjoint_zero
    (signedNode (ambientShift n target))
    (signedNode_injective hfinite.ambientShift_pos
      hfinite.ambientShift_strictAnti.injective)
    (gtRelativeCasimir target) selected channelIndex hindex A horth heigen
    x hx hzero

end AllRankGTAbsentSignedProjectorOnRetainedSpan

end

noncomputable section

set_option autoImplicit false

namespace AllRankGTInvalidFullBranchExclusion

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidRowCharacteristicMinorVanishing
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem interlaces_of_fullBranchSignature_eq_appendZeroWeight
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (nu : FullBranchWeight lam)
    (hsignature : fullBranchSignature nu = appendZeroWeight mu) :
    Interlaces lam mu := by
  intro i
  have hi :=
    fullBranchSignature_interlaces_appendZeroWeight lam nu i.castSucc
  rw [hsignature] at hi
  simpa [← Fin.castSucc_succ] using hi

theorem fullBranchSignature_ne_appendZeroWeight_of_not_interlaces
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hbad : ¬ Interlaces lam mu)
    (nu : FullBranchWeight lam) :
    fullBranchSignature nu ≠ appendZeroWeight mu := by
  intro heq
  exact hbad
    (interlaces_of_fullBranchSignature_eq_appendZeroWeight lam mu nu heq)

end AllRankGTInvalidFullBranchExclusion

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace

namespace AllRankGTIllegalStabilizerIntertwiner

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidFullBranchExclusion
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem appendZeroWeight_antitone_metriccodes2_2d029a10 {r : ℕ}
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu) :
    Antitone (appendZeroWeight mu) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last (r + 1) := by
        apply Fin.ext
        have hbound := j.isLt
        change r + 1 ≤ j.val at hij
        change j.val = r + 1
        omega
      subst j
      exact le_rfl
  | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
          have hle : i ≤ j := by simpa using hij
          simpa using hmu hle

theorem illegalYoungStabilizerIntertwiner_eq_zero
    {r n : ℕ} (S : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hn : 2 * (r + 2) + 2 ≤ n)
    (hdomS : Antitone S) (hdomMu : Antitone mu)
    (hbad : ¬ Interlaces S mu)
    (A : HarmonicYoungSpace (n := n) (appendZeroWeight mu) →ₗ[ℝ]
      HarmonicYoungSpace (n := n + 1) S)
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation (appendZeroWeight mu) a b) =
        (youngAmbientRotation S a.castSucc b.castSucc).comp A) :
    A = 0 := by
  have hnbranch : 2 * (r + 1) + 5 ≤ n + 1 := by omega
  have hdomPadded := appendZeroWeight_antitone_metriccodes2_2d029a10 mu hdomMu
  have hcross (nu : FullBranchWeight S) :
      (canonicalFullBranchFibre S hnbranch nu).toLinearMap.adjoint.comp A =
        0 := by
    have hne : appendZeroWeight mu ≠ fullBranchSignature nu := by
      intro heq
      exact fullBranchSignature_ne_appendZeroWeight_of_not_interlaces
        S mu hbad nu heq.symm
    apply youngRotationIntertwiner_eq_zero_of_signature_ne
      (by omega : 2 * ((r + 1) + 1) + 2 ≤ n)
      (appendZeroWeight mu) (fullBranchSignature nu)
      hdomPadded hne
    intro a b
    exact crossGram_intertwines_of_skew
      (canonicalFullBranchFibre S hnbranch nu).toLinearMap A
      (youngAmbientRotation (fullBranchSignature nu) a b)
      (youngAmbientRotation (appendZeroWeight mu) a b)
      (youngAmbientRotation S a.castSucc b.castSucc)
      (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
      (youngAmbientRotation_adjoint S a.castSucc b.castSucc)
      (canonicalFullBranchFibre_rotation_intertwine S hnbranch nu a b)
      (hA a b)
  apply LinearMap.ext
  intro p
  have hsum := canonicalFullBranch_sum_projection
    S hnbranch hdomS (A p)
  have hprojection (nu : FullBranchWeight S) :
      (LinearMap.range
        (canonicalFullBranchFibre S hnbranch nu).toLinearMap).starProjection
          (A p) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    apply ((LinearMap.range
      (canonicalFullBranchFibre S hnbranch nu).toLinearMap).mem_orthogonal'
        (A p)).mpr
    rintro _ ⟨q, rfl⟩
    have hzero := LinearMap.congr_fun (hcross nu) p
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzero
    rw [real_inner_comm,
      ← LinearMap.adjoint_inner_right
        (canonicalFullBranchFibre S hnbranch nu).toLinearMap q (A p),
      hzero, inner_zero_right]
  simp only [hprojection, Finset.sum_const_zero] at hsum
  simpa using hsum.symm

end AllRankGTIllegalStabilizerIntertwiner

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankGTAxisTensorRotationIntertwining

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem euclideanAmbientRotation_castSucc_last
    {n : ℕ} (a b : Fin n) :
    euclideanAmbientRotation a.castSucc b.castSucc
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) = 0 := by
  simp [euclideanAmbientRotation_apply, EuclideanSpace.basisFun_apply,
    Fin.castSucc_ne_last, ne_eq]

theorem canonicalGelfandTsetlinAxisTensor_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (a b : Fin n) :
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply,
    canonicalGelfandTsetlinAxisTensor_apply,
    tensorAmbientRotation_tmul,
    euclideanAmbientRotation_castSucc_last,
    TensorProduct.zero_tmul, zero_add]
  congr 1
  exact LinearMap.congr_fun
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam mu h hgram a b) p

end HigherYoungAllRankGTAxisTensorRotationIntertwining

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTNoninterlacingTensorChannelAxisOrthogonality

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTIllegalStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem paddedPieriSource_antitone
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i : PaddedPieriChannel lam) : Antitone (paddedPieriSource lam i) := by
  cases i with
  | inl row => exact row.property
  | inr row => exact row.property.2

end AllRankGTNoninterlacingTensorChannelAxisOrthogonality

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTInvalidNonterminalProjectorVanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAbsentSignedProjectorOnRetainedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidRowCharacteristicMinorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNoninterlacingTensorChannelAxisOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def paddedPieriSignedChannel {r : ℕ} (lam : Fin (r + 1) → ℕ) :
    PaddedPieriChannel lam → Fin (r + 1) × Bool
  | Sum.inl row => (row.val, true)
  | Sum.inr row => (row.val, false)

@[simp] theorem paddedPieriSignedChannel_inl {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : PaddedPieriRaiseRow lam) :
    paddedPieriSignedChannel lam (Sum.inl row) = (row.val, true) := rfl

@[simp] theorem paddedPieriSignedChannel_inr {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : PaddedPieriLowerRow lam) :
    paddedPieriSignedChannel lam (Sum.inr row) = (row.val, false) := rfl

theorem paddedPieriSignedChannel_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (paddedPieriSignedChannel lam) := by
  intro i j hij
  cases i with
  | inl a =>
      cases j with
      | inl b =>
          exact congrArg Sum.inl
            (Subtype.ext (congrArg Prod.fst hij))
      | inr b =>
          have hsign := congrArg Prod.snd hij
          simp at hsign
  | inr a =>
      cases j with
      | inl b =>
          have hsign := congrArg Prod.snd hij
          simp at hsign
      | inr b =>
          exact congrArg Sum.inr
            (Subtype.ext (congrArg Prod.fst hij))

theorem paddedOrthogonalTensorPieriChannel_relativeCasimir
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (i : PaddedPieriChannel target)
    (p : HarmonicYoungSpace (n := n) (paddedPieriSource target i)) :
    gtRelativeCasimir target
        (paddedOrthogonalTensorPieriChannel hn target hdom i p) =
      signedNode (HigherChannel.ambientShift n target)
        (paddedPieriSignedChannel target i) •
        paddedOrthogonalTensorPieriChannel hn target hdom i p := by
  cases i with
  | inl row =>
      exact gtRelativeCasimir_raise_channel target row.val
        (paddedOrthogonalTensorPieriChannel hn target hdom
          (Sum.inl row)).toLinearMap
        (paddedOrthogonalTensorPieriChannel_rotation_intertwine
          hn target hdom (Sum.inl row)) p
  | inr row =>
      have hsource : target =
          raiseWeight (paddedPieriSource target (Sum.inr row)) row.val :=
        (raiseWeight_loweredInternalYoungWeight
          target row.val row.property.1).symm
      exact gtRelativeCasimir_lower_channel target
        (paddedPieriSource target (Sum.inr row)) row.val hsource
        (paddedOrthogonalTensorPieriChannel hn target hdom
          (Sum.inr row)).toLinearMap
        (paddedOrthogonalTensorPieriChannel_rotation_intertwine
          hn target hdom (Sum.inr row)) p

end AllRankGTInvalidNonterminalProjectorVanishing

namespace AllRankGTRelativeCasimirCompressedResolvent

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector

theorem gtTensorCasimir_adjoint
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (gtTensorCasimir (n := n) lam).adjoint =
      gtTensorCasimir (n := n) lam := by
  unfold gtTensorCasimir
  simp [tensorAmbientRotation_adjoint, LinearMap.neg_comp,
    LinearMap.comp_neg]

theorem gtRelativeCasimir_adjoint
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (gtRelativeCasimir (n := n) lam).adjoint =
      gtRelativeCasimir (n := n) lam := by
  unfold gtRelativeCasimir
  simp [gtTensorCasimir_adjoint]

theorem gtRelativeCasimir_isSymmetric
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (gtRelativeCasimir (n := n) lam).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint,
    LinearMap.isSelfAdjoint_iff']
  exact gtRelativeCasimir_adjoint (n := n) lam

theorem gtRelativeCasimir_eigen_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (u v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (s t : ℝ)
    (hu : gtRelativeCasimir lam u = s • u)
    (hv : gtRelativeCasimir lam v = t • v)
    (hne : s ≠ t) :
    ⟪u, v⟫_ℝ = 0 := by
  have hsym := gtRelativeCasimir_isSymmetric lam u v
  rw [hu, hv] at hsym
  rw [real_inner_smul_left u v s,
    real_inner_smul_right u v t] at hsym
  have hmul : (s - t) * ⟪u, v⟫_ℝ = 0 := by
    nlinarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

end AllRankGTRelativeCasimirCompressedResolvent

namespace AllRankGTTransportedPieriOrthogonality

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

def physicalPaddedPieriChannel {r n : ℕ}
    (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i : PaddedPieriChannel (appendZeroWeight lam)) :
    HarmonicYoungSpace (n := n)
        (paddedPieriSource (appendZeroWeight lam) i) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearIsometry.comp
    (paddedOrthogonalTensorPieriChannel hn (appendZeroWeight lam) hdom i)

theorem physicalPaddedPieriChannel_inner_eq_zero {r n : ℕ}
    (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i j : PaddedPieriChannel (appendZeroWeight lam)) (hij : i ≠ j)
    (p : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight lam) i))
    (q : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight lam) j)) :
    ⟪physicalPaddedPieriChannel hn lam hdom i p,
      physicalPaddedPieriChannel hn lam hdom j q⟫_ℝ = 0 := by
  change
    ⟪(zeroRowTensorIsometryEquiv (n := n) lam).symm
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom i p),
      (zeroRowTensorIsometryEquiv (n := n) lam).symm
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom j q)⟫_ℝ = 0
  rw [(zeroRowTensorIsometryEquiv (n := n) lam).symm.inner_map_map]
  have hne :
      paddedPieriSource (appendZeroWeight lam) i ≠
        paddedPieriSource (appendZeroWeight lam) j := by
    intro heq
    exact hij (paddedPieriSource_injective (appendZeroWeight lam) heq)
  have hzero := allRankYoungChannel_crossGram_eq_zero_of_oneBoxNeighbors
    (by omega) (appendZeroWeight lam)
    (paddedPieriSource (appendZeroWeight lam) i)
    (paddedPieriSource (appendZeroWeight lam) j)
    hdom
    (paddedPieriSource_isOneBoxNeighbor (appendZeroWeight lam) i)
    (paddedPieriSource_isOneBoxNeighbor (appendZeroWeight lam) j)
    hne
    (paddedOrthogonalTensorPieriChannel hn
      (appendZeroWeight lam) hdom i).toLinearMap
    (paddedOrthogonalTensorPieriChannel hn
      (appendZeroWeight lam) hdom j).toLinearMap
    (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
      (appendZeroWeight lam) hdom i)
    (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
      (appendZeroWeight lam) hdom j)
  calc
    ⟪paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom i p,
      paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom j q⟫_ℝ =
        ⟪p, (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom i).toLinearMap.adjoint
            (paddedOrthogonalTensorPieriChannel hn
              (appendZeroWeight lam) hdom j q)⟫_ℝ :=
      (LinearMap.adjoint_inner_right
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom i).toLinearMap p
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom j q)).symm
    _ = 0 := by
      have hz :
          (paddedOrthogonalTensorPieriChannel hn
            (appendZeroWeight lam) hdom i).toLinearMap.adjoint
              (paddedOrthogonalTensorPieriChannel hn
                (appendZeroWeight lam) hdom j q) = 0 := by
        simpa using LinearMap.congr_fun hzero q
      rw [hz]
      exact @inner_zero_right ℝ
        (HarmonicYoungSpace (n := n)
          (paddedPieriSource (appendZeroWeight lam) i)) _ _ _ p

theorem physicalPaddedPieriChannel_finrank {r n : ℕ}
    (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam)) :
    Module.finrank ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) lam) =
      ∑ i : PaddedPieriChannel (appendZeroWeight lam),
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n)
            (paddedPieriSource (appendZeroWeight lam) i)) := by
  calc
    Module.finrank ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) lam) =
        Module.finrank ℝ
          (SpherePacking.Euclidean n ⊗[ℝ]
            HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :=
      (zeroRowTensorIsometryEquiv (n := n) lam).toLinearEquiv.finrank_eq
    _ = n * Module.finrank ℝ
          (HarmonicYoungSpace (n := n) (appendZeroWeight lam)) := by
      rw [Module.finrank_tensorProduct]
      simp [SpherePacking.Euclidean]
    _ = _ := paddedOrthogonalTensorPieri_finrank hn
      (appendZeroWeight lam) hdom (appendZeroWeight_last lam)

end AllRankGTTransportedPieriOrthogonality

namespace AllRankGTTransverseWignerEckartHighest

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def appendZeroRowIsometryEquiv_of_weight_eq
    {r n : ℕ} (physicalSource : Fin (r + 1) → ℕ)
    (paddedSource : Fin (r + 2) → ℕ)
    (hweight : paddedSource = appendZeroWeight physicalSource) :
    HarmonicYoungSpace (n := n) physicalSource ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) paddedSource := by
  rw [hweight]
  exact appendZeroRowIsometryEquiv physicalSource

def paddedSelectedYoungSourceIsometryEquiv
    {r n : ℕ} (target physicalSource : Fin (r + 1) → ℕ)
    (selected : PaddedPieriChannel (appendZeroWeight target))
    (hselected : paddedPieriSource (appendZeroWeight target) selected =
      appendZeroWeight physicalSource) :
    HarmonicYoungSpace (n := n) physicalSource ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n)
        (paddedPieriSource (appendZeroWeight target) selected) :=
  appendZeroRowIsometryEquiv_of_weight_eq
    physicalSource (paddedPieriSource (appendZeroWeight target) selected)
    hselected

end AllRankGTTransverseWignerEckartHighest

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankOrthogonalEigenchannelEigenspace

open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschSpectralProjection

theorem orthogonalEigenchannel_eigenspace_eq_range
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : ι → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hcomplete : (⨆ i : ι, LinearMap.range (A i).toLinearMap) = ⊤)
    (heigen : ∀ (i : ι) (p : E i), T (A i p) = nodes i • A i p)
    (selected : ι) :
    Module.End.eigenspace T (nodes selected) =
      LinearMap.range (A selected).toLinearMap := by
  apply le_antisymm
  · intro x hx
    have hxeigen := (Module.End.mem_eigenspace_iff).mp hx
    have hselector :
        cartanCharacteristicInterpolationProjector nodes T selected x = x := by
      simpa using
        cartanCharacteristicInterpolationProjector_apply_of_eigenvector
          nodes T hnode selected selected x hxeigen
    have hproject := LinearMap.congr_fun
      (cartanCharacteristicProjector_eq_channel_comp_adjoint_of_complete
        nodes hnode T A horth hcomplete heigen selected) x
    rw [hselector] at hproject
    exact ⟨(A selected).toLinearMap.adjoint x, hproject.symm⟩
  · rintro _ ⟨y, rfl⟩
    exact (Module.End.mem_eigenspace_iff).mpr (heigen selected y)

theorem orthogonalEigenchannel_eigenspace_eq_range_of_finrank
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : ι → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (heigen : ∀ (i : ι) (p : E i), T (A i p) = nodes i • A i p)
    (selected : ι) :
    Module.End.eigenspace T (nodes selected) =
      LinearMap.range (A selected).toLinearMap :=
  orthogonalEigenchannel_eigenspace_eq_range nodes hnode T A horth
    (orthogonalBranch_iSup_range_eq_top A horth hdim) heigen selected

end HigherYoungAllRankOrthogonalEigenchannelEigenspace

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTSelectedPhysicalChannelRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidNonterminalProjectorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartHighest
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankGTAppendedRowLegality
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalEigenchannelEigenspace
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem physicalPaddedPieriChannel_relativeCasimir
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (low : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight low))
    (channel : PaddedPieriChannel (appendZeroWeight low))
    (q : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight low) channel)) :
    gtRelativeCasimir low
        (physicalPaddedPieriChannel hn low hdom channel q) =
      signedNode (HigherChannel.ambientShift n (appendZeroWeight low))
          (paddedPieriSignedChannel (appendZeroWeight low) channel) •
        physicalPaddedPieriChannel hn low hdom channel q := by
  exact zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
    low (paddedOrthogonalTensorPieriChannel
      hn (appendZeroWeight low) hdom channel)
    (zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine low).symm
    (signedNode (HigherChannel.ambientShift n (appendZeroWeight low))
      (paddedPieriSignedChannel (appendZeroWeight low) channel)) q
    (paddedOrthogonalTensorPieriChannel_relativeCasimir
      hn (appendZeroWeight low) hdom channel q)

theorem selectedSignedEigenspace_le_youngClebschLower_range
    {r n : ℕ} (hn : 2 * (r + 2) + 4 ≤ n + 1)
    (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low)
    (row : Fin (r + 2))
    (hhigh : Antitone (raiseWeight low row)) :
    Module.End.eigenspace (gtRelativeCasimir (n := n + 1) low)
        (signedNode (HigherChannel.ambientShift (n + 1) low)
          (row, true)) ≤
      LinearMap.range
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row) := by
  classical
  let padded := appendZeroWeight low
  have hpadded : Antitone padded := appendZeroWeight_antitone low hdom
  have hraised : Antitone (raiseWeight padded row.castSucc) := by
    rw [raiseWeight_appendZeroWeight_castSucc]
    exact appendZeroWeight_antitone (raiseWeight low row) hhigh
  let selected : PaddedPieriChannel padded :=
    Sum.inl ⟨row.castSucc, hraised⟩
  have hselected : paddedPieriSource padded selected =
      appendZeroWeight (raiseWeight low row) :=
    raiseWeight_appendZeroWeight_castSucc low row
  have hpadInter : Interlaces padded (appendZeroWeight mu) := by
    have h := fullBranchSignature_interlaces_appendZeroWeight low
      (fullBranchOfInterlaces mu hfinite.2)
    erw [fullBranchOfInterlaces_signature_eq_appendZeroWeight mu hfinite.2] at h
    exact h
  have hpadFinite : FiniteInterlacing (n + 1) padded
      (appendZeroWeight mu) := ⟨hn, hpadInter⟩
  let F := physicalPaddedPieriChannel hn low hpadded
  let G := normalizedPaddedPieriLower (n := n + 1)
    low hdom row hhigh
  let nodes : PaddedPieriChannel padded → ℝ := fun channel =>
    signedNode (HigherChannel.ambientShift (n + 1) padded)
      (paddedPieriSignedChannel padded channel)
  have hnodes : Function.Injective nodes := by
    intro i j hij
    apply paddedPieriSignedChannel_injective padded
    exact signedAmbientCharacteristicNodes_injective hpadFinite hij
  have horth := physicalPaddedPieriChannel_inner_eq_zero hn low hpadded
  have hdim := physicalPaddedPieriChannel_finrank hn low hpadded
  have hnode :
      signedNode (HigherChannel.ambientShift (n + 1) low) (row, true) =
        nodes selected := by
    change HigherChannel.ambientShift (n + 1) low row =
      HigherChannel.ambientShift (n + 1) (appendZeroWeight low) row.castSucc
    exact (ambientShift_appendZeroWeight_castSucc low row).symm
  have hspectral : Module.End.eigenspace (gtRelativeCasimir low)
      (nodes selected) = LinearMap.range (F selected).toLinearMap := by
    apply orthogonalEigenchannel_eigenspace_eq_range_of_finrank
      nodes hnodes (gtRelativeCasimir low) F horth hdim
    intro channel q
    exact physicalPaddedPieriChannel_relativeCasimir
      hn low hpadded channel q
  have hcross : ∀ other : PaddedPieriChannel padded, other ≠ selected →
      ∀ p : HarmonicYoungSpace (n := n + 1) (raiseWeight low row),
      ∀ q : HarmonicYoungSpace (n := n + 1)
        (paddedPieriSource padded other),
        ⟪G p, F other q⟫_ℝ = 0 := by
    intro other hother p q
    apply gtRelativeCasimir_eigen_inner_eq_zero low (G p) (F other q)
      (signedNode (HigherChannel.ambientShift (n + 1) low) (row, true))
      (nodes other)
    · exact gtRelativeCasimir_raise_channel low row G.toLinearMap
        (normalizedPaddedPieriLower_rotation_intertwine
          low hdom row hhigh) p
    · exact physicalPaddedPieriChannel_relativeCasimir
        hn low hpadded other q
    · intro heq
      rw [hnode] at heq
      exact hother (hnodes heq).symm
  have hGrange : LinearMap.range G.toLinearMap =
      LinearMap.range (F selected).toLinearMap :=
    orthogonalBranch_range_eq_of_cross_orthogonal_of_equiv
      F horth hdim G selected hcross
      (paddedSelectedYoungSourceIsometryEquiv
        low (raiseWeight low row) selected hselected)
  have hGphysical : LinearMap.range G.toLinearMap =
      LinearMap.range
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row) := by
    dsimp only [G]
    rw [normalizedPaddedPieriLower_toLinearMap, LinearMap.range_smul]
    exact inv_ne_zero
      (Real.sqrt_pos.2
        (internalRowLowerGramScalar_raiseWeight_pos low hdom row)).ne'
  intro v hv
  rw [hnode, hspectral, ← hGrange, hGphysical] at hv
  exact hv

end AllRankGTSelectedPhysicalChannelRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTSelectedRestrictedProjectorEquality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherRepresentationGraph

def gtSelectedPhysicalSignedSpan {r n : ℕ}
    (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    Submodule ℝ
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) low) :=
  LinearMap.range
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row) ⊔
    ⨆ channel : {channel : Fin (r + 1) × Bool //
        channel ≠ (row, true)},
      Module.End.eigenspace (gtRelativeCasimir (n := n) low)
        (signedNode (HigherChannel.ambientShift n low) channel.val)

theorem youngClebschLower_adjoint_signedEigen_eq_zero
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n low mu)
    (row : Fin (r + 1)) (channel : Fin (r + 1) × Bool)
    (hne : channel ≠ (row, true))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low)
    (hv : gtRelativeCasimir low v =
      signedNode (HigherChannel.ambientShift n low) channel • v) :
    (youngClebschLower low (raiseWeight low row)
      (sum_raiseWeight low row) row).adjoint v = 0 := by
  apply ext_inner_left ℝ
  intro p
  rw [LinearMap.adjoint_inner_right, inner_zero_right]
  apply gtRelativeCasimir_eigen_inner_eq_zero low
    (youngClebschLower low (raiseWeight low row)
      (sum_raiseWeight low row) row p) v
    (signedNode (HigherChannel.ambientShift n low) (row, true))
    (signedNode (HigherChannel.ambientShift n low) channel)
  · exact gtRelativeCasimir_raise_channel low row
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row)
      (fun a b => ClebschRotation.youngClebschLower_rotation_intertwine
        low (raiseWeight low row) (sum_raiseWeight low row) row a b) p
  · exact hv
  · intro heq
    apply hne
    exact (signedAmbientCharacteristicNodes_injective hfinite heq).symm

theorem gtSelectedRowClebschRangeProjector_signedEigen_eq_zero
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n low mu)
    (row : Fin (r + 1)) (channel : Fin (r + 1) × Bool)
    (hne : channel ≠ (row, true))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low)
    (hv : gtRelativeCasimir low v =
      signedNode (HigherChannel.ambientShift n low) channel • v) :
    gtSelectedRowClebschRangeProjector low row v = 0 := by
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  rw [youngClebschLower_adjoint_signedEigen_eq_zero
    low mu hfinite row channel hne v hv, map_zero, smul_zero]

theorem allRankCartanCharacteristicProjector_eq_selectedClebsch_of_mem_physicalSignedSpan
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n low mu)
    (hdom : Antitone low) (row : Fin (r + 1))
    (hhigh : Antitone (raiseWeight low row))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low)
    (hv : v ∈ gtSelectedPhysicalSignedSpan (n := n) low row) :
    allRankCartanCharacteristicProjector low (row, true) v =
      gtSelectedRowClebschRangeProjector low row v := by
  let P := allRankCartanCharacteristicProjector (n := n) low (row, true)
  let Q := gtSelectedRowClebschRangeProjector (n := n) low row
  have hle : gtSelectedPhysicalSignedSpan (n := n) low row ≤
      LinearMap.ker (P - Q) := by
    unfold gtSelectedPhysicalSignedSpan
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      change
        (P - Q)
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row p) = 0
      change
        allRankCartanCharacteristicProjector low (row, true)
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row p) -
          gtSelectedRowClebschRangeProjector low row
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row p) = 0
      rw [allRankCartanCharacteristicProjector_youngClebschLower
        low mu hfinite (row, true) row,
        gtSelectedRowClebschRangeProjector_youngClebschLower
          low hdom row hhigh]
      simp
    · apply iSup_le
      intro channel v hv
      have heigen := (Module.End.mem_eigenspace_iff).mp hv
      change (P - Q) v = 0
      change
        allRankCartanCharacteristicProjector low (row, true) v -
          gtSelectedRowClebschRangeProjector low row v = 0
      rw [allRankCartanCharacteristicProjector_apply_eigenvector
        low mu hfinite (row, true) channel.val v heigen,
        gtSelectedRowClebschRangeProjector_signedEigen_eq_zero
          low mu hfinite row channel.val channel.property v heigen]
      simp [Ne.symm channel.property]
  have hzero := hle hv
  change (P - Q) v = 0 at hzero
  exact sub_eq_zero.mp hzero

theorem gtSignedEigenvectorSpan_le_selectedPhysicalSignedSpan
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hselected :
      Module.End.eigenspace (gtRelativeCasimir (n := n) low)
        (signedNode (HigherChannel.ambientShift n low) (row, true)) ≤
      LinearMap.range
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row)) :
    gtSignedEigenvectorSpan (n := n) low ≤
      gtSelectedPhysicalSignedSpan (n := n) low row := by
  unfold gtSignedEigenvectorSpan gtSelectedPhysicalSignedSpan
  apply iSup_le
  intro channel
  by_cases hchannel : channel = (row, true)
  · subst channel
    exact hselected.trans le_sup_left
  · exact
      (le_iSup
        (fun channel : {channel : Fin (r + 1) × Bool //
          channel ≠ (row, true)} =>
          Module.End.eigenspace (gtRelativeCasimir (n := n) low)
            (signedNode (HigherChannel.ambientShift n low) channel.val))
        ⟨channel, hchannel⟩).trans le_sup_right

end AllRankGTSelectedRestrictedProjectorEquality

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAppendedClebschOrthogonality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedRowExclusion
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def appendedFullBranchPieriLower
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    HarmonicYoungSpace (n := n) (fullBranchSignature nu) →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) (appendZeroWeight lam)) :=
  (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap.comp
      (canonicalFullBranchFibre
        (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))) hn nu).toLinearMap

theorem appendedFullBranchPieriLower_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (a b : Fin n) :
    (appendedFullBranchPieriLower lam hdominant hsource hn nu).comp
        (youngAmbientRotation (fullBranchSignature nu) a b) =
      (tensorAmbientRotation (appendZeroWeight lam)
        a.castSucc b.castSucc).comp
          (appendedFullBranchPieriLower lam hdominant hsource hn nu) := by
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let F := (canonicalFullBranchFibre
    (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))) hn nu).toLinearMap
  apply LinearMap.ext
  intro p
  change C (F (youngAmbientRotation (fullBranchSignature nu) a b p)) =
    tensorAmbientRotation (appendZeroWeight lam)
      a.castSucc b.castSucc (C (F p))
  have hF := LinearMap.congr_fun
    (canonicalFullBranchFibre_rotation_intertwine
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))
      hn nu a b) p
  have hC := LinearMap.congr_fun
    (normalizedPaddedPieriLower_rotation_intertwine
      (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource
      a.castSucc b.castSucc) (F p)
  exact (congrArg C hF).trans hC

end AllRankGTAppendedClebschOrthogonality

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAppendedPieriPhysicalAxisOrthogonality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedClebschOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedRowExclusion
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem appendZeroWeight_antitone_metriccodes2_17c0be6a {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Antitone (appendZeroWeight lam) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last (r + 1) := by
        apply Fin.ext
        have hbound := j.isLt
        change r + 1 ≤ j.val at hij
        change j.val = r + 1
        omega
      subst j
      exact le_rfl
  | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
          have hle : i ≤ j := by simpa using hij
          simpa using hdom hle

def originalPaddedSelectedAxisTensor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    HarmonicYoungSpace (n := n)
        (appendZeroWeight (appendZeroWeight mu)) →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) (appendZeroWeight lam)) :=
  (zeroRowTensorIsometryEquiv (n := n + 1) lam).toLinearMap.comp
    ((canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp
      ((appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap.comp
        (appendZeroRowIsometryEquiv
          (n := n) (appendZeroWeight mu)).symm.toLinearMap))

theorem originalPaddedSelectedAxisTensor_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (a b : Fin n) :
    (originalPaddedSelectedAxisTensor lam mu h hgram).comp
        (youngAmbientRotation
          (appendZeroWeight (appendZeroWeight mu)) a b) =
      (tensorAmbientRotation (appendZeroWeight lam)
        a.castSucc b.castSucc).comp
          (originalPaddedSelectedAxisTensor lam mu h hgram) := by
  let T := (zeroRowTensorIsometryEquiv (n := n + 1) lam).toLinearMap
  let A := canonicalGelfandTsetlinAxisTensor lam mu h hgram
  let Z := (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap
  let W := (appendZeroRowIsometryEquiv
    (n := n) (appendZeroWeight mu)).symm.toLinearMap
  apply LinearMap.ext
  intro p
  change T (A (Z (W (youngAmbientRotation
    (appendZeroWeight (appendZeroWeight mu)) a b p)))) =
    tensorAmbientRotation (appendZeroWeight lam)
      a.castSucc b.castSucc (T (A (Z (W p))))
  have hW := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine
      (appendZeroWeight mu) a b) p
  have hZ := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine
      mu a b) (W p)
  have hA := LinearMap.congr_fun
    (canonicalGelfandTsetlinAxisTensor_rotation_intertwine
      lam mu h hgram a b) (Z (W p))
  have hT := LinearMap.congr_fun
    (zeroRowTensorIsometryEquiv_rotation_intertwine
      lam a.castSucc b.castSucc) (A (Z (W p)))
  exact (congrArg (fun q => T (A (Z q))) hW).trans
    ((congrArg (fun q => T (A q)) hZ).trans
      ((congrArg T hA).trans hT))

def originalAppendedFullBranchAxisCrossGram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    HarmonicYoungSpace (n := n)
        (appendZeroWeight (appendZeroWeight mu)) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu) :=
  (appendedFullBranchPieriLower lam hdominant hsource hn nu).adjoint.comp
    (originalPaddedSelectedAxisTensor lam mu h hgram)

theorem originalAppendedFullBranchAxisCrossGram_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    originalAppendedFullBranchAxisCrossGram
      lam mu h hgram hdominant hsource hn nu = 0 := by
  have hmu : Antitone (appendZeroWeight (appendZeroWeight mu)) :=
    appendZeroWeight_antitone_metriccodes2_17c0be6a (appendZeroWeight mu)
      (appendZeroWeight_antitone_metriccodes2_17c0be6a mu
        (interlaces_antitone_stabilizer h))
  apply youngRotationIntertwiner_eq_zero_of_signature_ne
    (by omega)
    (appendZeroWeight (appendZeroWeight mu)) (fullBranchSignature nu)
    hmu (Ne.symm (appendedRowFullBranchSignature_ne_appendZero lam mu nu))
  intro a b
  exact crossGram_intertwines_of_skew
    (appendedFullBranchPieriLower lam hdominant hsource hn nu)
    (originalPaddedSelectedAxisTensor lam mu h hgram)
    (youngAmbientRotation (fullBranchSignature nu) a b)
    (youngAmbientRotation (appendZeroWeight (appendZeroWeight mu)) a b)
    (tensorAmbientRotation (appendZeroWeight lam) a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
    (tensorAmbientRotation_adjoint (appendZeroWeight lam)
      a.castSucc b.castSucc)
    (appendedFullBranchPieriLower_rotation_intertwine
      lam hdominant hsource hn nu a b)
    (originalPaddedSelectedAxisTensor_rotation_intertwine
      lam mu h hgram a b)

theorem originalAppendedFullBranchAxis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (p : HarmonicYoungSpace (n := n)
      (appendZeroWeight (appendZeroWeight mu)))
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪originalPaddedSelectedAxisTensor lam mu h hgram p,
      appendedFullBranchPieriLower lam hdominant hsource hn nu q⟫_ℝ = 0 := by
  let A := originalPaddedSelectedAxisTensor lam mu h hgram
  let B := appendedFullBranchPieriLower lam hdominant hsource hn nu
  have hzero := LinearMap.congr_fun
    (originalAppendedFullBranchAxisCrossGram_eq_zero
      lam mu h hgram hdominant hsource hn nu) p
  have hz : B.adjoint (A p) = 0 := by
    simpa only [originalAppendedFullBranchAxisCrossGram,
      LinearMap.comp_apply, LinearMap.zero_apply] using hzero
  change ⟪A p, B q⟫_ℝ = 0
  calc
    ⟪A p, B q⟫_ℝ = ⟪B.adjoint (A p), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left B q (A p)).symm
    _ = 0 := by
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

theorem appendedPaddedPieriLower_adjoint_originalPaddedSelectedAxisTensor_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1) :
    (normalizedPaddedPieriLower (n := n + 1)
      (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).adjoint.comp
        (originalPaddedSelectedAxisTensor lam mu h hgram) = 0 := by
  classical
  let source := raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let A := originalPaddedSelectedAxisTensor lam mu h hgram
  apply LinearMap.ext
  intro p
  change C.adjoint (A p) = 0
  apply ext_inner_left ℝ
  intro q
  rw [inner_zero_right]
  have hsum := canonicalFullBranch_sum_projection source hn hsource q
  rw [← hsum, sum_inner]
  apply Finset.sum_eq_zero
  intro nu _
  let F := (canonicalFullBranchFibre source hn nu).toLinearMap
  obtain ⟨z, hz⟩ := Submodule.starProjection_apply_mem
    (LinearMap.range F) q
  change F z = (LinearMap.range F).starProjection q at hz
  rw [← hz]
  calc
    ⟪F z, C.adjoint (A p)⟫_ℝ = ⟪C (F z), A p⟫_ℝ :=
      LinearMap.adjoint_inner_right C (F z) (A p)
    _ = ⟪A p, C (F z)⟫_ℝ := real_inner_comm (A p) (C (F z))
    _ = 0 := originalAppendedFullBranchAxis_inner_eq_zero
      lam mu h hgram hdominant hsource hn nu p z

theorem appendedPaddedPieriLower_originalCanonicalAxis_orthogonal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n + 1)
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    ⟪zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p),
      normalizedPaddedPieriLower (n := n + 1)
        (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource q⟫_ℝ =
      0 := by
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let A := originalPaddedSelectedAxisTensor lam mu h hgram
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  let W := appendZeroRowIsometryEquiv (n := n) (appendZeroWeight mu)
  have hzero := LinearMap.congr_fun
    (appendedPaddedPieriLower_adjoint_originalPaddedSelectedAxisTensor_eq_zero
      lam mu h hgram hdominant hsource hn) (W (Z p))
  have hz : C.adjoint
      (zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)) = 0 := by
    change C.adjoint (A (W (Z p))) = 0 at hzero
    change C.adjoint
      (zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram
          (Z.symm (W.symm (W (Z p)))))) = 0 at hzero
    rw [W.symm_apply_apply, Z.symm_apply_apply] at hzero
    exact hzero
  calc
    ⟪zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p), C q⟫_ℝ =
      ⟪C.adjoint (zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)), q⟫_ℝ :=
        (LinearMap.adjoint_inner_left C q _).symm
    _ = 0 := by
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

theorem paddedOrthogonalTensorPieriChannel_appended_originalCanonicalAxis_orthogonal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n + 1)
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdominant
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0 := by
  let T := zeroRowTensorIsometryEquiv (n := n + 1) lam
  let x := canonicalGelfandTsetlinAxisTensor lam mu h hgram p
  let y := normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource q
  change ⟪x, T.symm y⟫_ℝ = 0
  calc
    ⟪x, T.symm y⟫_ℝ = ⟪T x, T (T.symm y)⟫_ℝ :=
      (T.inner_map_map x (T.symm y)).symm
    _ = ⟪T x, y⟫_ℝ := by rw [LinearIsometryEquiv.apply_symm_apply]
    _ = 0 := appendedPaddedPieriLower_originalCanonicalAxis_orthogonal
      lam mu h hgram hdominant hsource hn p q

end AllRankGTAppendedPieriPhysicalAxisOrthogonality

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTPhysicalPaddedPieriSignedSpan

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem gtSignedEigenvectorSpan_mem_of_physicalPaddedPieriChannel_excluded
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hexcluded :
      ∀ i : PaddedPieriChannel (appendZeroWeight lam),
        ¬ retainedPaddedPieriChannel lam i →
          ∀ q : HarmonicYoungSpace (n := n)
            (paddedPieriSource (appendZeroWeight lam) i),
              ⟪v, physicalPaddedPieriChannel hn lam hdom i q⟫_ℝ = 0) :
    v ∈ gtSignedEigenvectorSpan (n := n) lam := by
  classical
  refine gtSignedEigenvectorSpan_mem_of_orthogonalComplete_retained_channels
    lam
    (fun i : PaddedPieriChannel (appendZeroWeight lam) =>
      HarmonicYoungSpace (n := n)
        (paddedPieriSource (appendZeroWeight lam) i))
    (physicalPaddedPieriChannel hn lam hdom)
    (physicalPaddedPieriChannel_inner_eq_zero hn lam hdom)
    (physicalPaddedPieriChannel_finrank hn lam hdom)
    (retainedPaddedPieriChannel lam) ?_ v hexcluded
  intro i hi
  refine ⟨retainedPaddedPieriSignedNode lam ⟨i, hi⟩, ?_⟩
  intro q
  exact transportedPaddedPieriChannel_eigen_of_retained
    hn lam hdom ⟨i, hi⟩ q

end AllRankGTPhysicalPaddedPieriSignedSpan

end

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace AllRankGTTransverseOrthogonalCompleteness

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedPieriPhysicalAxisOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalPaddedPieriSignedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem canonicalGelfandTsetlinAxisTensor_mem_gtSignedEigenvectorSpan
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinAxisTensor lam mu h hgram p ∈
      gtSignedEigenvectorSpan (n := n + 1) lam := by
  have hdominant : Antitone (appendZeroWeight lam) :=
    (fullBranchSignature_interlaces_appendZeroWeight lam
      (fullBranchOfInterlaces mu h)).antitone_ambient
  have hfamily : 2 * (r + 2) + 4 ≤ n + 1 := by omega
  apply gtSignedEigenvectorSpan_mem_of_physicalPaddedPieriChannel_excluded
    hfamily lam hdominant
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)
  intro i hi q
  cases i with
  | inl row =>
      have hlast : row.val = Fin.last (r + 2) := by
        by_contra hne
        exact hi hne
      have hsource : Antitone
          (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))) := by
        simpa [hlast] using row.property
      have hrow : row = ⟨Fin.last (r + 2), hsource⟩ :=
        Subtype.ext hlast
      subst row
      exact paddedOrthogonalTensorPieriChannel_appended_originalCanonicalAxis_orthogonal
        lam mu h hgram hdominant hsource hn p q
  | inr row =>
      exact False.elim (hi trivial)

end AllRankGTTransverseOrthogonalCompleteness

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTCanonicalPhysicalSignedSpan

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedPhysicalChannelRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedRestrictedProjectorEquality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseOrthogonalCompleteness
open MetricCodes.Spherical.HigherRepresentationGraph

theorem canonicalGelfandTsetlinAxisTensor_mem_gtSelectedPhysicalSignedSpan
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu h)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (hhigh : Antitone (raiseWeight low row))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinAxisTensor low mu h hgram p ∈
      gtSelectedPhysicalSignedSpan (n := n + 1) low row := by
  apply gtSignedEigenvectorSpan_le_selectedPhysicalSignedSpan
    low row
      (selectedSignedEigenspace_le_youngClebschLower_range
        (by omega) low mu hfinite hdom row hhigh)
  exact canonicalGelfandTsetlinAxisTensor_mem_gtSignedEigenvectorSpan
    low mu h hn hgram p

theorem allRankCartanCharacteristicProjector_canonicalAxis_eq_physicalClebsch
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu h)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (hhigh : Antitone (raiseWeight low row))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    allRankCartanCharacteristicProjector low (row, true)
        (canonicalGelfandTsetlinAxisTensor low mu h hgram p) =
      gtSelectedRowClebschRangeProjector low row
        (canonicalGelfandTsetlinAxisTensor low mu h hgram p) :=
  allRankCartanCharacteristicProjector_eq_selectedClebsch_of_mem_physicalSignedSpan
    low mu hfinite hdom row hhigh _
      (canonicalGelfandTsetlinAxisTensor_mem_gtSelectedPhysicalSignedSpan
        low mu h hgram hfinite hdom row hhigh hn p)

#print axioms allRankCartanCharacteristicProjector_canonicalAxis_eq_physicalClebsch

end AllRankGTCanonicalPhysicalSignedSpan

end

end HigherHarmonicYoung
end Spherical
end MetricCodes

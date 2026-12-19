/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 81483–84450.
-/
import OpenMetric13

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungRootFamilyEulerGrouping

theorem sum_card_grade_eq_signed_subtype_sum
    {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) [DecidablePred P]
    (F : Finset α → ℤ) :
    (∑ k ∈ Finset.range (Fintype.card α + 1),
      (-1 : ℤ) ^ k *
        ∑ S : {S : Finset α // S.card = k ∧ P S}, F S.val) =
      ∑ S : Finset α,
        (-1 : ℤ) ^ S.card * if P S then F S else 0 := by
  classical
  have hsubtype (k : ℕ) :
      (∑ S : {S : Finset α // S.card = k ∧ P S}, F S.val) =
        ∑ S : Finset α, if S.card = k ∧ P S then F S else 0 := by
    calc
      (∑ S : {S : Finset α // S.card = k ∧ P S}, F S.val) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset α => S.card = k ∧ P S),
            F S :=
        (Finset.sum_subtype
          (Finset.univ.filter (fun S : Finset α => S.card = k ∧ P S))
          (by simp) F).symm
      _ = _ := Finset.sum_filter _ _
  simp_rw [hsubtype, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hP : P S
  · simp [hP, Finset.mem_range, Finset.card_le_univ]
  · simp [hP]

end HigherYoungRootFamilyEulerGrouping

end

namespace HigherHarmonicYoung

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherYoungRootFamilyEulerGrouping

theorem rootExteriorEulerCharacteristic_eq_rootFamilyEulerCharacteristic
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootExteriorEulerCharacteristic n lam =
      rootFamilyEulerCharacteristic n lam := by
  classical
  let P : Finset (PositiveRoot r) → Prop :=
    fun S => ∀ i, 0 ≤ signedRootWeight lam S i
  let F : Finset (PositiveRoot r) → ℤ :=
    fun S => signedJointHarmonicWeightDimension n (signedRootWeight lam S)
  let e (k : ℕ) : AdmissibleRootWedge lam k ≃
      {S : Finset (PositiveRoot r) // S.card = k ∧ P S} :=
    { toFun := fun S => ⟨S.val.val, S.val.property, S.property⟩
      invFun := fun S => ⟨⟨S.val, S.property.1⟩, S.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgrade (k : ℕ) :
      (Module.finrank ℝ (RootJointHarmonicChain n lam k) : ℤ) =
        ∑ S : {S : Finset (PositiveRoot r) // S.card = k ∧ P S}, F S.val := by
    rw [finrank_rootJointHarmonicChain]
    push_cast
    calc
      (∑ S : AdmissibleRootWedge lam k,
        (Module.finrank ℝ
          (JointHarmonicWeightSpace n (rootWedgeWeight lam S)) : ℤ)) =
        ∑ S : AdmissibleRootWedge lam k,
          signedJointHarmonicWeightDimension n
            (signedRootWeight lam S.val.val) := by
          apply Finset.sum_congr rfl
          intro S _
          exact (signedJointHarmonicWeightDimension_signedRootWeight lam S).symm
      _ = _ := (e k).sum_comp (fun S => F S.val)
  unfold rootExteriorEulerCharacteristic rootFamilyEulerCharacteristic
  simp_rw [hgrade]
  rw [sum_card_grade_eq_signed_subtype_sum P F]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hP : P S
  · simp [hP, F]
  · simp [hP, F, signedJointHarmonicWeightDimension, P]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def weightedExteriorRootEdgeAdjoint {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam T) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) :=
  (weightedPositiveRootOperatorStar n
    (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
    (rootAdmissibleInsert_first_pos lam T α hα hadm)).comp
      (jointHarmonicWeightCast n (rootWedgeWeight lam T)
        (lowerRootWeight
          (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α)
        (rootAdmissibleInsert_lowerRootWeight
          lam T α hα hadm).symm).toLinearMap

@[simp] theorem weightedExteriorRootEdgeAdjoint_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (((weightedExteriorRootEdgeAdjoint n lam T α hα hadm q).val :
      youngMultihomogeneousSubmodule n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (q.val : PolynomialSpace r n) := by
  change
    (((weightedPositiveRootOperatorStar n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
      (rootAdmissibleInsert_first_pos lam T α hα hadm)
      (jointHarmonicWeightCast n (rootWedgeWeight lam T)
        (lowerRootWeight
          (rootWedgeWeight lam
            (rootAdmissibleInsert lam T α hα hadm)) α)
        (rootAdmissibleInsert_lowerRootWeight
          lam T α hα hadm).symm q)).val :
      youngMultihomogeneousSubmodule n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
      PolynomialSpace r n) = _
  rw [weightedPositiveRootOperatorStar_coe,
    jointHarmonicWeightCast_coe]

@[simp] theorem weightedExteriorRootEdge_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
    (((weightedExteriorRootEdge n lam T α hα hadm p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) =
        polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n) := by
  change
    (((jointHarmonicWeightCast n
      (lowerRootWeight
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α)
      (rootWedgeWeight lam T)
      (rootAdmissibleInsert_lowerRootWeight lam T α hα hadm)
      (weightedPositiveRootOperator n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
        (rootAdmissibleInsert_first_pos lam T α hα hadm) p)).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) = _
  rw [jointHarmonicWeightCast_coe]
  rfl

theorem weightedExteriorRootEdge_fischer_adjoint {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
        (weightedExteriorRootEdge n lam T α hα hadm p) q =
      (jointHarmonicWeightFischerCore n
        (rootWedgeWeight lam
          (rootAdmissibleInsert lam T α hα hadm))).inner
        p (weightedExteriorRootEdgeAdjoint n lam T α hα hadm q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner,
    weightedExteriorRootEdge_coe,
    weightedExteriorRootEdgeAdjoint_coe]
  exact polynomialInner_polarization_harmonicLift
    (positiveRootSecond α) (positiveRootFirst α)
    (p.val : PolynomialSpace r n)
    (q.val : PolynomialSpace r n)

def weightedExteriorRootEdgeAdjointAt {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam T) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n
    (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))
    (rootWedgeWeight lam S)
    (congrArg (rootWedgeWeight lam) hS)).toLinearMap.comp
      (weightedExteriorRootEdgeAdjoint n lam T α hα hadm)

def weightedExteriorActionCoboundary {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) := by
  classical
  refine
    { toFun := fun f S =>
        ∑ T : AdmissibleRootWedge lam k,
          ∑ α : PositiveRoot r,
            if hα : α ∈ T.val.val then 0
            else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                (insert α T.val.val) i then
              if hS : rootAdmissibleInsert lam T α hα hadm = S then
                realExteriorRootSign (insert α T.val.val) α •
                  weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                    S hS (f T)
              else 0
            else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext S
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm hS
    · simp
    · simp [map_add, smul_add]
    · simp
    · simp
  · intro c f
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm hS
    · simp
    · simp [map_smul, smul_smul, mul_comm]
    · simp
    · simp

@[simp] theorem weightedExteriorActionCoboundary_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    weightedExteriorActionCoboundary n lam k q S =
      ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
          if hα : α ∈ T.val.val then 0
          else if hadm : ∀ i, 0 ≤ signedRootWeight lam
              (insert α T.val.val) i then
            if hS : rootAdmissibleInsert lam T α hα hadm = S then
              realExteriorRootSign (insert α T.val.val) α •
                weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                  S hS (q T)
            else 0
          else 0 := rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootAdmissibleErase {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    AdmissibleRootWedge lam k := by
  refine ⟨⟨S.val.val.erase α, ?_⟩, hadm⟩
  have hcard := S.val.property
  rw [Finset.card_erase_of_mem hα]
  omega

@[simp] theorem rootAdmissibleErase_val {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    (rootAdmissibleErase lam S α hα hadm).val.val =
      S.val.val.erase α := rfl

theorem rootAdmissibleInsert_mem_of_eq {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S) :
    α ∈ S.val.val := by
  have hset : insert α T.val.val = S.val.val :=
    congrArg (fun U : AdmissibleRootWedge lam (k + 1) => U.val.val) hS
  rw [← hset]
  exact Finset.mem_insert_self α T.val.val

theorem rootAdmissibleInsert_erase_nonneg_of_eq {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S) :
    ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i := by
  have hset : insert α T.val.val = S.val.val :=
    congrArg (fun U : AdmissibleRootWedge lam (k + 1) => U.val.val) hS
  have herase : S.val.val.erase α = T.val.val := by
    rw [← hset, Finset.erase_insert hα]
  simpa [herase] using T.property

theorem rootAdmissibleInsert_eq_iff_erase {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hαS : α ∈ S.val.val)
    (herase : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    rootAdmissibleInsert lam T α hα hadm = S ↔
      T = rootAdmissibleErase lam S α hαS herase := by
  constructor
  · intro hS
    have hset : insert α T.val.val = S.val.val :=
      congrArg (fun U : AdmissibleRootWedge lam (k + 1) => U.val.val) hS
    apply Subtype.ext
    apply Subtype.ext
    change T.val.val = S.val.val.erase α
    rw [← hset, Finset.erase_insert hα]
  · intro hT
    apply Subtype.ext
    apply Subtype.ext
    change insert α T.val.val = S.val.val
    rw [hT, rootAdmissibleErase_val, Finset.insert_erase hαS]

@[simp] theorem weightedExteriorRootEdgeAdjointAt_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S)
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (((weightedExteriorRootEdgeAdjointAt n lam T α hα hadm S hS q).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (q.val : PolynomialSpace r n) := by
  unfold weightedExteriorRootEdgeAdjointAt
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    jointHarmonicWeightCast_coe, weightedExteriorRootEdgeAdjoint_coe]

def weightedExteriorRootEdgeAdjointErase {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    JointHarmonicWeightSpace n
        (rootWedgeWeight lam (rootAdmissibleErase lam S α hα hadm)) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) := by
  let T := rootAdmissibleErase lam S α hα hadm
  have hnot : α ∉ T.val.val := by
    change α ∉ S.val.val.erase α
    simp
  have hins : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i := by
    simpa [T, Finset.insert_erase hα] using S.property
  have heq : rootAdmissibleInsert lam T α hnot hins = S := by
    apply Subtype.ext
    apply Subtype.ext
    change insert α (S.val.val.erase α) = S.val.val
    exact Finset.insert_erase hα
  exact weightedExteriorRootEdgeAdjointAt n lam T α hnot hins S heq

@[simp] theorem weightedExteriorRootEdgeAdjointErase_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i)
    (q : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleErase lam S α hα hadm))) :
    (((weightedExteriorRootEdgeAdjointErase n lam S α hα hadm q).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (q.val : PolynomialSpace r n) := by
  unfold weightedExteriorRootEdgeAdjointErase
  exact weightedExteriorRootEdgeAdjointAt_coe lam _ _ _ _ _ _ q

theorem weightedExteriorActionCoboundary_apply_erase {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    weightedExteriorActionCoboundary n lam k q S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          if hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i then
            realExteriorRootSign S.val.val α •
              weightedExteriorRootEdgeAdjointErase n lam S α hα hadm
                (q (rootAdmissibleErase lam S α hα hadm))
          else 0
        else 0 := by
  classical
  rw [weightedExteriorActionCoboundary_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hαS : α ∈ S.val.val
  · simp only [dif_pos hαS]
    by_cases herase : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i
    · simp only [dif_pos herase]
      let T₀ : AdmissibleRootWedge lam k :=
        rootAdmissibleErase lam S α hαS herase
      rw [Finset.sum_eq_single T₀]
      · have hnot : α ∉ T₀.val.val := by
          change α ∉ S.val.val.erase α
          simp
        have hins : ∀ i, 0 ≤ signedRootWeight lam
            (insert α T₀.val.val) i := by
          simpa [T₀, Finset.insert_erase hαS] using S.property
        have heq : rootAdmissibleInsert lam T₀ α hnot hins = S :=
          (rootAdmissibleInsert_eq_iff_erase lam T₀ α hnot hins S
            hαS herase).2 rfl
        simp only [dif_neg hnot, dif_pos hins, dif_pos heq]
        have hsign : realExteriorRootSign (insert α T₀.val.val) α =
            realExteriorRootSign S.val.val α := by
          congr 1
          change insert α (S.val.val.erase α) = S.val.val
          exact Finset.insert_erase hαS
        rw [hsign]
        congr 1
      · intro T _ hT
        split_ifs with hmem hadm hins
        · rfl
        · exact False.elim
            (hT ((rootAdmissibleInsert_eq_iff_erase lam T α hmem hadm S
              hαS herase).1 hins))
        · rfl
        · rfl
      · simp
    · simp only [dif_neg herase]
      apply Finset.sum_eq_zero
      intro T _
      split_ifs with hmem hadm hins
      · rfl
      · exact False.elim
          (herase (rootAdmissibleInsert_erase_nonneg_of_eq lam T α
            hmem hadm S hins))
      · rfl
      · rfl
  · simp only [dif_neg hαS]
    apply Finset.sum_eq_zero
    intro T _
    split_ifs with hmem hadm hins
    · rfl
    · exact False.elim
        (hαS (rootAdmissibleInsert_mem_of_eq lam T α hmem hadm S hins))
    · rfl
    · rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

private theorem actionFischerCore_inner_comm_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p q : V) :
    c.inner p q = c.inner q p := by
  simpa using c.conj_inner_symm q p

private theorem actionFischerCore_zero_left_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner 0 p = 0 := by
  have h := c.add_left (0 : V) 0 p
  simp only [zero_add] at h
  linarith

private theorem actionFischerCore_zero_right_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner p 0 = 0 := by
  rw [actionFischerCore_inner_comm_metriccodes2_209634ef, actionFischerCore_zero_left_metriccodes2_209634ef]

private theorem actionFischerCore_sum_left_metriccodes2_209634ef
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : ι → V) (q : V) :
    c.inner (∑ i, p i) q = ∑ i, c.inner (p i) q := by
  classical
  have h (s : Finset ι) :
      c.inner (∑ i ∈ s, p i) q = ∑ i ∈ s, c.inner (p i) q := by
    induction s using Finset.induction_on with
    | empty => simp [actionFischerCore_zero_left_metriccodes2_209634ef]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, c.add_left, ih]
  simpa using h Finset.univ

private theorem actionFischerCore_sum_right_metriccodes2_209634ef
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : V) (q : ι → V) :
    c.inner p (∑ i, q i) = ∑ i, c.inner p (q i) := by
  rw [actionFischerCore_inner_comm_metriccodes2_209634ef,
    actionFischerCore_sum_left_metriccodes2_209634ef]
  apply Finset.sum_congr rfl
  intro i _
  exact actionFischerCore_inner_comm_metriccodes2_209634ef c (q i) p

private theorem actionFischerCore_smul_left_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner (a • p) q = a * c.inner p q := by
  simpa using c.smul_left p q a

private theorem actionFischerCore_smul_right_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner p (a • q) = a * c.inner p q := by
  rw [actionFischerCore_inner_comm_metriccodes2_209634ef,
    actionFischerCore_smul_left_metriccodes2_209634ef,
    actionFischerCore_inner_comm_metriccodes2_209634ef c q p]

private theorem weightedExteriorActionRoot_transpose_sum_metriccodes2_209634ef
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k)
    (T : AdmissibleRootWedge lam k) (α : PositiveRoot r) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
      (if hα : α ∈ T.val.val then 0
        else if hadm : ∀ i, 0 ≤ signedRootWeight lam
            (insert α T.val.val) i then
          realExteriorRootSign (insert α T.val.val) α •
            weightedExteriorRootEdge n lam T α hα hadm
              (p (rootAdmissibleInsert lam T α hα hadm))
        else 0) (q T) =
      ∑ S : AdmissibleRootWedge lam (k + 1),
        (jointHarmonicWeightFischerCore n
          (rootWedgeWeight lam S)).inner (p S)
          (if hα : α ∈ T.val.val then 0
            else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                (insert α T.val.val) i then
              if hS : rootAdmissibleInsert lam T α hα hadm = S then
                realExteriorRootSign (insert α T.val.val) α •
                  weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                    S hS (q T)
              else 0
            else 0) := by
  classical
  by_cases hα : α ∈ T.val.val
  · simp only [dif_pos hα]
    calc
      _ = 0 := actionFischerCore_zero_left_metriccodes2_209634ef
        (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)) (q T)
      _ = _ := by
        symm
        apply Finset.sum_eq_zero
        intro S _
        exact actionFischerCore_zero_right_metriccodes2_209634ef
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)) (p S)
  · by_cases hadm :
      ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i
    · simp only [dif_neg hα, dif_pos hadm]
      rw [Finset.sum_eq_single
        (rootAdmissibleInsert lam T α hα hadm)]
      · simp only [dif_pos rfl, dite_true]
        have hstar :
            weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                (rootAdmissibleInsert lam T α hα hadm) rfl =
              weightedExteriorRootEdgeAdjoint n lam T α hα hadm := by
          apply LinearMap.ext
          intro q
          apply Subtype.ext
          apply Subtype.ext
          exact (weightedExteriorRootEdgeAdjointAt_coe
            lam T α hα hadm
            (rootAdmissibleInsert lam T α hα hadm) rfl q).trans
              (weightedExteriorRootEdgeAdjoint_coe
                lam T α hα hadm q).symm
        rw [hstar]
        calc
          _ = realExteriorRootSign (insert α T.val.val) α *
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam T)).inner
                  (weightedExteriorRootEdge n lam T α hα hadm
                    (p (rootAdmissibleInsert lam T α hα hadm))) (q T) :=
            actionFischerCore_smul_left_metriccodes2_209634ef
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam T))
              (realExteriorRootSign (insert α T.val.val) α)
              (weightedExteriorRootEdge n lam T α hα hadm
                (p (rootAdmissibleInsert lam T α hα hadm))) (q T)
          _ = realExteriorRootSign (insert α T.val.val) α *
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam
                  (rootAdmissibleInsert lam T α hα hadm))).inner
                  (p (rootAdmissibleInsert lam T α hα hadm))
                  (weightedExteriorRootEdgeAdjoint n lam T α hα hadm
                    (q T)) :=
            congrArg (fun z : ℝ =>
              realExteriorRootSign (insert α T.val.val) α * z)
              (weightedExteriorRootEdge_fischer_adjoint
                lam T α hα hadm
                  (p (rootAdmissibleInsert lam T α hα hadm)) (q T))
          _ = _ :=
            (actionFischerCore_smul_right_metriccodes2_209634ef
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam
                  (rootAdmissibleInsert lam T α hα hadm)))
              (realExteriorRootSign (insert α T.val.val) α)
              (p (rootAdmissibleInsert lam T α hα hadm))
              (weightedExteriorRootEdgeAdjoint n lam T α hα hadm
                (q T))).symm
      · intro S _ hS
        have hne : rootAdmissibleInsert lam T α hα hadm ≠ S :=
          Ne.symm hS
        rw [dif_neg hne]
        exact actionFischerCore_zero_right_metriccodes2_209634ef
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)) (p S)
      · simp
    · simp only [dif_neg hα, dif_neg hadm]
      calc
        _ = 0 := actionFischerCore_zero_left_metriccodes2_209634ef
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)) (q T)
        _ = _ := by
          symm
          apply Finset.sum_eq_zero
          intro S _
          exact actionFischerCore_zero_right_metriccodes2_209634ef
            (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)) (p S)

theorem weightedExteriorActionDifferential_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner
        (weightedExteriorActionDifferential n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        p (weightedExteriorActionCoboundary n lam k q) := by
  classical
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  simp_rw [weightedExteriorActionDifferential_apply,
    weightedExteriorActionCoboundary_apply]
  calc
    _ = ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
          (jointHarmonicWeightFischerCore n
            (rootWedgeWeight lam T)).inner
              (if hα : α ∈ T.val.val then 0
                else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                    (insert α T.val.val) i then
                  realExteriorRootSign (insert α T.val.val) α •
                    weightedExteriorRootEdge n lam T α hα hadm
                      (p (rootAdmissibleInsert lam T α hα hadm))
                else 0) (q T) := by
      apply Finset.sum_congr rfl
      intro T _
      exact actionFischerCore_sum_left_metriccodes2_209634ef
        (jointHarmonicWeightFischerCore n
          (rootWedgeWeight lam T)) _ (q T)
    _ = ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
        ∑ S : AdmissibleRootWedge lam (k + 1),
          (jointHarmonicWeightFischerCore n
            (rootWedgeWeight lam S)).inner (p S)
            (if hα : α ∈ T.val.val then 0
              else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                  (insert α T.val.val) i then
                if hS : rootAdmissibleInsert lam T α hα hadm = S then
                  realExteriorRootSign (insert α T.val.val) α •
                    weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                      S hS (q T)
                else 0
              else 0) := by
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro α _
      exact weightedExteriorActionRoot_transpose_sum_metriccodes2_209634ef lam p q T α
    _ = ∑ S : AdmissibleRootWedge lam (k + 1),
        ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
          (jointHarmonicWeightFischerCore n
            (rootWedgeWeight lam S)).inner (p S)
            (if hα : α ∈ T.val.val then 0
              else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                  (insert α T.val.val) i then
                if hS : rootAdmissibleInsert lam T α hα hadm = S then
                  realExteriorRootSign (insert α T.val.val) α •
                    weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                      S hS (q T)
                else 0
              else 0) := by
      calc
        _ = ∑ T : AdmissibleRootWedge lam k,
            ∑ S : AdmissibleRootWedge lam (k + 1),
            ∑ α : PositiveRoot r,
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam S)).inner (p S)
                (if hα : α ∈ T.val.val then 0
                  else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                      (insert α T.val.val) i then
                    if hS : rootAdmissibleInsert lam T α hα hadm = S then
                      realExteriorRootSign (insert α T.val.val) α •
                        weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                          S hS (q T)
                    else 0
                  else 0) := by
          apply Finset.sum_congr rfl
          intro T _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      calc
        _ = ∑ T : AdmissibleRootWedge lam k,
            (jointHarmonicWeightFischerCore n
              (rootWedgeWeight lam S)).inner (p S)
              (∑ α : PositiveRoot r,
                if hα : α ∈ T.val.val then 0
                else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                    (insert α T.val.val) i then
                  if hS : rootAdmissibleInsert lam T α hα hadm = S then
                    realExteriorRootSign (insert α T.val.val) α •
                      weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                        S hS (q T)
                  else 0
                else 0) := by
          apply Finset.sum_congr rfl
          intro T _
          exact (actionFischerCore_sum_right_metriccodes2_209634ef
            (jointHarmonicWeightFischerCore n
              (rootWedgeWeight lam S)) (p S) _).symm
        _ = _ :=
          (actionFischerCore_sum_right_metriccodes2_209634ef
            (jointHarmonicWeightFischerCore n
              (rootWedgeWeight lam S)) (p S) _).symm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionCoboundary_apply_erase_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionCoboundary n lam k q S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r,
          if hα : α ∈ S.val.val then
            if hadm : ∀ i,
                0 ≤ signedRootWeight lam (S.val.val.erase α) i then
              realExteriorRootSign S.val.val α •
                polarization r n (positiveRootFirst α) (positiveRootSecond α)
                  (((q (rootAdmissibleErase lam S α hα hadm)).val :
                    youngMultihomogeneousSubmodule n
                      (rootWedgeWeight lam
                        (rootAdmissibleErase lam S α hα hadm))) :
                    PolynomialSpace r n)
            else 0
          else 0 := by
  classical
  rw [weightedExteriorActionCoboundary_apply_erase]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα hadm
  · simp only [Submodule.coe_smul]
    rw [weightedExteriorRootEdgeAdjointErase_coe]
  · simp
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

private theorem degreeZeroFischerCore_inner_comm_metriccodes2_89cbd172
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p q : V) :
    c.inner p q = c.inner q p := by
  simpa using c.conj_inner_symm q p

private theorem degreeZero_realExteriorRootSign_singleton_metriccodes2_89cbd172
    {ι : Type*} [LinearOrder ι] (a : ι) :
    realExteriorRootSign ({a} : Finset ι) a = 1 := by
  simp [realExteriorRootSign, exteriorRootSign, Finset.filter_singleton]

def activeAdmissibleRootWedge {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam) :
    AdmissibleRootWedge lam 1 := by
  refine ⟨rootWedgeSingleton α.val, ?_⟩
  intro i
  simp only [rootWedgeSingleton, signedRootWeight,
    rootFamilyCharge_singleton]
  by_cases hsecond : i = positiveRootSecond α.val
  · subst i
    rw [rootCharge_second]
    have hpos := α.property
    omega
  · unfold rootCharge
    split_ifs <;> omega

@[simp] theorem activeAdmissibleRootWedge_val {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam) :
    (activeAdmissibleRootWedge lam α).val.val = {α.val} := rfl

theorem rootJointHarmonicDegreeZeroEquiv_coe {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0) :
    (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
      youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) =
      (((p (emptyAdmissibleRootWedge lam)).val :
        youngMultihomogeneousSubmodule n
          (rootWedgeWeight lam (emptyAdmissibleRootWedge lam))) :
        PolynomialSpace r n) := by
  change
    (((jointHarmonicWeightCast n
      (rootWedgeWeight lam (emptyAdmissibleRootWedge lam)) lam
      (rootWedgeWeight_degree_zero lam (emptyAdmissibleRootWedge lam))
      (p (emptyAdmissibleRootWedge lam))).val :
      youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) = _
  exact jointHarmonicWeightCast_coe
    (rootWedgeWeight lam (emptyAdmissibleRootWedge lam)) lam
    (rootWedgeWeight_degree_zero lam (emptyAdmissibleRootWedge lam))
    (p (emptyAdmissibleRootWedge lam))

theorem weightedExteriorActionCoboundary_degreeZero_active_coe
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0)
    (α : ActivePositiveRoot lam) :
    (((weightedExteriorActionCoboundary n lam 0 p
      (activeAdmissibleRootWedge lam α)).val :
      youngMultihomogeneousSubmodule n
        (rootWedgeWeight lam (activeAdmissibleRootWedge lam α))) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
            (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
              youngMultihomogeneousSubmodule n lam) :
              PolynomialSpace r n) := by
  classical
  rw [weightedExteriorActionCoboundary_apply_erase_coe]
  rw [Finset.sum_eq_single α.val]
  rotate_left
  · intro β _ hβ
    exact dif_neg (show β ∉ (activeAdmissibleRootWedge lam α).val.val by simpa using hβ)
  · simp
  rw [dif_pos (show α.val ∈ (activeAdmissibleRootWedge lam α).val.val by simp)]
  have hadm : ∀ i, 0 ≤ signedRootWeight lam
      (({α.val} : Finset (PositiveRoot r)).erase α.val) i := by
    intro i
    simp [signedRootWeight]
  erw [dif_pos hadm]
  have hsign : realExteriorRootSign ({α.val} : Finset (PositiveRoot r))
      α.val = 1 := degreeZero_realExteriorRootSign_singleton_metriccodes2_89cbd172 α.val
  erw [hsign, one_smul]
  have hempty := admissibleRootWedge_zero_eq_empty lam
    (rootAdmissibleErase lam (activeAdmissibleRootWedge lam α)
      α.val (by simp) hadm)
  rw [hempty]
  rw [rootJointHarmonicDegreeZeroEquiv_coe]

theorem weightedExteriorActionCoboundary_degreeZero_eq_zero_iff
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0) :
    weightedExteriorActionCoboundary n lam 0 p = 0 ↔
      rootDegreeZeroPositiveCochain n lam p = 0 := by
  constructor
  · intro hp
    funext α
    apply Subtype.ext
    apply Subtype.ext
    change
      polarization r n (positiveRootFirst α.val)
        (positiveRootSecond α.val)
          (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
            youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) = 0
    rw [← weightedExteriorActionCoboundary_degreeZero_active_coe]
    have hcoord := congrFun hp (activeAdmissibleRootWedge lam α)
    exact congrArg (fun q : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (activeAdmissibleRootWedge lam α)) =>
        (((q.val : youngMultihomogeneousSubmodule n
          (rootWedgeWeight lam (activeAdmissibleRootWedge lam α))) :
            PolynomialSpace r n))) hcoord
  · intro hp
    funext S
    obtain ⟨α, hsingleton, hactive⟩ :=
      admissibleRootWedge_one_exists_active lam S
    let β : ActivePositiveRoot lam := ⟨α, hactive⟩
    have hS : S = activeAdmissibleRootWedge lam β := by
      apply Subtype.ext
      apply Subtype.ext
      exact hsingleton
    subst S
    apply Subtype.ext
    apply Subtype.ext
    rw [weightedExteriorActionCoboundary_degreeZero_active_coe]
    have hcoord := congrFun hp β
    exact congrArg (fun q : JointHarmonicWeightSpace n
      (activeRootRaisedWeight lam β) =>
        (((q.val : youngMultihomogeneousSubmodule n
          (activeRootRaisedWeight lam β)) : PolynomialSpace r n))) hcoord

theorem ker_weightedExteriorActionCoboundary_degreeZero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    LinearMap.ker (weightedExteriorActionCoboundary n lam 0) =
      LinearMap.ker (rootDegreeZeroPositiveCochain n lam) := by
  ext p
  exact weightedExteriorActionCoboundary_degreeZero_eq_zero_iff lam p

theorem rootDegreeZeroPositiveCochain_finrank_ker_add_finrank_ce_range
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) +
      Module.finrank ℝ
        (LinearMap.range (weightedChevalleyEilenbergDifferential n lam 0)) =
      Module.finrank ℝ (RootJointHarmonicChain n lam 0) := by
  letI : InnerProductSpace.Core ℝ (RootJointHarmonicChain n lam 0) :=
    rootJointHarmonicChainFischerCore n lam 0
  letI : NormedAddCommGroup (RootJointHarmonicChain n lam 0) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (RootJointHarmonicChain n lam 0) :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ
        (RootJointHarmonicChain n lam 0))
  letI : InnerProductSpace.Core ℝ (RootJointHarmonicChain n lam 1) :=
    rootJointHarmonicChainFischerCore n lam 1
  letI : NormedAddCommGroup (RootJointHarmonicChain n lam 1) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (RootJointHarmonicChain n lam 1) :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ
        (RootJointHarmonicChain n lam 1))
  have hadjoint :
      weightedExteriorActionCoboundary n lam 0 =
        (weightedExteriorActionDifferential n lam 0).adjoint := by
    apply (LinearMap.eq_adjoint_iff
      (weightedExteriorActionCoboundary n lam 0)
      (weightedExteriorActionDifferential n lam 0)).mpr
    intro x y
    change
      (rootJointHarmonicChainFischerCore n lam 1).inner
        (weightedExteriorActionCoboundary n lam 0 x) y =
      (rootJointHarmonicChainFischerCore n lam 0).inner x
        (weightedExteriorActionDifferential n lam 0 y)
    rw [degreeZeroFischerCore_inner_comm_metriccodes2_89cbd172
      (rootJointHarmonicChainFischerCore n lam 1),
      degreeZeroFischerCore_inner_comm_metriccodes2_89cbd172
        (rootJointHarmonicChainFischerCore n lam 0)]
    exact (weightedExteriorActionDifferential_fischer_adjoint lam y x).symm
  have hrank :
      Module.finrank ℝ
        (LinearMap.range (weightedExteriorActionCoboundary n lam 0)) =
      Module.finrank ℝ
        (LinearMap.range (weightedExteriorActionDifferential n lam 0)) := by
    rw [hadjoint]
    exact LinearMap.finrank_range_adjoint
      (weightedExteriorActionDifferential n lam 0)
  have h := LinearMap.finrank_range_add_finrank_ker
    (K := ℝ) (V := RootJointHarmonicChain n lam 0)
    (V₂ := RootJointHarmonicChain n lam 1)
      (weightedExteriorActionCoboundary n lam 0)
  rw [hrank, ker_weightedExteriorActionCoboundary_degreeZero lam] at h
  rw [weightedChevalleyEilenbergDifferential_degree_zero]
  omega

end

end UniversalBGGRootComplex

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherWeylBinomialDeterminant

def orthogonalCompleteSymmetricCoefficient (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then
    (((n + k.toNat - 1).choose k.toNat : ℕ) : ℤ)
  else 0

def orthogonalJacobiTrudiMatrix {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  fun i j =>
    orthogonalCompleteSymmetricCoefficient n
        ((lam i : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
      orthogonalCompleteSymmetricCoefficient n
        ((lam i : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2)

def orthogonalJacobiTrudiDimension {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) : ℤ :=
  (orthogonalJacobiTrudiMatrix n lam).det

@[simp] theorem orthogonalCompleteSymmetricCoefficient_nat
    (n k : ℕ) :
    orthogonalCompleteSymmetricCoefficient n (k : ℤ) =
      (((n + k - 1).choose k : ℕ) : ℤ) := by
  simp [orthogonalCompleteSymmetricCoefficient]

@[simp] theorem orthogonalCompleteSymmetricCoefficient_of_neg
    (n : ℕ) {k : ℤ} (hk : k < 0) :
    orthogonalCompleteSymmetricCoefficient n k = 0 := by
  simp [orthogonalCompleteSymmetricCoefficient, not_le.mpr hk]

end HigherWeylBinomialDeterminant

namespace HigherWeylGramAlternantCoefficient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity

def weylTargetExponent {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => lam i + r - i.val

@[simp] theorem weylTargetExponent_apply {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    weylTargetExponent lam i = lam i + r - i.val := by
  simp [weylTargetExponent]

def reversePermutationExponent {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => r - (σ i).val

@[simp] theorem reversePermutationExponent_apply {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) (i : Fin (r + 1)) :
    reversePermutationExponent σ i = r - (σ i).val := by
  simp [reversePermutationExponent]

def boundedExponent {r B : ℕ}
    (d : Fin (r + 1) → Fin (B + 1)) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (d i).val

@[simp] theorem boundedExponent_apply {r B : ℕ}
    (d : Fin (r + 1) → Fin (B + 1))
    (i : Fin (r + 1)) :
    boundedExponent d i = (d i).val := by
  simp [boundedExponent]

theorem boundedExponent_injective {r B : ℕ} :
    Function.Injective
      (boundedExponent (r := r) (B := B)) := by
  intro d e h
  funext i
  apply Fin.ext
  exact congrFun (congrArg DFunLike.coe h) i

def ambientBinomialPolynomial {r : ℕ}
    (n B : ℕ) : MvPolynomial (Fin (r + 1)) ℤ :=
  ∑ d : Fin (r + 1) → Fin (B + 1),
    MvPolynomial.monomial (boundedExponent d)
      (∏ i : Fin (r + 1),
        (((n + (d i).val - 1).choose (d i).val : ℕ) : ℤ))

theorem coeff_ambientBinomialPolynomial_of_le {r n B : ℕ}
    (m : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B) :
    AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B) m =
      ∏ i : Fin (r + 1),
        (((n + m i - 1).choose (m i) : ℕ) : ℤ) := by
  classical
  let d : Fin (r + 1) → Fin (B + 1) :=
    fun i => ⟨m i, by have := hm i; omega⟩
  have hd : boundedExponent d = m := by
    ext i
    simp [d]
  unfold ambientBinomialPolynomial
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
  · simp [hd, d]
  · intro e _ he
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact he (boundedExponent_injective (h.trans hd.symm))
  · simp

def gramPairExponent {r : ℕ}
    (z : UpperGramPair r) : Fin (r + 1) →₀ ℕ :=
  Finsupp.single z.val.1 1 + Finsupp.single z.val.2 1

@[simp] theorem gramPairExponent_apply {r : ℕ}
    (z : UpperGramPair r) (i : Fin (r + 1)) :
    gramPairExponent z i = gramPairRowDegree z i := by
  classical
  simp [gramPairExponent, gramPairRowDegree,
    Finsupp.single_apply, eq_comm]

def gramFamilyExponent {r : ℕ}
    (s : Finset (UpperGramPair r)) : Fin (r + 1) →₀ ℕ :=
  ∑ z ∈ s, gramPairExponent z

@[simp] theorem gramFamilyExponent_apply {r : ℕ}
    (s : Finset (UpperGramPair r)) (i : Fin (r + 1)) :
    gramFamilyExponent s i = gramFamilyRowDegree s i := by
  simp [gramFamilyExponent, gramFamilyRowDegree]

def gramEquationPolynomial (r : ℕ) :
    MvPolynomial (Fin (r + 1)) ℤ :=
  ∏ z : UpperGramPair r,
    (1 - MvPolynomial.X z.val.1 * MvPolynomial.X z.val.2)

theorem gramPairMonomial {r : ℕ} (z : UpperGramPair r) :
    (MvPolynomial.X z.val.1 * MvPolynomial.X z.val.2 :
      MvPolynomial (Fin (r + 1)) ℤ) =
        MvPolynomial.monomial (gramPairExponent z) 1 := by
  simp [MvPolynomial.X, gramPairExponent, MvPolynomial.monomial_mul]

theorem gramFamilyMonomial {r : ℕ}
    (s : Finset (UpperGramPair r)) :
    (∏ z ∈ s,
      (MvPolynomial.X z.val.1 * MvPolynomial.X z.val.2 :
        MvPolynomial (Fin (r + 1)) ℤ)) =
      MvPolynomial.monomial (gramFamilyExponent s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramFamilyExponent]
  | @insert z s hz ih =>
      rw [Finset.prod_insert hz, gramPairMonomial, ih]
      simp [gramFamilyExponent, hz, MvPolynomial.monomial_mul]

theorem gramEquationPolynomial_eq_sum (r : ℕ) :
    gramEquationPolynomial r =
      ∑ s ∈ (Finset.univ : Finset (UpperGramPair r)).powerset,
        MvPolynomial.monomial (gramFamilyExponent s)
          ((-1 : ℤ) ^ s.card) := by
  classical
  unfold gramEquationPolynomial
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.prod_const_one, mul_one]
  rw [gramFamilyMonomial]
  have hneg : (-1 : MvPolynomial (Fin (r + 1)) ℤ) =
      MvPolynomial.C (-1 : ℤ) := by simp
  rw [hneg]
  rw [← map_pow, MvPolynomial.C_mul_monomial, mul_one]

theorem coeff_ambientBinomialPolynomial_mul_gramEquationPolynomial
    {r n B : ℕ} (m : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B) :
    AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B *
          gramEquationPolynomial r) m =
      fullGramKoszulCoefficient n (fun i => m i) := by
  classical
  rw [gramEquationPolynomial_eq_sum, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  unfold fullGramKoszulCoefficient gramKoszulCoefficient
  apply Finset.sum_congr rfl
  intro s _
  rw [MvPolynomial.coeff_mul_monomial']
  by_cases hs : gramFamilyExponent s ≤ m
  · rw [if_pos hs,
      coeff_ambientBinomialPolynomial_of_le]
    · have hsrow : ∀ i, gramFamilyRowDegree s i ≤ m i := by
        intro i
        simpa using hs i
      unfold shiftedYoungAmbientCoefficient
      simp only [if_pos (hsrow _)]
      push_cast
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp
    · intro i
      have hbound := hm i
      have hsub : (m - gramFamilyExponent s) i ≤ m i := by
        simp
      omega
  · rw [if_neg hs]
    have hnot : ¬ ∀ i, gramFamilyRowDegree s i ≤ m i := by
      intro h
      apply hs
      intro i
      simpa using h i
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    rw [shiftedYoungAmbientCoefficient_eq_zero_of_not_le
      (fun i => m i) _ i (Nat.lt_of_not_ge hi)]
    simp

end HigherWeylGramAlternantCoefficient

namespace HigherWeylReversedAlternantCoefficient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity
open MetricCodes.Spherical.HigherWeylGramAlternantCoefficient

def reversedWeylPolynomial (r : ℕ) :
    MvPolynomial (Fin (r + 1)) ℤ :=
  Matrix.det fun i j : Fin (r + 1) =>
    (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ (r - j.val)

theorem reversePermutationMonomial {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) :
    (∏ i : Fin (r + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
        (r - (σ i).val)) =
      MvPolynomial.monomial (reversePermutationExponent σ) 1 := by
  classical
  rw [MvPolynomial.prod_X_pow]
  have h : Finsupp.indicator (Finset.univ : Finset (Fin (r + 1)))
      (fun i _ => r - (σ i).val) =
      reversePermutationExponent σ := by
    ext i
    simp
  rw [h]

theorem reversedWeylPolynomial_eq_sum (r : ℕ) :
    reversedWeylPolynomial r =
      ∑ σ : Equiv.Perm (Fin (r + 1)),
        MvPolynomial.monomial (reversePermutationExponent σ)
          (Equiv.Perm.sign σ : ℤ) := by
  classical
  unfold reversedWeylPolynomial
  erw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  change MvPolynomial.C (Equiv.Perm.sign σ : ℤ) *
    (∏ i : Fin (r + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
        (r - (σ i).val)) = _
  rw [reversePermutationMonomial]
  rw [MvPolynomial.C_mul_monomial, mul_one]

theorem reversePermutationExponent_le_weylTargetExponent_iff
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (σ : Equiv.Perm (Fin (r + 1))) :
    reversePermutationExponent σ ≤ weylTargetExponent lam ↔
      ∀ i, 0 ≤ weylShift lam σ i := by
  constructor
  · intro h i
    have hi := h i
    have hi' := i.isLt
    have hσ := (σ i).isLt
    simp [weylTargetExponent_apply,
      reversePermutationExponent_apply, weylShift] at hi ⊢
    omega
  · intro h i
    have hi := h i
    have hi' := i.isLt
    have hσ := (σ i).isLt
    simp [weylTargetExponent_apply,
      reversePermutationExponent_apply, weylShift] at hi ⊢
    omega

theorem weylTargetExponent_sub_reversePermutationExponent_apply
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (hσ : reversePermutationExponent σ ≤ weylTargetExponent lam)
    (i : Fin (r + 1)) :
    (weylTargetExponent lam - reversePermutationExponent σ) i =
      (weylShift lam σ i).toNat := by
  have h := hσ i
  have hi := i.isLt
  have hσi := (σ i).isLt
  simp [weylTargetExponent_apply,
    reversePermutationExponent_apply, weylShift] at h ⊢
  omega

theorem coeff_ambient_mul_gram_mul_reversedWeylPolynomial
    {r n B : ℕ} (lam : Fin (r + 1) → ℕ)
    (hB : ∀ i, weylTargetExponent lam i ≤ B) :
    AddMonoidAlgebra.coeff ((ambientBinomialPolynomial (r := r) n B *
          gramEquationPolynomial r) * reversedWeylPolynomial r) (weylTargetExponent lam) =
      alternatingGramKoszulCoefficient n lam := by
  classical
  rw [reversedWeylPolynomial_eq_sum, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  unfold alternatingGramKoszulCoefficient
  apply Finset.sum_congr rfl
  intro σ _
  rw [MvPolynomial.coeff_mul_monomial']
  by_cases hσ : reversePermutationExponent σ ≤ weylTargetExponent lam
  · rw [if_pos hσ,
      coeff_ambientBinomialPolynomial_mul_gramEquationPolynomial]
    · have hnonneg : ∀ i, 0 ≤ weylShift lam σ i :=
        (reversePermutationExponent_le_weylTargetExponent_iff
          lam σ).mp hσ
      rw [signedFullGramKoszulCoefficient, if_pos hnonneg]
      have hweights :
          (fun i => (weylTargetExponent lam -
            reversePermutationExponent σ) i) =
            (fun i => (weylShift lam σ i).toNat) := by
        funext i
        exact weylTargetExponent_sub_reversePermutationExponent_apply
          lam σ hσ i
      rw [hweights]
      ring
    · intro i
      have hb := hB i
      have hle : (weylTargetExponent lam -
          reversePermutationExponent σ) i ≤
            weylTargetExponent lam i := by simp
      omega
  · rw [if_neg hσ]
    have hnegative : ¬ ∀ i, 0 ≤ weylShift lam σ i :=
      mt (reversePermutationExponent_le_weylTargetExponent_iff
        lam σ).mpr hσ
    simp [signedFullGramKoszulCoefficient, hnegative]

end HigherWeylReversedAlternantCoefficient

namespace HigherWeylQuadraticDeterminantCoefficient

open MetricCodes.Spherical.HigherWeylGramAlternantCoefficient
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity

theorem coeff_ambientBinomialPolynomial_mul_monomial
    {r n B : ℕ} (m s : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B) :
    AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B *
          MvPolynomial.monomial s (1 : ℤ)) m =
      ∏ i : Fin (r + 1),
        orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (s i : ℤ)) := by
  classical
  rw [MvPolynomial.coeff_mul_monomial']
  by_cases hs : s ≤ m
  · rw [if_pos hs, mul_one,
      coeff_ambientBinomialPolynomial_of_le]
    · apply Finset.prod_congr rfl
      intro i _
      have hsi : s i ≤ m i := hs i
      have hcast : ((m i : ℤ) - (s i : ℤ)) = ((m i - s i : ℕ) : ℤ) := by
        omega
      rw [hcast, orthogonalCompleteSymmetricCoefficient_nat]
      simp
    · intro i
      have hbound := hm i
      simp
      omega
  · rw [if_neg hs]
    have hnot : ¬ ∀ i, s i ≤ m i := by
      intro h
      exact hs h
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply orthogonalCompleteSymmetricCoefficient_of_neg
    omega

theorem weylTargetExponent_sub_lowPower
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    ((weylTargetExponent lam i : ℤ) - (r - j.val : ℕ)) =
      (lam i : ℤ) - (i.val : ℤ) + (j.val : ℤ) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [weylTargetExponent_apply]
  omega

theorem weylTargetExponent_sub_highPower
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    ((weylTargetExponent lam i : ℤ) - (r + j.val + 2 : ℕ)) =
      (lam i : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2 := by
  have hi := i.isLt
  simp only [weylTargetExponent_apply]
  omega

theorem coeff_ambientBinomialPolynomial_mul_axisDifferenceProduct
    {r n B : ℕ} (m : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B)
    (a b : Fin (r + 1) → ℕ) :
    AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B *
          ∏ i : Fin (r + 1),
            ((MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ a i -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ b i)) m =
      ∏ i : Fin (r + 1),
        (orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (a i : ℤ)) -
         orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (b i : ℤ))) := by
  classical
  rw [Finset.prod_sub, Finset.mul_sum, MvPolynomial.coeff_sum,
    Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ⊆ (Finset.univ : Finset (Fin (r + 1))) :=
    Finset.mem_powerset.mp ht
  have hpoly :
      (∏ i ∈ Finset.univ \ t,
        (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ a i) *
        (∏ i ∈ t,
          (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ b i) =
        MvPolynomial.monomial
          (Finsupp.indicator (Finset.univ \ t) (fun i _ => a i) +
            Finsupp.indicator t (fun i _ => b i)) (1 : ℤ) := by
    rw [MvPolynomial.prod_X_pow, MvPolynomial.prod_X_pow,
      MvPolynomial.monomial_mul, mul_one]
  have hsign :
      (-1 : MvPolynomial (Fin (r + 1)) ℤ) ^ t.card =
        MvPolynomial.C ((-1 : ℤ) ^ t.card) := by simp
  rw [hsign]
  rw [mul_assoc (MvPolynomial.C _) _ _, hpoly]
  rw [mul_left_comm (ambientBinomialPolynomial (r := r) n B),
    MvPolynomial.coeff_C_mul,
    coeff_ambientBinomialPolynomial_mul_monomial m _ hm]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_sdiff ht']
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i hi
    have hnot : i ∉ t := (Finset.mem_sdiff.mp hi).2
    simp [Finsupp.indicator_apply, hi, hnot]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [Finsupp.indicator_apply, hi]

theorem coeff_ambientBinomialPolynomial_mul_det_separable
    {r n B : ℕ} (m : Fin (r + 1) →₀ ℕ)
    (a b : Fin (r + 1) → Fin (r + 1) → ℕ)
    (hm : ∀ i, m i ≤ B) :
    AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B *
          Matrix.det (fun i j : Fin (r + 1) =>
            (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ a i j -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ b i j)) m =
      Matrix.det (fun i j : Fin (r + 1) =>
        orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (a i j : ℤ)) -
        orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (b i j : ℤ))) := by
  classical
  erw [← Matrix.det_transpose, Matrix.det_apply',
    Finset.mul_sum, MvPolynomial.coeff_sum,
    ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  change
    AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B *
        (MvPolynomial.C (Equiv.Perm.sign σ : ℤ) *
          ∏ i : Fin (r + 1),
            ((MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                a i (σ i) -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                b i (σ i)))) m =
      (Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin (r + 1),
          (orthogonalCompleteSymmetricCoefficient n
              ((m i : ℤ) - (a i (σ i) : ℤ)) -
            orthogonalCompleteSymmetricCoefficient n
              ((m i : ℤ) - (b i (σ i) : ℤ)))
  rw [mul_left_comm (ambientBinomialPolynomial (r := r) n B),
    MvPolynomial.coeff_C_mul,
    coeff_ambientBinomialPolynomial_mul_axisDifferenceProduct m hm
      (fun i => a i (σ i)) (fun i => b i (σ i))]

theorem coeff_ambientBinomialPolynomial_mul_orthogonalDenominator
    {r n B : ℕ} (lam : Fin (r + 1) → ℕ)
    (hB : ∀ i, weylTargetExponent lam i ≤ B) :
    AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B *
          Matrix.det (fun i j : Fin (r + 1) =>
            (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                (r - j.val) -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                (r + j.val + 2))) (weylTargetExponent lam) =
      orthogonalJacobiTrudiDimension n lam := by
  rw [coeff_ambientBinomialPolynomial_mul_det_separable
    (weylTargetExponent lam)
    (fun _ j => r - j.val)
    (fun _ j => r + j.val + 2) hB]
  unfold orthogonalJacobiTrudiDimension orthogonalJacobiTrudiMatrix
  congr 1
  funext i j
  rw [weylTargetExponent_sub_lowPower,
    weylTargetExponent_sub_highPower]

theorem gramEquationPolynomial_eq_upperPairProduct (r : ℕ) :
    gramEquationPolynomial r =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ici i,
        (1 - MvPolynomial.X i * MvPolynomial.X j :
          MvPolynomial (Fin (r + 1)) ℤ) := by
  classical
  let pairs : Finset (Fin (r + 1) × Fin (r + 1)) :=
    (Finset.univ.product Finset.univ).filter (fun z => z.1 ≤ z.2)
  unfold gramEquationPolynomial
  calc
    _ = ∏ z ∈ pairs,
          (1 - MvPolynomial.X z.1 * MvPolynomial.X z.2 :
            MvPolynomial (Fin (r + 1)) ℤ) := by
          symm
          apply Finset.prod_subtype pairs
          intro z
          simp [pairs]
    _ = ∏ i ∈ (Finset.univ : Finset (Fin (r + 1))),
          ∏ j ∈ Finset.Ici i,
            (1 - MvPolynomial.X i * MvPolynomial.X j :
              MvPolynomial (Fin (r + 1)) ℤ) := by
          apply Finset.prod_finset_product pairs Finset.univ
            (fun i : Fin (r + 1) => Finset.Ici i)
          intro z
          simp [pairs]
    _ = _ := by simp

end HigherWeylQuadraticDeterminantCoefficient

namespace HigherWeylGramOrthogonalJacobiTrudi

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.OrthogonalDenominator
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylGramAlternantCoefficient
open MetricCodes.Spherical.HigherWeylReversedAlternantCoefficient
open MetricCodes.Spherical.HigherWeylQuadraticDeterminantCoefficient

theorem alternatingGramKoszulCoefficient_eq_orthogonalJacobiTrudiDimension
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    alternatingGramKoszulCoefficient n lam =
      orthogonalJacobiTrudiDimension n lam := by
  classical
  let B : ℕ := ∑ i : Fin (r + 1), weylTargetExponent lam i
  have hB : ∀ i, weylTargetExponent lam i ≤ B := by
    intro i
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hdenominator :
      Matrix.det (fun i j : Fin (r + 1) =>
        (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
            (r - j.val) -
          (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
            (r + j.val + 2)) =
        reversedWeylPolynomial r * gramEquationPolynomial r := by
    rw [gramEquationPolynomial_eq_upperPairProduct]
    exact det_orthogonal_denominator
      (fun i : Fin (r + 1) =>
        (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ))
  calc
    alternatingGramKoszulCoefficient n lam =
        AddMonoidAlgebra.coeff ((ambientBinomialPolynomial (r := r) n B *
            gramEquationPolynomial r) * reversedWeylPolynomial r) (weylTargetExponent lam) :=
      (coeff_ambient_mul_gram_mul_reversedWeylPolynomial lam hB).symm
    _ = AddMonoidAlgebra.coeff (ambientBinomialPolynomial (r := r) n B *
            Matrix.det (fun i j : Fin (r + 1) =>
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                  (r - j.val) -
                (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                  (r + j.val + 2))) (weylTargetExponent lam) := by
      rw [hdenominator]
      congr 1
      ring
    _ = orthogonalJacobiTrudiDimension n lam :=
      coeff_ambientBinomialPolynomial_mul_orthogonalDenominator lam hB

end HigherWeylGramOrthogonalJacobiTrudi

namespace HigherWeylGeneralRowNormalization

def risingFactorProduct (M q : ℕ) : ℝ :=
  ∏ a ∈ Finset.range q, (((M + a + 1 : ℕ) : ℝ))

theorem risingFactorProduct_eq_ascFactorial (M q : ℕ) :
    risingFactorProduct M q =
      (((M + 1).ascFactorial q : ℕ) : ℝ) := by
  rw [Nat.ascFactorial_eq_prod_range]
  push_cast
  unfold risingFactorProduct
  apply Finset.prod_congr rfl
  intro a _
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem risingFactorProduct_pos (M q : ℕ) :
    0 < risingFactorProduct M q := by
  unfold risingFactorProduct
  exact Finset.prod_pos fun a _ => by positivity

theorem factorial_mul_risingFactorProduct (M q : ℕ) :
    (M.factorial : ℝ) * risingFactorProduct M q =
      ((M + q).factorial : ℝ) := by
  rw [risingFactorProduct_eq_ascFactorial]
  exact_mod_cast Nat.factorial_mul_ascFactorial M q

theorem normalized_choose_rising
    (M k t q : ℕ) (ht : t ≤ q) :
    ((((M + k + q).choose (k + t) : ℕ) : ℝ) /
        risingFactorProduct (M + k) q) /
      ((((M + q).choose t : ℕ) : ℝ) /
        risingFactorProduct M q) =
      (((M + k).choose k : ℝ) /
        ((k + t).choose k : ℝ)) := by
  have hlarge : k + t ≤ M + k + q := by omega
  have hbase : t ≤ M + q := by omega
  have hsmall : k ≤ M + k := by omega
  have ht' : k ≤ k + t := by omega
  rw [Nat.cast_choose ℝ hlarge,
    Nat.cast_choose ℝ hbase,
    Nat.cast_choose ℝ hsmall,
    Nat.cast_choose ℝ ht']
  have hlargeSub : M + k + q - (k + t) = M + q - t := by omega
  have hsmallSub : M + k - k = M := by omega
  have htSub : k + t - k = t := by omega
  rw [hlargeSub, hsmallSub, htSub]
  have htop := factorial_mul_risingFactorProduct (M + k) q
  have hbottom := factorial_mul_risingFactorProduct M q
  have hfactorial (a : ℕ) : (a.factorial : ℝ) ≠ 0 := by positivity
  have htopDen : risingFactorProduct (M + k) q ≠ 0 :=
    (risingFactorProduct_pos (M + k) q).ne'
  have hbottomDen : risingFactorProduct M q ≠ 0 :=
    (risingFactorProduct_pos M q).ne'
  rw [← htop, ← hbottom]
  field_simp [hfactorial, htopDen, hbottomDen]

theorem normalized_choose_rising_with_linear
    (M k t q : ℕ) (ht : t ≤ q)
    (a b : ℝ) (hb : b ≠ 0) :
    (((((M + k + q).choose (k + t) : ℕ) : ℝ) * a /
        risingFactorProduct (M + k) q) /
      ((((M + q).choose t : ℕ) : ℝ) * b /
        risingFactorProduct M q)) =
      (a / b) * (((M + k).choose k : ℝ) /
        ((k + t).choose k : ℝ)) := by
  have hB : ((((M + q).choose t : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show t ≤ M + q by omega)).ne'
  have hD : risingFactorProduct (M + k) q ≠ 0 :=
    (risingFactorProduct_pos (M + k) q).ne'
  have hD₀ : risingFactorProduct M q ≠ 0 :=
    (risingFactorProduct_pos M q).ne'
  calc
    _ = (a / b) *
        (((((M + k + q).choose (k + t) : ℕ) : ℝ) /
          risingFactorProduct (M + k) q) /
        ((((M + q).choose t : ℕ) : ℝ) /
          risingFactorProduct M q)) := by
      field_simp [hB, hD, hD₀, hb]
    _ = _ := by rw [normalized_choose_rising M k t q ht]

end HigherWeylGeneralRowNormalization

end

noncomputable section

set_option autoImplicit false

namespace HigherWeylGeneralRowFactor

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylGeneralRowNormalization

def orthogonalRowScale {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : ℝ :=
  (orthogonalCompleteSymmetricCoefficient n
      ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
    (2 * (lam i : ℝ) + (n : ℝ) -
      2 * ((i.val + 1 : ℕ) : ℝ)) /
    risingFactorProduct (Weyl.tailLength n r i + lam i) (2 * r + 2)

theorem baselineLinear_ne_zero {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (i : Fin (r + 1)) :
    (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ) ≠ 0 :=
  (Weyl.linearDenominator_pos hn i).ne'

theorem orthogonalRowScale_div_zero_eq_rowFactor
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    orthogonalRowScale n lam i /
        orthogonalRowScale n (fun _ : Fin (r + 1) => 0) i =
      Weyl.rowFactor n lam i := by
  let M := Weyl.tailLength n r i
  let k := lam i
  let t := Weyl.rowTail i
  let q := 2 * r + 2
  let a : ℝ := 2 * (lam i : ℝ) + (n : ℝ) -
    2 * ((i.val + 1 : ℕ) : ℝ)
  let b : ℝ := (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)
  have ht : t ≤ q := by
    dsimp [t, q]
    unfold Weyl.rowTail
    omega
  have hb : b ≠ 0 := baselineLinear_ne_zero hn i
  have hupper : M + k + q = n + (k + t) - 1 := by
    dsimp [M, k, q, t]
    unfold Weyl.tailLength Weyl.rowTail
    have hi := i.isLt
    omega
  have hbase : M + q = n + t - 1 := by
    dsimp [M, q, t]
    unfold Weyl.tailLength Weyl.rowTail
    have hi := i.isLt
    omega
  have h := normalized_choose_rising_with_linear
    M k t q ht a b hb
  rw [hupper, hbase] at h
  rw [Weyl.rowFactor_eq_binomial]
  unfold orthogonalRowScale
  simp only [orthogonalCompleteSymmetricCoefficient_nat,
    Nat.cast_zero, zero_add, mul_zero]
  simpa [M, k, t, q, a, b, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using h

end HigherWeylGeneralRowFactor

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherWeylDescendingRowFactors

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylGeneralRowNormalization

theorem descendingFactorProduct_eq_risingFactorProduct
    (M q : ℕ) :
    (∏ a ∈ Finset.range q,
      (((M + q : ℕ) : ℝ) - (a : ℝ))) =
        risingFactorProduct M q := by
  calc
    _ = ∏ a ∈ Finset.range q,
          (((M + (q - 1 - a) + 1 : ℕ) : ℝ)) := by
      apply Finset.prod_congr rfl
      intro a ha
      have ha' : a < q := Finset.mem_range.mp ha
      have hle : a ≤ M + q := by omega
      rw [← Nat.cast_sub hle]
      congr 1
      omega
    _ = ∏ a ∈ Finset.range q,
          (((M + a + 1 : ℕ) : ℝ)) :=
      Finset.prod_range_reflect
        (fun a : ℕ => (((M + a + 1 : ℕ) : ℝ))) q
    _ = _ := rfl

theorem descendingRowFactors_eq_risingFactorProduct
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    (∏ a ∈ Finset.range (2 * r + 2),
      ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
        (a : ℝ))) =
      risingFactorProduct (Weyl.tailLength n r i + lam i)
        (2 * r + 2) := by
  let M := Weyl.tailLength n r i + lam i
  let q := 2 * r + 2
  have hi := i.isLt
  have htail : i.val + r + 3 ≤ n := by omega
  have htop : M + q = n + lam i + r - i.val - 1 := by
    dsimp [M, q]
    unfold Weyl.tailLength
    omega
  calc
    _ = ∏ a ∈ Finset.range q,
          (((M + q : ℕ) : ℝ) - (a : ℝ)) := by
      apply Finset.prod_congr rfl
      intro a _
      rw [htop]
      rw [Nat.cast_sub (show 1 ≤ n + lam i + r - i.val by omega),
        Nat.cast_sub (show i.val ≤ n + lam i + r by omega)]
      push_cast
      ring
    _ = risingFactorProduct M q :=
      descendingFactorProduct_eq_risingFactorProduct M q
    _ = _ := rfl

end HigherWeylDescendingRowFactors

end

section

set_option autoImplicit false

namespace HigherWeylShiftedSquarePairNormalization

open MetricCodes.Spherical.HigherHierarchy

theorem shifted_square_pair_ratio_eq_pairFactor
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {i j : Fin (r + 1)} (hij : i < j) :
    ((((lam i : ℝ) - (i.val : ℝ)) *
          (((lam i : ℝ) - (i.val : ℝ)) + (n : ℝ) - 2) -
        ((lam j : ℝ) - (j.val : ℝ)) *
          (((lam j : ℝ) - (j.val : ℝ)) + (n : ℝ) - 2)) /
      (((-(i.val : ℝ)) * ((-(i.val : ℝ)) + (n : ℝ) - 2)) -
        ((-(j.val : ℝ)) * ((-(j.val : ℝ)) + (n : ℝ) - 2)))) =
      Weyl.pairFactor n lam i j := by
  have hindex : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
    have hlt : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast hij
    linarith
  have hsum : (n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2 ≠ 0 :=
    (Weyl.sumDenominator_pos hn i j).ne'
  have hbase :
      ((-(i.val : ℝ)) * ((-(i.val : ℝ)) + (n : ℝ) - 2)) -
        ((-(j.val : ℝ)) * ((-(j.val : ℝ)) + (n : ℝ) - 2)) =
      ((j.val : ℝ) - (i.val : ℝ)) *
        ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2) := by
    ring
  rw [hbase]
  unfold Weyl.pairFactor
  field_simp [hindex, hsum]
  <;> ring

end HigherWeylShiftedSquarePairNormalization

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherWeylAllRankCommonInvariantPolynomial

open Polynomial

def commonInvariantPolynomial (n : ℝ) (r k : ℕ) : Polynomial ℝ :=
  ∏ q ∈ Finset.range k,
    (X + C (((r : ℝ) - (q : ℝ)) * (n - (r : ℝ) - 2 + (q : ℝ))))

theorem commonInvariantPolynomial_natDegree (n : ℝ) (r k : ℕ) :
    (commonInvariantPolynomial n r k).natDegree = k := by
  classical
  unfold commonInvariantPolynomial
  rw [Polynomial.natDegree_prod_of_monic]
  · calc
      _ = ∑ _q ∈ Finset.range k, 1 := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Polynomial.natDegree_X_add_C _
      _ = k := by simp
  · intro q hq
    exact Polynomial.monic_X_add_C _

theorem commonInvariantPolynomial_eval (n z : ℝ) (r k : ℕ) :
    (commonInvariantPolynomial n r k).eval (z * (z + n - 2)) =
      (∏ q ∈ Finset.range k, (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range k,
          (n + z - (r : ℝ) - 2 + (q : ℝ))) := by
  classical
  unfold commonInvariantPolynomial
  simp_rw [Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  ring

theorem commonInvariantPolynomial_mul_natDegree_le
    (n : ℝ) (r j : ℕ) (hj : j ≤ r)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ j) :
    (commonInvariantPolynomial n r (r - j) * p).natDegree ≤ r := by
  calc
    _ ≤ (commonInvariantPolynomial n r (r - j)).natDegree +
        p.natDegree := Polynomial.natDegree_mul_le
    _ ≤ (r - j) + j := by
      rw [commonInvariantPolynomial_natDegree]
      omega
    _ = r := Nat.sub_add_cancel hj

end HigherWeylAllRankCommonInvariantPolynomial

namespace HigherWeylMiddleProductClosedForm

def middleProducts (n z : ℝ) : ℕ → (ℝ × ℝ)
  | 0 => ((n + z - 2) * (n + z - 1), (z - 1) * z)
  | j + 1 =>
      ((middleProducts n z j).1 *
          ((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ))),
       (middleProducts n z j).2 *
          ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1)))

def centeredProduct (x : ℝ) (j : ℕ) : ℝ :=
  ∏ s ∈ Finset.range (2 * j + 2),
    (x + (j : ℝ) - (s : ℝ))

@[simp] theorem centeredProduct_zero (x : ℝ) :
    centeredProduct x 0 = (x - 1) * x := by
  norm_num [centeredProduct, Finset.prod_range_succ]
  ring

theorem centeredProduct_succ (x : ℝ) (j : ℕ) :
    centeredProduct x (j + 1) =
      centeredProduct x j *
        ((x - (j : ℝ) - 2) * (x + (j : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun s => x + (j : ℝ) + 1 - (s : ℝ)
  have hshift :
      (∏ s ∈ Finset.range (2 * j + 2), f (s + 1)) =
        centeredProduct x j := by
    unfold centeredProduct
    apply Finset.prod_congr rfl
    intro s _
    simp [f, Nat.cast_add]
  change
    (∏ s ∈ Finset.range (2 * (j + 1) + 2),
      (x + ((j + 1 : ℕ) : ℝ) - (s : ℝ))) =
      centeredProduct x j *
        ((x - (j : ℝ) - 2) * (x + (j : ℝ) + 1))
  have hlen : 2 * (j + 1) + 2 = (2 * j + 3) + 1 := by omega
  rw [hlen]
  have hfactor :
      (fun s : ℕ => x + ((j + 1 : ℕ) : ℝ) - (s : ℝ)) = f := by
    funext s
    simp [f, Nat.cast_add]
    ring
  rw [hfactor, Finset.prod_range_succ' f (2 * j + 3)]
  have hmid : 2 * j + 3 = (2 * j + 2) + 1 := by omega
  rw [hmid, Finset.prod_range_succ
    (fun s : ℕ => f (s + 1)) (2 * j + 2), hshift]
  simp [f, Nat.cast_add, Nat.cast_mul]
  ring

theorem middleProducts_fst_eq_centeredProduct
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).1 =
      centeredProduct (n + z - 1) j := by
  induction j with
  | zero =>
      rw [middleProducts, centeredProduct_zero]
      ring
  | succ j ih =>
      rw [middleProducts, ih, centeredProduct_succ]
      ring

theorem middleProducts_snd_eq_centeredProduct
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).2 = centeredProduct z j := by
  induction j with
  | zero => simp [middleProducts]
  | succ j ih =>
      rw [middleProducts, ih, centeredProduct_succ]

theorem middleProducts_fst_eq_prod
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).1 =
      ∏ s ∈ Finset.range (2 * j + 2),
        (n + z + (j : ℝ) - 1 - (s : ℝ)) := by
  rw [middleProducts_fst_eq_centeredProduct]
  unfold centeredProduct
  apply Finset.prod_congr rfl
  intro s _
  ring

theorem middleProducts_snd_eq_prod
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).2 =
      ∏ s ∈ Finset.range (2 * j + 2),
        (z + (j : ℝ) - (s : ℝ)) := by
  rw [middleProducts_snd_eq_centeredProduct]
  rfl

end HigherWeylMiddleProductClosedForm

namespace HigherWeylAllRankReflectedPrefixSuffixFactor

open MetricCodes.Spherical.HigherWeylAllRankCommonInvariantPolynomial
open MetricCodes.Spherical.HigherWeylMiddleProductClosedForm

theorem prod_prefix_suffix_sub_factor
    {R : Type*} [CommRing R] (f d : ℕ → R) (k m : ℕ) :
    (∏ q ∈ Finset.range k, f q) *
        (∏ q ∈ Finset.range (m + k), d (k + q)) -
      (∏ q ∈ Finset.range (k + m), f q) *
        (∏ q ∈ Finset.range k, d (k + m + q)) =
      (∏ q ∈ Finset.range k, f q) *
        (∏ q ∈ Finset.range k, d (k + m + q)) *
        ((∏ q ∈ Finset.range m, d (k + q)) -
          (∏ q ∈ Finset.range m, f (k + q))) := by
  rw [Finset.prod_range_add (fun q => d (k + q)) m k,
    Finset.prod_range_add f k m]
  simp only [add_assoc]
  ring

theorem orthogonal_reflected_prefix_suffix_factor
    (n z : ℝ) (r j : ℕ) (hj : j ≤ r) :
    ((∏ q ∈ Finset.range (r - j),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
        (n + z + (r : ℝ) - 1 - ((r - j + q : ℕ) : ℝ))) -
     (∏ q ∈ Finset.range (r + j + 2),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
        (n + z + (r : ℝ) - 1 - ((r + j + 2 + q : ℕ) : ℝ)))) =
      ((∏ q ∈ Finset.range (r - j),
          (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range (r - j),
          (n + z - (r : ℝ) - 2 + (q : ℝ)))) *
      ((∏ q ∈ Finset.range (2 * j + 2),
          (n + z + (j : ℝ) - 1 - (q : ℝ))) -
        (∏ q ∈ Finset.range (2 * j + 2),
          (z + (j : ℝ) - (q : ℝ)))) := by
  let k := r - j
  let m := 2 * j + 2
  have hcast : (k : ℝ) = (r : ℝ) - (j : ℝ) := by
    dsimp [k]
    rw [Nat.cast_sub hj]
  have hlen₁ : 2 * r + 2 - (r - j) = m + k := by
    dsimp [m, k]
    omega
  have hlen₂ : r + j + 2 = k + m := by
    dsimp [m, k]
    omega
  have hlen₃ : 2 * r + 2 - (r + j + 2) = k := by
    dsimp [k]
    omega
  have houter :
      (∏ q ∈ Finset.range k,
        (n + z + (r : ℝ) - 1 - ((k + m + q : ℕ) : ℝ))) =
      (∏ q ∈ Finset.range k,
        (n + z - (r : ℝ) - 2 + (q : ℝ))) := by
    calc
      _ = ∏ q ∈ Finset.range k,
          (n + z - (r : ℝ) - 2 + ((k - 1 - q : ℕ) : ℝ)) := by
        apply Finset.prod_congr rfl
        intro q hq
        have hqk : q < k := Finset.mem_range.mp hq
        have hsub : ((k - 1 - q : ℕ) : ℝ) =
            (k : ℝ) - 1 - q := by
          rw [Nat.cast_sub (show q ≤ k - 1 by omega),
            Nat.cast_sub (show 1 ≤ k by omega)]
          norm_num
        rw [hsub]
        dsimp [m]
        push_cast
        rw [hcast]
        ring
      _ = _ := Finset.prod_range_reflect
        (fun q : ℕ => n + z - (r : ℝ) - 2 + (q : ℝ)) k
  have hmiddleD :
      (∏ q ∈ Finset.range m,
        (n + z + (r : ℝ) - 1 - ((k + q : ℕ) : ℝ))) =
      (∏ q ∈ Finset.range m,
        (n + z + (j : ℝ) - 1 - (q : ℝ))) := by
    apply Finset.prod_congr rfl
    intro q hq
    push_cast
    rw [hcast]
    ring
  have hmiddleF :
      (∏ q ∈ Finset.range m,
        (z + (r : ℝ) - ((k + q : ℕ) : ℝ))) =
      (∏ q ∈ Finset.range m,
        (z + (j : ℝ) - (q : ℝ))) := by
    apply Finset.prod_congr rfl
    intro q hq
    push_cast
    rw [hcast]
    ring
  rw [hlen₃, hlen₁, hlen₂]
  change
    (∏ q ∈ Finset.range k, (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range (m + k),
          (n + z + (r : ℝ) - 1 - ((k + q : ℕ) : ℝ))) -
      (∏ q ∈ Finset.range (k + m),
        (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range k,
          (n + z + (r : ℝ) - 1 - ((k + m + q : ℕ) : ℝ))) = _
  rw [prod_prefix_suffix_sub_factor
    (fun q => z + (r : ℝ) - (q : ℝ))
    (fun q => n + z + (r : ℝ) - 1 - (q : ℝ)) k m,
    houter, hmiddleD, hmiddleF]

theorem orthogonal_reflected_prefix_suffix_eq_invariant_middle
    (n z : ℝ) (r j : ℕ) (hj : j ≤ r) :
    ((∏ q ∈ Finset.range (r - j),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
        (n + z + (r : ℝ) - 1 - ((r - j + q : ℕ) : ℝ))) -
     (∏ q ∈ Finset.range (r + j + 2),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
        (n + z + (r : ℝ) - 1 - ((r + j + 2 + q : ℕ) : ℝ)))) =
      (commonInvariantPolynomial n r (r - j)).eval
          (z * (z + n - 2)) *
        ((middleProducts n z j).1 -
          (middleProducts n z j).2) := by
  rw [orthogonal_reflected_prefix_suffix_factor n z r j hj,
    commonInvariantPolynomial_eval,
    middleProducts_fst_eq_prod,
    middleProducts_snd_eq_prod]

end HigherWeylAllRankReflectedPrefixSuffixFactor

namespace HigherWeylAllRankJacobiTrudiWeylEvaluation

open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylShiftedSquarePairNormalization
open MetricCodes.Spherical.HigherWeylGeneralRowFactor
open MetricCodes.Spherical.HigherWeylGeneralRowNormalization
open MetricCodes.Spherical.HigherWeylDescendingRowFactors
open MetricCodes.Spherical.HigherWeylAllRankCommonInvariantPolynomial
open MetricCodes.Spherical.HigherWeylAllRankReflectedPrefixSuffixFactor
open MetricCodes.Spherical.HigherWeylMiddleProductClosedForm
open MetricCodes.Spherical.HigherHierarchy

theorem orthogonalCompleteSymmetricCoefficient_succ
    {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (k + 1) * orthogonalCompleteSymmetricCoefficient n (k + 1) =
      ((n : ℤ) + k) * orthogonalCompleteSymmetricCoefficient n k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
      orthogonalCompleteSymmetricCoefficient_nat,
      orthogonalCompleteSymmetricCoefficient_nat]
    have h := Nat.add_one_mul_choose_eq (n + m - 1) m
    have hfirst : n + m - 1 + 1 = n + m := by omega
    have hsecond : n + (m + 1) - 1 = n + m := by omega
    rw [hfirst] at h
    rw [hsecond]
    have h' := h.symm
    rw [Nat.mul_comm] at h'
    exact_mod_cast h'
  · have hkneg : k < 0 := lt_of_not_ge hk
    by_cases hnext : k + 1 = 0
    · rw [hnext]
      simp [orthogonalCompleteSymmetricCoefficient,
        not_le.mpr hkneg]
    · have hnextneg : k + 1 < 0 := by omega
      rw [orthogonalCompleteSymmetricCoefficient_of_neg n hkneg,
        orthogonalCompleteSymmetricCoefficient_of_neg n hnextneg]
      ring

theorem orthogonalCompleteSymmetricCoefficient_descend
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r k : ℕ) :
    (∏ q ∈ Finset.range k,
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k : ℤ)) =
      (∏ q ∈ Finset.range k,
        (z + (r : ℤ) - (q : ℤ))) *
          orthogonalCompleteSymmetricCoefficient n
            (z + (r : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hstep :
          ((n : ℤ) + z + (r : ℤ) - 1 - (k : ℤ)) *
              orthogonalCompleteSymmetricCoefficient n
                (z + (r : ℤ) - ((k + 1 : ℕ) : ℤ)) =
            (z + (r : ℤ) - (k : ℤ)) *
              orthogonalCompleteSymmetricCoefficient n
                (z + (r : ℤ) - (k : ℤ)) := by
        convert (orthogonalCompleteSymmetricCoefficient_succ hn
          (z + (r : ℤ) - (k : ℤ) - 1)).symm using 1 <;>
          push_cast <;> ring_nf
      calc
        _ = (∏ q ∈ Finset.range k,
            ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
              (((n : ℤ) + z + (r : ℤ) - 1 - (k : ℤ)) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ) - ((k + 1 : ℕ) : ℤ))) := by ring
        _ = (∏ q ∈ Finset.range k,
            ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
              ((z + (r : ℤ) - (k : ℤ)) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ) - (k : ℤ))) := by rw [hstep]
        _ = (z + (r : ℤ) - (k : ℤ)) *
              ((∏ q ∈ Finset.range k,
                ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ) - (k : ℤ))) := by ring
        _ = (z + (r : ℤ) - (k : ℤ)) *
              ((∏ q ∈ Finset.range k,
                (z + (r : ℤ) - (q : ℤ))) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ))) := by rw [ih]
        _ = _ := by ring

theorem orthogonalCompleteSymmetricCoefficient_descend_commonDenominator
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r L k : ℕ) (hk : k ≤ L) :
    (∏ q ∈ Finset.range L,
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k : ℤ)) =
      orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) *
        (∏ q ∈ Finset.range k,
          (z + (r : ℤ) - (q : ℤ))) *
        (∏ q ∈ Finset.range (L - k),
          ((n : ℤ) + z + (r : ℤ) - 1 - ((k + q : ℕ) : ℤ))) := by
  have hsplit :
      (∏ q ∈ Finset.range L,
        ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) =
        (∏ q ∈ Finset.range k,
          ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        (∏ q ∈ Finset.range (L - k),
          ((n : ℤ) + z + (r : ℤ) - 1 - ((k + q : ℕ) : ℤ))) := by
    convert Finset.prod_range_add
      (fun q : ℕ => ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ)))
      k (L - k) using 1 <;>
      simp [Nat.add_sub_of_le hk]
  rw [hsplit]
  have hdesc := orthogonalCompleteSymmetricCoefficient_descend
    hn z r k
  linear_combination
    (∏ q ∈ Finset.range (L - k),
      ((n : ℤ) + z + (r : ℤ) - 1 - ((k + q : ℕ) : ℤ))) * hdesc

theorem orthogonalCompleteSymmetricCoefficient_descend_commonDenominator_sub
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r L k₁ k₂ : ℕ)
    (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L) :
    (∏ q ∈ Finset.range L,
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        (orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k₁ : ℤ)) -
         orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k₂ : ℤ))) =
      orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) *
        ((∏ q ∈ Finset.range k₁,
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (L - k₁),
            ((n : ℤ) + z + (r : ℤ) - 1 - ((k₁ + q : ℕ) : ℤ))) -
         (∏ q ∈ Finset.range k₂,
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (L - k₂),
            ((n : ℤ) + z + (r : ℤ) - 1 - ((k₂ + q : ℕ) : ℤ)))) := by
  have h₁ := orthogonalCompleteSymmetricCoefficient_descend_commonDenominator
    hn z r L k₁ hk₁
  have h₂ := orthogonalCompleteSymmetricCoefficient_descend_commonDenominator
    hn z r L k₂ hk₂
  linear_combination h₁ - h₂

theorem orthogonalCompleteSymmetricCoefficient_reflected_commonDenominator
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r j : ℕ) (hj : j ≤ r) :
    (∏ q ∈ Finset.range (2 * r + 2),
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        (orthogonalCompleteSymmetricCoefficient n (z + (j : ℤ)) -
         orthogonalCompleteSymmetricCoefficient n (z - (j : ℤ) - 2)) =
      orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) *
        ((∏ q ∈ Finset.range (r - j),
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
            ((n : ℤ) + z + (r : ℤ) - 1 -
              ((r - j + q : ℕ) : ℤ))) -
         (∏ q ∈ Finset.range (r + j + 2),
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
            ((n : ℤ) + z + (r : ℤ) - 1 -
              ((r + j + 2 + q : ℕ) : ℤ)))) := by
  have hfirst : r - j ≤ 2 * r + 2 := by omega
  have hsecond : r + j + 2 ≤ 2 * r + 2 := by omega
  have hindex₁ : z + (r : ℤ) - ((r - j : ℕ) : ℤ) =
      z + (j : ℤ) := by
    rw [Nat.cast_sub hj]
    ring
  have hindex₂ : z + (r : ℤ) - ((r + j + 2 : ℕ) : ℤ) =
      z - (j : ℤ) - 2 := by
    push_cast
    ring
  have h := orthogonalCompleteSymmetricCoefficient_descend_commonDenominator_sub
    hn z r (2 * r + 2) (r - j) (r + j + 2) hfirst hsecond
  rw [hindex₁, hindex₂] at h
  exact h

theorem orthogonalJacobiTrudiDimension_zero
    {r n : ℕ} :
    orthogonalJacobiTrudiDimension n
      (fun _ : Fin (r + 1) => 0) = 1 := by
  classical
  have hupper :
      (orthogonalJacobiTrudiMatrix n
        (fun _ : Fin (r + 1) => 0)).BlockTriangular id := by
    intro i j hij
    change
      orthogonalCompleteSymmetricCoefficient n
          ((0 : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
        orthogonalCompleteSymmetricCoefficient n
          ((0 : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2) = 0
    have hji : j.val < i.val := hij
    have hfirst : (0 : ℤ) - (i.val : ℤ) + (j.val : ℤ) < 0 := by
      omega
    have hsecond :
        (0 : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2 < 0 := by
      omega
    rw [orthogonalCompleteSymmetricCoefficient_of_neg n hfirst,
      orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
    ring
  unfold orthogonalJacobiTrudiDimension
  rw [Matrix.det_of_upperTriangular hupper]
  apply Finset.prod_eq_one
  intro i _
  change
    orthogonalCompleteSymmetricCoefficient n
        ((0 : ℤ) - (i.val : ℤ) + (i.val : ℤ)) -
      orthogonalCompleteSymmetricCoefficient n
        ((0 : ℤ) - (i.val : ℤ) - (i.val : ℤ) - 2) = 1
  have hneg : (0 : ℤ) - (i.val : ℤ) - (i.val : ℤ) - 2 < 0 := by
    omega
  rw [orthogonalCompleteSymmetricCoefficient_of_neg n hneg]
  norm_num [orthogonalCompleteSymmetricCoefficient]

def middlePolynomials (n : ℝ) : ℕ → (Polynomial ℝ × Polynomial ℝ)
  | 0 =>
      (Polynomial.C (n - 1),
        Polynomial.C 2 * Polynomial.X +
          Polynomial.C ((n - 2) * (n - 1)))
  | j + 1 =>
      let q := (middlePolynomials n j).1
      let s := (middlePolynomials n j).2
      let a := Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
        2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)
      (a * q + Polynomial.C ((n - 1) / 2) * s,
        Polynomial.C ((n - 1) / 2) *
          (Polynomial.C 4 * Polynomial.X +
            Polynomial.C ((n - 2) ^ 2)) * q + a * s)

theorem middleProducts_sub_add (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).1 - (middleProducts n z j).2 =
        (2 * z + n - 2) *
          (middlePolynomials n j).1.eval (z * (z + n - 2)) ∧
      (middleProducts n z j).1 + (middleProducts n z j).2 =
        (middlePolynomials n j).2.eval (z * (z + n - 2)) := by
  induction j with
  | zero =>
      simp [middleProducts, middlePolynomials]
      constructor <;> ring
  | succ j ih =>
      simp only [middleProducts, middlePolynomials,
        Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      constructor
      · linear_combination
          (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) +
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.1 +
            (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) -
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.2
      · linear_combination
          (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) -
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.1 +
            (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) +
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.2

theorem middlePolynomials_natDegree (n : ℝ) (j : ℕ) :
    (middlePolynomials n j).1.natDegree ≤ j ∧
      (middlePolynomials n j).2.natDegree ≤ j + 1 := by
  induction j with
  | zero =>
      change (Polynomial.C (n - 1)).natDegree ≤ 0 ∧
        (Polynomial.C 2 * Polynomial.X +
          Polynomial.C ((n - 2) * (n - 1))).natDegree ≤ 1
      constructor
      · exact (Polynomial.natDegree_C (n - 1)).le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · exact (Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans
            (by rw [Polynomial.natDegree_X])
        · rw [Polynomial.natDegree_C]
          omega
  | succ j ih =>
      simp only [middlePolynomials]
      constructor
      · calc
          _ ≤ max
              ((Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)) *
                  (middlePolynomials n j).1).natDegree
              (Polynomial.C ((n - 1) / 2) *
                (middlePolynomials n j).2).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ j + 1 := by
            apply max_le
            · calc
                _ ≤ (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                  2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree +
                    (middlePolynomials n j).1.natDegree :=
                  Polynomial.natDegree_mul_le
                _ ≤ 1 + j := by
                  have ha : (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                      2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree ≤ 1 := by
                    exact (Polynomial.natDegree_add_le _ _).trans
                      (by simp)
                  omega
                _ = j + 1 := by omega
            · exact (Polynomial.natDegree_C_mul_le _ _).trans ih.2
      · calc
          _ ≤ max
              (Polynomial.C ((n - 1) / 2) *
                (Polynomial.C 4 * Polynomial.X +
                  Polynomial.C ((n - 2) ^ 2)) *
                (middlePolynomials n j).1).natDegree
              ((Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)) *
                (middlePolynomials n j).2).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ j + 1 + 1 := by
            apply max_le
            · calc
                _ ≤ (Polynomial.C ((n - 1) / 2) *
                  (Polynomial.C 4 * Polynomial.X +
                    Polynomial.C ((n - 2) ^ 2))).natDegree +
                    (middlePolynomials n j).1.natDegree :=
                  Polynomial.natDegree_mul_le
                _ ≤ 1 + j := by
                  have ha : (Polynomial.C ((n - 1) / 2) *
                      (Polynomial.C 4 * Polynomial.X +
                        Polynomial.C ((n - 2) ^ 2))).natDegree ≤ 1 := by
                    apply (Polynomial.natDegree_C_mul_le _ _).trans
                    exact (Polynomial.natDegree_add_le _ _).trans
                      (by simp)
                  omega
                _ ≤ j + 1 + 1 := by omega
            · calc
                _ ≤ (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                  2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree +
                    (middlePolynomials n j).2.natDegree :=
                  Polynomial.natDegree_mul_le
                _ ≤ 1 + (j + 1) := by
                  have ha : (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                      2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree ≤ 1 := by
                    exact (Polynomial.natDegree_add_le _ _).trans
                      (by simp)
                  omega
                _ = j + 1 + 1 := by omega

def orthogonalColumnPolynomial (n : ℝ) (r : ℕ)
    (j : Fin (r + 1)) : Polynomial ℝ :=
  commonInvariantPolynomial n r (r - j.val) *
    (middlePolynomials n j.val).1

theorem orthogonalColumnPolynomial_natDegree_le
    (n : ℝ) (r : ℕ) (j : Fin (r + 1)) :
    (orthogonalColumnPolynomial n r j).natDegree ≤ r := by
  unfold orthogonalColumnPolynomial
  apply commonInvariantPolynomial_mul_natDegree_le
  · omega
  · exact (middlePolynomials_natDegree n j.val).1

def shiftedSquare {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : ℝ :=
  ((lam i : ℝ) - (i.val : ℝ)) *
    (((lam i : ℝ) - (i.val : ℝ)) + (n : ℝ) - 2)

theorem eval_matrixOfPolynomials_fixedRank
    {r : ℕ} (v : Fin (r + 1) → ℝ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r) :
    Matrix.of (fun i j : Fin (r + 1) => (p j).eval (v i)) =
      Matrix.vandermonde v *
        Matrix.of (fun i j : Fin (r + 1) => (p j).coeff i.val) := by
  classical
  ext i j
  simp_rw [Matrix.mul_apply, Polynomial.eval, Matrix.of_apply,
    Polynomial.eval₂_eq_sum]
  simp only [Matrix.vandermonde]
  have hsupp : (p j).support ⊆ Finset.range (r + 1) :=
    Polynomial.supp_subset_range
      (Nat.lt_of_le_of_lt (hdegree j) (Nat.lt_succ_self r))
  rw [Polynomial.sum_eq_of_subset _ (fun k => zero_mul ((v i) ^ k)) hsupp,
    ← Fin.sum_univ_eq_sum_range]
  congr
  ext k
  rw [mul_comm, Matrix.of_apply, RingHom.id_apply]

theorem det_shiftedSquare_evaluation_div_zero_of_degree_le
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r)
    (hzero : Matrix.det (fun i j : Fin (r + 1) =>
      (p j).eval
        (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) ≠ 0) :
    Matrix.det (fun i j : Fin (r + 1) =>
        (p j).eval (shiftedSquare n lam i)) /
      Matrix.det (fun i j : Fin (r + 1) =>
        (p j).eval
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
        Weyl.pairFactor n lam i j := by
  classical
  let C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of (fun i j : Fin (r + 1) => (p j).coeff i.val)
  have heval (v : Fin (r + 1) → ℝ) :
      Matrix.det (fun i j : Fin (r + 1) => (p j).eval (v i)) =
        (Matrix.vandermonde v).det * C.det := by
    change
      (Matrix.of (fun i j : Fin (r + 1) => (p j).eval (v i))).det = _
    rw [eval_matrixOfPolynomials_fixedRank v p hdegree,
      Matrix.det_mul]
  have hC : C.det ≠ 0 := by
    intro h
    apply hzero
    rw [heval, h, mul_zero]
  rw [heval, heval, mul_div_mul_right _ _ hC,
    Matrix.det_vandermonde, Matrix.det_vandermonde,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hpair := shifted_square_pair_ratio_eq_pairFactor hn lam hij
  change
    (shiftedSquare n lam j - shiftedSquare n lam i) /
      (shiftedSquare n (fun _ : Fin (r + 1) => 0) j -
        shiftedSquare n (fun _ : Fin (r + 1) => 0) i) = _
  have hflip :
      (shiftedSquare n lam j - shiftedSquare n lam i) /
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) j -
            shiftedSquare n (fun _ : Fin (r + 1) => 0) i) =
        (shiftedSquare n lam i - shiftedSquare n lam j) /
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) i -
            shiftedSquare n (fun _ : Fin (r + 1) => 0) j) := by
    rw [show shiftedSquare n lam j - shiftedSquare n lam i =
      -(shiftedSquare n lam i - shiftedSquare n lam j) by ring]
    rw [show shiftedSquare n (fun _ : Fin (r + 1) => 0) j -
        shiftedSquare n (fun _ : Fin (r + 1) => 0) i =
      -(shiftedSquare n (fun _ : Fin (r + 1) => 0) i -
        shiftedSquare n (fun _ : Fin (r + 1) => 0) j) by ring]
    exact neg_div_neg_eq _ _
  rw [hflip]
  simpa [shiftedSquare] using hpair

theorem det_rowScaled_polynomial_evaluation
    {r : ℕ} (scale T : Fin (r + 1) → ℝ)
    (p : Fin (r + 1) → Polynomial ℝ) :
    Matrix.det (fun i j : Fin (r + 1) =>
        scale i * (p j).eval (T i)) =
      (∏ i : Fin (r + 1), scale i) *
        Matrix.det (fun i j : Fin (r + 1) => (p j).eval (T i)) := by
  change
    (Matrix.of (fun i j : Fin (r + 1) =>
      scale i * (p j).eval (T i))).det = _
  exact Matrix.det_mul_column scale
    (Matrix.of (fun i j : Fin (r + 1) => (p j).eval (T i)))

theorem polynomial_evaluation_det_ne_zero_of_rowScaled
    {r : ℕ} (scale T : Fin (r + 1) → ℝ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdet : Matrix.det (fun i j : Fin (r + 1) =>
      scale i * (p j).eval (T i)) ≠ 0) :
    Matrix.det (fun i j : Fin (r + 1) => (p j).eval (T i)) ≠ 0 := by
  intro hzero
  apply hdet
  rw [det_rowScaled_polynomial_evaluation, hzero, mul_zero]

theorem det_rowScaled_shiftedSquare_evaluation_eq
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r)
    (scale scaleZero : Fin (r + 1) → ℝ)
    (hscaleZero : ∀ i, scaleZero i ≠ 0)
    (hzero : Matrix.det (fun i j : Fin (r + 1) =>
      scaleZero i *
        (p j).eval
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) = 1) :
    Matrix.det (fun i j : Fin (r + 1) =>
        scale i * (p j).eval (shiftedSquare n lam i)) =
      ((∏ i : Fin (r + 1), scale i) /
        (∏ i : Fin (r + 1), scaleZero i)) *
        ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
          Weyl.pairFactor n lam i j := by
  classical
  let T : Fin (r + 1) → ℝ := shiftedSquare n lam
  let U : Fin (r + 1) → ℝ :=
    shiftedSquare n (fun _ : Fin (r + 1) => 0)
  let D : ℝ := Matrix.det (fun i j : Fin (r + 1) => (p j).eval (T i))
  let E : ℝ := Matrix.det (fun i j : Fin (r + 1) => (p j).eval (U i))
  let P : ℝ := ∏ i : Fin (r + 1), scale i
  let Q : ℝ := ∏ i : Fin (r + 1), scaleZero i
  let R : ℝ :=
    ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
      Weyl.pairFactor n lam i j
  have hscaled :
      Matrix.det (fun i j : Fin (r + 1) =>
        scaleZero i * (p j).eval (U i)) ≠ 0 := by
    have hscaled_eq :
        Matrix.det (fun i j : Fin (r + 1) =>
          scaleZero i * (p j).eval (U i)) = 1 := by
      simpa [U] using hzero
    rw [hscaled_eq]
    norm_num
  have hE : E ≠ 0 :=
    polynomial_evaluation_det_ne_zero_of_rowScaled
      scaleZero U p hscaled
  have hQ : Q ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hscaleZero i
  have hQE : Q * E = 1 := by
    simpa [Q, E, U] using
      (det_rowScaled_polynomial_evaluation scaleZero U p).symm.trans
        hzero
  have hDE : D / E = R := by
    exact det_shiftedSquare_evaluation_div_zero_of_degree_le
      hn lam p hdegree hE
  have hD : D = R * E := (div_eq_iff hE).mp hDE
  rw [det_rowScaled_polynomial_evaluation]
  change P * D = (P / Q) * R
  rw [hD]
  calc
    P * (R * E) = (P * R) / Q := by
      apply (eq_div_iff hQ).2
      calc
        P * (R * E) * Q = P * R * (Q * E) := by ring
        _ = P * R := by rw [hQE, mul_one]
    _ = (P / Q) * R := by ring

theorem pairProduct_Ioi_eq_conditional
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
      Weyl.pairFactor n lam i j) =
      ∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        if i < j then Weyl.pairFactor n lam i j else 1 := by
  classical
  apply Finset.prod_congr rfl
  intro i _
  have hfilter :
      (Finset.univ : Finset (Fin (r + 1))).filter (fun j => i < j) =
        Finset.Ioi i := by
    ext j
    simp
  rw [← hfilter, Finset.prod_filter]

theorem rowRatio_mul_pairProduct_eq_weyl_dimension
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (scale scaleZero : Fin (r + 1) → ℝ)
    (hrow : ∀ i, scale i / scaleZero i = Weyl.rowFactor n lam i) :
    ((∏ i : Fin (r + 1), scale i) /
      (∏ i : Fin (r + 1), scaleZero i)) *
      (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
        Weyl.pairFactor n lam i j) =
      Weyl.dimension n lam := by
  classical
  rw [← Finset.prod_div_distrib]
  simp_rw [hrow]
  rw [pairProduct_Ioi_eq_conditional]
  rfl

theorem orthogonalRowScale_zero_ne_zero
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (i : Fin (r + 1)) :
    orthogonalRowScale n (fun _ : Fin (r + 1) => 0) i ≠ 0 := by
  have hnpos : 0 < n := by omega
  have hbin :
      0 < (((n + Weyl.rowTail i - 1).choose
        (Weyl.rowTail i) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos
      (show Weyl.rowTail i ≤ n + Weyl.rowTail i - 1 by omega)
  have hlinear :
      0 < (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ) :=
    Weyl.linearDenominator_pos hn i
  have hrising :
      0 < risingFactorProduct (Weyl.tailLength n r i)
        (2 * r + 2) :=
    risingFactorProduct_pos _ _
  unfold orthogonalRowScale
  simp only [orthogonalCompleteSymmetricCoefficient_nat,
    Nat.cast_zero, zero_add, add_zero, mul_zero]
  exact (div_pos (mul_pos hbin hlinear) hrising).ne'

theorem orthogonalJacobiTrudiDimension_eq_weyl_of_row_evaluation
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r)
    (hentry : ∀ i j : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam i j : ℤ) : ℝ) =
        orthogonalRowScale n lam i *
          (p j).eval (shiftedSquare n lam i))
    (hentryZero : ∀ i j : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n
        (fun _ : Fin (r + 1) => 0) i j : ℤ) : ℝ) =
        orthogonalRowScale n (fun _ : Fin (r + 1) => 0) i *
          (p j).eval
            (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) :
    (orthogonalJacobiTrudiDimension n lam : ℝ) =
      Weyl.dimension n lam := by
  classical
  let zeroWeight : Fin (r + 1) → ℕ := fun _ => 0
  have hdet (mu : Fin (r + 1) → ℕ)
      (hmu : ∀ i j : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n mu i j : ℤ) : ℝ) =
          orthogonalRowScale n mu i *
            (p j).eval (shiftedSquare n mu i)) :
      (orthogonalJacobiTrudiDimension n mu : ℝ) =
        Matrix.det (fun i j : Fin (r + 1) =>
          orthogonalRowScale n mu i *
            (p j).eval (shiftedSquare n mu i)) := by
    unfold orthogonalJacobiTrudiDimension
    rw [Int.cast_det]
    congr 1
    funext i j
    exact hmu i j
  have hzero : Matrix.det (fun i j : Fin (r + 1) =>
      orthogonalRowScale n zeroWeight i *
        (p j).eval (shiftedSquare n zeroWeight i)) = 1 := by
    calc
      _ = (orthogonalJacobiTrudiDimension n zeroWeight : ℝ) :=
        (hdet zeroWeight (by simpa [zeroWeight] using hentryZero)).symm
      _ = 1 := by rw [orthogonalJacobiTrudiDimension_zero]; norm_num
  calc
    (orthogonalJacobiTrudiDimension n lam : ℝ) =
        Matrix.det (fun i j : Fin (r + 1) =>
          orthogonalRowScale n lam i *
            (p j).eval (shiftedSquare n lam i)) :=
      hdet lam hentry
    _ = ((∏ i : Fin (r + 1), orthogonalRowScale n lam i) /
          (∏ i : Fin (r + 1), orthogonalRowScale n zeroWeight i)) *
          ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
            Weyl.pairFactor n lam i j :=
      det_rowScaled_shiftedSquare_evaluation_eq hn lam p hdegree
        (orthogonalRowScale n lam) (orthogonalRowScale n zeroWeight)
        (by intro i; exact orthogonalRowScale_zero_ne_zero hn i)
        (by simpa [zeroWeight] using hzero)
    _ = Weyl.dimension n lam :=
      rowRatio_mul_pairProduct_eq_weyl_dimension lam
        (orthogonalRowScale n lam)
        (orthogonalRowScale n zeroWeight)
        (fun i => by
          simpa [zeroWeight] using
            orthogonalRowScale_div_zero_eq_rowFactor hn lam i)

theorem orthogonalJacobiTrudiMatrix_reflected_commonDenominator_real
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    (∏ q ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
          (q : ℝ))) *
        (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      (orthogonalCompleteSymmetricCoefficient n
          ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
        ((∏ q ∈ Finset.range (r - j.val),
            ((lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - (q : ℝ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r - j.val)),
            ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) +
              (r : ℝ) - 1 - ((r - j.val + q : ℕ) : ℝ))) -
         (∏ q ∈ Finset.range (r + j.val + 2),
            ((lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - (q : ℝ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r + j.val + 2)),
            ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) +
              (r : ℝ) - 1 - ((r + j.val + 2 + q : ℕ) : ℝ)))) := by
  let z : ℤ := (lam i : ℤ) - (i.val : ℤ)
  have hj : j.val ≤ r := by have := j.isLt; omega
  have hanchor :
      z + (r : ℤ) = ((lam i + Weyl.rowTail i : ℕ) : ℤ) := by
    dsimp [z]
    unfold Weyl.rowTail
    have hi := i.isLt
    omega
  have hentry :
      orthogonalCompleteSymmetricCoefficient n (z + (j.val : ℤ)) -
          orthogonalCompleteSymmetricCoefficient n
            (z - (j.val : ℤ) - 2) =
        orthogonalJacobiTrudiMatrix n lam i j := by
    simp [orthogonalJacobiTrudiMatrix, z]
  have h := orthogonalCompleteSymmetricCoefficient_reflected_commonDenominator
    (show 0 < n by omega) z r j.val hj
  have hreal :
      (∏ q ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (z : ℝ) + (r : ℝ) - 1 - (q : ℝ))) *
          ((orthogonalCompleteSymmetricCoefficient n (z + (j.val : ℤ)) -
            orthogonalCompleteSymmetricCoefficient n
              (z - (j.val : ℤ) - 2) : ℤ) : ℝ) =
        (orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) : ℝ) *
          ((∏ q ∈ Finset.range (r - j.val),
              ((z : ℝ) + (r : ℝ) - (q : ℝ))) *
            (∏ q ∈ Finset.range (2 * r + 2 - (r - j.val)),
              ((n : ℝ) + (z : ℝ) + (r : ℝ) - 1 -
                ((r - j.val + q : ℕ) : ℝ))) -
           (∏ q ∈ Finset.range (r + j.val + 2),
              ((z : ℝ) + (r : ℝ) - (q : ℝ))) *
            (∏ q ∈ Finset.range (2 * r + 2 - (r + j.val + 2)),
              ((n : ℝ) + (z : ℝ) + (r : ℝ) - 1 -
                ((r + j.val + 2 + q : ℕ) : ℝ)))) := by
    exact_mod_cast h
  rw [hanchor, hentry] at hreal
  have hz : (z : ℝ) = (lam i : ℝ) - (i.val : ℝ) := by
    dsimp [z]
    push_cast
    rfl
  rw [hz] at hreal
  simpa only [sub_eq_add_neg, add_assoc] using hreal

theorem orthogonalJacobiTrudiMatrix_entry_of_factored_transport
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1))
    (hfact :
      (∏ a ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
          (a : ℝ))) *
        (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      (orthogonalCompleteSymmetricCoefficient n
          ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
        (2 * (lam i : ℝ) + (n : ℝ) -
          2 * ((i.val + 1 : ℕ) : ℝ)) *
        (commonInvariantPolynomial (n : ℝ) r (r - j.val) *
          (middlePolynomials (n : ℝ) j.val).1).eval
            (shiftedSquare n lam i)) :
    (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      orthogonalRowScale n lam i *
        (commonInvariantPolynomial (n : ℝ) r (r - j.val) *
          (middlePolynomials (n : ℝ) j.val).1).eval
            (shiftedSquare n lam i) := by
  rw [descendingRowFactors_eq_risingFactorProduct hn lam i] at hfact
  have hD :
      risingFactorProduct (Weyl.tailLength n r i + lam i)
        (2 * r + 2) ≠ 0 :=
    (risingFactorProduct_pos _ _).ne'
  unfold orthogonalRowScale
  field_simp [hD]
  nlinarith [hfact]

def orthogonalReflectedBracket (n z : ℝ) (r j : ℕ) : ℝ :=
  ((∏ q ∈ Finset.range (r - j),
      (z + (r : ℝ) - (q : ℝ))) *
    (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
      (n + z + (r : ℝ) - 1 - ((r - j + q : ℕ) : ℝ))) -
   (∏ q ∈ Finset.range (r + j + 2),
      (z + (r : ℝ) - (q : ℝ))) *
    (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
      (n + z + (r : ℝ) - 1 - ((r + j + 2 + q : ℕ) : ℝ))))

theorem orthogonalReflectedBracket_eq_commonPolynomial
    (n z : ℝ) (r j : ℕ) (hj : j ≤ r) :
    orthogonalReflectedBracket n z r j =
      (commonInvariantPolynomial n r (r - j)).eval
        (z * (z + n - 2)) *
      ((middleProducts n z j).1 - (middleProducts n z j).2) := by
  exact orthogonal_reflected_prefix_suffix_eq_invariant_middle n z r j hj

theorem orthogonalJacobiTrudiMatrix_entry_of_real_transport
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1))
    (htransport :
      (∏ a ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
          (a : ℝ))) *
        (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      (orthogonalCompleteSymmetricCoefficient n
          ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
        orthogonalReflectedBracket (n : ℝ)
          ((lam i : ℝ) - (i.val : ℝ)) r j.val) :
    (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      orthogonalRowScale n lam i *
        (commonInvariantPolynomial (n : ℝ) r (r - j.val) *
          (middlePolynomials (n : ℝ) j.val).1).eval
            (shiftedSquare n lam i) := by
  apply orthogonalJacobiTrudiMatrix_entry_of_factored_transport hn lam i j
  rw [orthogonalReflectedBracket_eq_commonPolynomial
    (n : ℝ) ((lam i : ℝ) - (i.val : ℝ)) r j.val
    (show j.val ≤ r by omega)] at htransport
  rw [(middleProducts_sub_add
    (n : ℝ) ((lam i : ℝ) - (i.val : ℝ)) j.val).1] at htransport
  have hz :
      ((lam i : ℝ) - (i.val : ℝ)) *
        (((lam i : ℝ) - (i.val : ℝ)) + (n : ℝ) - 2) =
      shiftedSquare n lam i := rfl
  rw [hz] at htransport
  rw [Polynomial.eval_mul]
  convert htransport using 1 <;> push_cast <;> ring

theorem orthogonalJacobiTrudiMatrix_entry_eq_rowScale_columnPolynomial
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      orthogonalRowScale n lam i *
        (orthogonalColumnPolynomial (n : ℝ) r j).eval
          (shiftedSquare n lam i) := by
  unfold orthogonalColumnPolynomial
  apply orthogonalJacobiTrudiMatrix_entry_of_real_transport hn lam i j
  have h := orthogonalJacobiTrudiMatrix_reflected_commonDenominator_real
    hn lam i j
  simpa only [orthogonalReflectedBracket, sub_eq_add_neg, add_assoc] using h

theorem orthogonalJacobiTrudiDimension_eq_weyl
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) :
    (orthogonalJacobiTrudiDimension n lam : ℝ) =
      Weyl.dimension n lam := by
  apply orthogonalJacobiTrudiDimension_eq_weyl_of_row_evaluation
    hn lam (orthogonalColumnPolynomial (n : ℝ) r)
  · intro j
    exact orthogonalColumnPolynomial_natDegree_le (n : ℝ) r j
  · intro i j
    exact orthogonalJacobiTrudiMatrix_entry_eq_rowScale_columnPolynomial
      hn lam i j
  · intro i j
    exact orthogonalJacobiTrudiMatrix_entry_eq_rowScale_columnPolynomial
      hn (fun _ : Fin (r + 1) => 0) i j

end HigherWeylAllRankJacobiTrudiWeylEvaluation

end

noncomputable section

set_option autoImplicit false

namespace HigherWeylAllRankAlternatingCharacter

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylGramOrthogonalJacobiTrudi
open MetricCodes.Spherical.HigherWeylAllRankJacobiTrudiWeylEvaluation

theorem weyl_dimension_eq_alternatingGramKoszulCoefficient
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) :
    Weyl.dimension n lam =
      (alternatingGramKoszulCoefficient n lam : ℝ) := by
  calc
    Weyl.dimension n lam =
        (orthogonalJacobiTrudiDimension n lam : ℝ) :=
      (orthogonalJacobiTrudiDimension_eq_weyl hn lam).symm
    _ = (alternatingGramKoszulCoefficient n lam : ℝ) := by
      rw [alternatingGramKoszulCoefficient_eq_orthogonalJacobiTrudiDimension]

#print axioms weyl_dimension_eq_alternatingGramKoszulCoefficient

end HigherWeylAllRankAlternatingCharacter

end

end Spherical
end MetricCodes

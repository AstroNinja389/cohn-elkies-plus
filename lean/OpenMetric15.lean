/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 84451–92976.
-/
import OpenMetric14

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical
namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylAllRankAlternatingCharacter
open MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

theorem weyl_dimension_eq_finrank_harmonicYoung_of_rootExact
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (d : ∀ k,
      RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
        RootJointHarmonicChain n lam k)
    (hexact : ∀ k, k < Fintype.card (PositiveRoot r) →
      LinearMap.range (d (k + 1)) = LinearMap.ker (d k))
    (hzero :
      Module.finrank ℝ
          (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) +
        Module.finrank ℝ (LinearMap.range (d 0)) =
          Module.finrank ℝ (RootJointHarmonicChain n lam 0)) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) := by
  have hbgg :
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℤ) =
        alternatingJointHarmonicWeightDimension n lam := by
    calc
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℤ) =
          rootExteriorEulerCharacteristic n lam :=
        finrank_harmonicYoung_eq_rootExteriorEulerCharacteristic_of_rootExact
          lam d hexact hzero
      _ = rootFamilyEulerCharacteristic n lam :=
        rootExteriorEulerCharacteristic_eq_rootFamilyEulerCharacteristic lam
      _ = alternatingJointHarmonicWeightDimension n lam :=
        rootFamilyEulerCharacteristic_eq_alternatingJointHarmonicWeightDimension lam
  have hgram : alternatingJointHarmonicWeightDimension n lam =
      alternatingGramKoszulCoefficient n lam :=
    alternatingJointHarmonicWeightDimension_eq_alternatingGramKoszul_of_stable
      (by omega) lam
  calc
    Weyl.dimension n lam =
        (alternatingGramKoszulCoefficient n lam : ℝ) :=
      weyl_dimension_eq_alternatingGramKoszulCoefficient hn lam
    _ = (alternatingJointHarmonicWeightDimension n lam : ℝ) := by
      rw [hgram]
    _ = (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) := by
      exact_mod_cast hbgg.symm

theorem weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExact
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hexact : ∀ k, k < Fintype.card (PositiveRoot r) →
      LinearMap.range
          (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
        LinearMap.ker
          (weightedChevalleyEilenbergDifferential n lam k))
    (hzero :
      Module.finrank ℝ
          (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) +
        Module.finrank ℝ
          (LinearMap.range
            (weightedChevalleyEilenbergDifferential n lam 0)) =
          Module.finrank ℝ (RootJointHarmonicChain n lam 0)) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) :=
  weyl_dimension_eq_finrank_harmonicYoung_of_rootExact hn lam
    (weightedChevalleyEilenbergDifferential n lam) hexact hzero

theorem weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExactness
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hexact : ∀ k, k < Fintype.card (PositiveRoot r) →
      LinearMap.range
          (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
        LinearMap.ker
          (weightedChevalleyEilenbergDifferential n lam k)) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) :=
  weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExact hn lam hexact
    (rootDegreeZeroPositiveCochain_finrank_ker_add_finrank_ce_range lam)

end

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionDifferential_apply_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (T : AdmissibleRootWedge lam k) :
    (((weightedExteriorActionDifferential n lam k p T).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r,
          if hα : α ∈ T.val.val then 0
          else if hadm : ∀ i,
              0 ≤ signedRootWeight lam (insert α T.val.val) i then
            realExteriorRootSign (insert α T.val.val) α •
              polarization r n (positiveRootSecond α) (positiveRootFirst α)
                (((p (rootAdmissibleInsert lam T α hα hadm)).val :
                  youngMultihomogeneousSubmodule n
                    (rootWedgeWeight lam
                      (rootAdmissibleInsert lam T α hα hadm))) :
                  PolynomialSpace r n)
          else 0 := by
  classical
  rw [weightedExteriorActionDifferential_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα hadm
  · simp
  · simp only [Submodule.coe_smul]
    rw [weightedExteriorRootEdge_coe]
  · simp

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex

def positiveRootUpperOperator {r : ℕ} (n : ℕ) (α : PositiveRoot r) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  polarization r n (positiveRootFirst α) (positiveRootSecond α)

@[simp] theorem positiveRootUpperOperator_apply {r n : ℕ}
    (α : PositiveRoot r) (p : PolynomialSpace r n) :
    positiveRootUpperOperator n α p =
      polarization r n (positiveRootFirst α) (positiveRootSecond α) p := rfl

theorem positiveRootUpper_lower_commutator_apply {r n : ℕ}
    (α β : PositiveRoot r) (p : PolynomialSpace r n) :
    positiveRootUpperOperator n α (positiveRootOperator n β p) -
        positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (if positiveRootSecond α = positiveRootSecond β then
        polarization r n (positiveRootFirst α) (positiveRootFirst β) p
      else 0) -
        (if positiveRootFirst β = positiveRootFirst α then
          polarization r n (positiveRootSecond β) (positiveRootSecond α) p
        else 0) := by
  have h := polarization_polarization_commutator
    (positiveRootFirst α) (positiveRootSecond α)
    (positiveRootSecond β) (positiveRootFirst β) p
  change
    polarization r n (positiveRootFirst α) (positiveRootSecond α)
        (polarization r n (positiveRootSecond β) (positiveRootFirst β) p) -
      polarization r n (positiveRootSecond β) (positiveRootFirst β)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α) p) = _
  rw [h]
  abel

theorem positiveRootUpper_lower_commutator {r n : ℕ}
    (α β : PositiveRoot r) :
    (positiveRootUpperOperator n α).comp (positiveRootOperator n β) -
        (positiveRootOperator n β).comp (positiveRootUpperOperator n α) =
      (if positiveRootSecond α = positiveRootSecond β then
        polarization r n (positiveRootFirst α) (positiveRootFirst β)
      else 0) -
        (if positiveRootFirst β = positiveRootFirst α then
          polarization r n (positiveRootSecond β) (positiveRootSecond α)
      else 0) := by
  classical
  apply LinearMap.ext
  intro p
  by_cases hsecond : positiveRootSecond α = positiveRootSecond β
  · by_cases hfirst : positiveRootFirst β = positiveRootFirst α
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p
  · by_cases hfirst : positiveRootFirst β = positiveRootFirst α
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem positiveRoot_sum_sub_smul {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (f g : PositiveRoot r → ℝ) (v : PositiveRoot r → V) :
    (∑ γ : PositiveRoot r, (f γ - g γ) • v γ) =
      (∑ γ : PositiveRoot r, f γ • v γ) -
        (∑ γ : PositiveRoot r, g γ • v γ) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  exact sub_smul (f γ) (g γ) (v γ)

theorem rootStructureConstant_upper_cross {r : ℕ}
    (α β γ : PositiveRoot r) :
    rootStructureConstant β γ α =
      (if positiveRootSecond α = positiveRootSecond β ∧
          γ.val = (positiveRootFirst α, positiveRootFirst β)
        then (1 : ℝ) else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          γ.val = (positiveRootSecond β, positiveRootSecond α)
        then (1 : ℝ) else 0) := by
  unfold rootStructureConstant positiveRootFirst positiveRootSecond
  have hfirst :
      (β.val.1 = γ.val.2 ∧ α.val = (γ.val.1, β.val.2)) ↔
        (α.val.2 = β.val.2 ∧ γ.val = (α.val.1, β.val.1)) := by
    simp only [Prod.ext_iff]
    aesop
  have hsecond :
      (γ.val.1 = β.val.2 ∧ α.val = (β.val.1, γ.val.2)) ↔
        (α.val.1 = β.val.1 ∧ γ.val = (β.val.2, α.val.2)) := by
    simp only [Prod.ext_iff]
    aesop
  simp only [hfirst, hsecond]

theorem rootStructureConstant_lower_cross {r : ℕ}
    (α β γ : PositiveRoot r) :
    rootStructureConstant α γ β =
      (if positiveRootSecond α = positiveRootSecond β ∧
          γ.val = (positiveRootFirst β, positiveRootFirst α)
        then (1 : ℝ) else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          γ.val = (positiveRootSecond α, positiveRootSecond β)
        then (1 : ℝ) else 0) := by
  unfold rootStructureConstant positiveRootFirst positiveRootSecond
  have hfirst :
      (α.val.1 = γ.val.2 ∧ β.val = (γ.val.1, α.val.2)) ↔
        (α.val.2 = β.val.2 ∧ γ.val = (β.val.1, α.val.1)) := by
    simp only [Prod.ext_iff]
    aesop
  have hsecond :
      (γ.val.1 = α.val.2 ∧ β.val = (α.val.1, γ.val.2)) ↔
        (α.val.1 = β.val.1 ∧ γ.val = (α.val.2, β.val.2)) := by
    simp only [Prod.ext_iff]
    aesop
  simp only [hfirst, hsecond]

theorem sum_positiveRootUpperOperator_eq_polarization_of_pair
    {r n : ℕ} (i j : Fin (r + 1)) :
    (∑ γ : PositiveRoot r,
      (if γ.val = (i, j) then (1 : ℝ) else 0) •
        positiveRootUpperOperator n γ) =
      if i < j then polarization r n i j else 0 := by
  classical
  by_cases hij : i < j
  · let γ₀ : PositiveRoot r := ⟨(i, j), hij⟩
    have hγ : ∀ γ : PositiveRoot r,
        γ.val = (i, j) ↔ γ = γ₀ := by
      intro γ
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · intro h
        subst γ
        rfl
    simp_rw [hγ]
    simp [hij, γ₀, positiveRootUpperOperator,
      positiveRootFirst, positiveRootSecond]
  · have hγ : ∀ γ : PositiveRoot r, γ.val ≠ (i, j) := by
      intro γ heq
      apply hij
      simpa [heq] using γ.property
    simp [hij, hγ]

theorem sum_positiveRootOperator_eq_polarization_of_pair
    {r n : ℕ} (i j : Fin (r + 1)) :
    (∑ γ : PositiveRoot r,
      (if γ.val = (i, j) then (1 : ℝ) else 0) •
        positiveRootOperator n γ) =
      if i < j then polarization r n j i else 0 := by
  classical
  by_cases hij : i < j
  · let γ₀ : PositiveRoot r := ⟨(i, j), hij⟩
    have hγ : ∀ γ : PositiveRoot r,
        γ.val = (i, j) ↔ γ = γ₀ := by
      intro γ
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · intro h
        subst γ
        rfl
    simp_rw [hγ]
    simp [hij, γ₀, positiveRootOperator]
  · have hγ : ∀ γ : PositiveRoot r, γ.val ≠ (i, j) := by
      intro γ heq
      apply hij
      simpa [heq] using γ.property
    simp [hij, hγ]

theorem rootStructureConstant_upper_cross_sum {r n : ℕ}
    (α β : PositiveRoot r) :
    (∑ γ : PositiveRoot r,
      rootStructureConstant β γ α • positiveRootUpperOperator n γ) =
      (if positiveRootSecond α = positiveRootSecond β ∧
          positiveRootFirst α < positiveRootFirst β then
        polarization r n (positiveRootFirst α) (positiveRootFirst β)
      else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          positiveRootSecond β < positiveRootSecond α then
        polarization r n (positiveRootSecond β) (positiveRootSecond α)
      else 0) := by
  classical
  simp_rw [rootStructureConstant_upper_cross]
  rw [positiveRoot_sum_sub_smul
    (fun γ : PositiveRoot r =>
      if positiveRootSecond α = positiveRootSecond β ∧
        γ.val = (positiveRootFirst α, positiveRootFirst β)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r =>
      if positiveRootFirst α = positiveRootFirst β ∧
        γ.val = (positiveRootSecond β, positiveRootSecond α)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r => positiveRootUpperOperator n γ)]
  congr 1
  · by_cases h : positiveRootSecond α = positiveRootSecond β
    · simp only [h, true_and]
      rw [sum_positiveRootUpperOperator_eq_polarization_of_pair]
    · simp [h]
  · by_cases h : positiveRootFirst α = positiveRootFirst β
    · simp only [h, true_and]
      rw [sum_positiveRootUpperOperator_eq_polarization_of_pair]
    · simp [h]

theorem rootStructureConstant_lower_cross_sum {r n : ℕ}
    (α β : PositiveRoot r) :
    (∑ γ : PositiveRoot r,
      rootStructureConstant α γ β • positiveRootOperator n γ) =
      (if positiveRootSecond α = positiveRootSecond β ∧
          positiveRootFirst β < positiveRootFirst α then
        polarization r n (positiveRootFirst α) (positiveRootFirst β)
      else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          positiveRootSecond α < positiveRootSecond β then
        polarization r n (positiveRootSecond β) (positiveRootSecond α)
      else 0) := by
  classical
  simp_rw [rootStructureConstant_lower_cross]
  rw [positiveRoot_sum_sub_smul
    (fun γ : PositiveRoot r =>
      if positiveRootSecond α = positiveRootSecond β ∧
        γ.val = (positiveRootFirst β, positiveRootFirst α)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r =>
      if positiveRootFirst α = positiveRootFirst β ∧
        γ.val = (positiveRootSecond α, positiveRootSecond β)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r => positiveRootOperator n γ)]
  congr 1
  · by_cases h : positiveRootSecond α = positiveRootSecond β
    · simp only [h, true_and]
      rw [sum_positiveRootOperator_eq_polarization_of_pair]
    · simp [h]
  · by_cases h : positiveRootFirst α = positiveRootFirst β
    · simp only [h, true_and]
      rw [sum_positiveRootOperator_eq_polarization_of_pair]
    · simp [h]

def positiveRootCartanOperator {r : ℕ} (n : ℕ) (α : PositiveRoot r) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  polarization r n (positiveRootFirst α) (positiveRootFirst α) -
    polarization r n (positiveRootSecond α) (positiveRootSecond α)

theorem positiveRootUpper_lower_commutator_eq_cartan_add_bracket
    {r n : ℕ} (α β : PositiveRoot r) :
    (positiveRootUpperOperator n α).comp (positiveRootOperator n β) -
        (positiveRootOperator n β).comp (positiveRootUpperOperator n α) =
      (if α = β then positiveRootCartanOperator n α else 0) +
        (∑ γ : PositiveRoot r,
          rootStructureConstant β γ α • positiveRootUpperOperator n γ) +
        (∑ γ : PositiveRoot r,
          rootStructureConstant α γ β • positiveRootOperator n γ) := by
  rw [positiveRootUpper_lower_commutator,
    rootStructureConstant_upper_cross_sum,
    rootStructureConstant_lower_cross_sum]
  by_cases hsecond : positiveRootSecond α = positiveRootSecond β
  · by_cases hfirst : positiveRootFirst α = positiveRootFirst β
    · have heq : α = β := by
        apply Subtype.ext
        apply Prod.ext
        · exact hfirst
        · exact hsecond
      subst β
      simp [positiveRootCartanOperator]
    · have hne : α ≠ β := by
        intro h
        exact hfirst (congrArg positiveRootFirst h)
      rcases lt_or_gt_of_ne hfirst with hlt | hgt
      · simp [hsecond, hfirst, hne, hlt, hlt.not_gt,
          (ne_of_lt hlt).symm]
      · simp [hsecond, hfirst, hne, hgt, hgt.not_gt,
          ne_of_lt hgt]
  · by_cases hfirst : positiveRootFirst α = positiveRootFirst β
    · have hne : α ≠ β := by
        intro h
        exact hsecond (congrArg positiveRootSecond h)
      rcases lt_or_gt_of_ne hsecond with hlt | hgt
      · simp [hsecond, hfirst, hne, hlt, hlt.not_gt,
          (ne_of_lt hlt).symm]
      · simp [hsecond, hfirst, hne, hgt, hgt.not_gt,
          ne_of_lt hgt]
    · have hne : α ≠ β := by
        intro h
        exact hfirst (congrArg positiveRootFirst h)
      simp [hsecond, hfirst, Ne.symm hfirst, hne]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootAdmissibleSwap {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    AdmissibleRootWedge lam k := by
  refine ⟨⟨insert β (S.val.val.erase α), ?_⟩, hadm⟩
  have hβ' : β ∉ S.val.val.erase α := by
    intro h
    exact hβ (Finset.mem_of_mem_erase h)
  have hk : 0 < k := by
    rw [← S.val.property]
    exact Finset.card_pos.mpr ⟨α, hα⟩
  simp [hβ', Finset.card_erase_of_mem hα, S.val.property,
    Nat.sub_add_cancel hk]

theorem signedRootWeight_admissibleSwap {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (i : Fin (r + 1)) :
    signedRootWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm).val.val i =
      signedRootWeight lam S.val.val i - rootCharge α i +
        rootCharge β i := by
  change signedRootWeight lam (insert β (S.val.val.erase α)) i = _
  rw [signedRootWeight_insert lam (S.val.val.erase α) β
    (fun h => hβ (Finset.mem_of_mem_erase h)) i,
    signedRootWeight_erase lam S.val.val α hα i]

theorem rootAdmissibleSwap_upper_charge {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0)
    (i : Fin (r + 1)) :
    (rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm) i : ℤ) +
      rootCharge γ i =
      (rootWedgeWeight lam S i : ℤ) := by
  rw [rootWedgeWeight_cast, rootWedgeWeight_cast,
    signedRootWeight_admissibleSwap]
  have hcharge :=
    rootCharge_eq_add_of_structureConstant_ne_zero β γ α hstructure i
  omega

theorem rootAdmissibleSwap_lower_charge {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0)
    (i : Fin (r + 1)) :
    (rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm) i : ℤ) -
      rootCharge γ i =
      (rootWedgeWeight lam S i : ℤ) := by
  rw [rootWedgeWeight_cast, rootWedgeWeight_cast,
    signedRootWeight_admissibleSwap]
  have hcharge :=
    rootCharge_eq_add_of_structureConstant_ne_zero α γ β hstructure i
  omega

theorem rootAdmissibleSwap_upper_second_pos {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0) :
    0 < rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootSecond γ) := by
  have hcharge := rootAdmissibleSwap_upper_charge lam S α β γ hα hβ
    hadm hstructure (positiveRootSecond γ)
  rw [rootCharge_second] at hcharge
  omega

theorem rootAdmissibleSwap_lower_first_pos {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0) :
    0 < rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootFirst γ) := by
  have hcharge := rootAdmissibleSwap_lower_charge lam S α β γ hα hβ
    hadm hstructure (positiveRootFirst γ)
  rw [rootCharge_first] at hcharge
  omega

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionCoboundary_differential_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionCoboundary n lam k
      (weightedExteriorActionDifferential n lam k f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r,
          if hα : α ∈ S.val.val then
            if herase : ∀ i,
                0 ≤ signedRootWeight lam (S.val.val.erase α) i then
              ∑ β : PositiveRoot r,
                if hβ : β ∈
                    (rootAdmissibleErase lam S α hα herase).val.val then 0
                else if hins : ∀ i,
                    0 ≤ signedRootWeight lam
                      (insert β
                        (rootAdmissibleErase lam S α hα herase).val.val) i
                  then
                    (realExteriorRootSign S.val.val α *
                      realExteriorRootSign
                        (insert β
                          (rootAdmissibleErase lam S α hα herase).val.val)
                        β) •
                      polarization r n
                        (positiveRootFirst α) (positiveRootSecond α)
                          (polarization r n
                            (positiveRootSecond β) (positiveRootFirst β)
                              (((f (rootAdmissibleInsert lam
                                (rootAdmissibleErase lam S α hα herase)
                                β hβ hins)).val :
                                youngMultihomogeneousSubmodule n
                                  (rootWedgeWeight lam
                                    (rootAdmissibleInsert lam
                                      (rootAdmissibleErase lam S α hα herase)
                                      β hβ hins))) :
                                PolynomialSpace r n))
                else 0
            else 0
          else 0 := by
  classical
  rw [weightedExteriorActionCoboundary_apply_erase_coe]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα herase
  · rw [weightedExteriorActionDifferential_apply_coe]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hins
    · simp
    · rw [map_smul, smul_smul]
    · simp
  · rfl
  · rfl

theorem weightedExteriorActionDifferential_coboundary_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionDifferential n lam (k + 1)
      (weightedExteriorActionCoboundary n lam (k + 1) f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ β : PositiveRoot r,
          if hβ : β ∈ S.val.val then 0
          else if hins : ∀ i,
              0 ≤ signedRootWeight lam (insert β S.val.val) i then
            ∑ α : PositiveRoot r,
              if hα : α ∈
                  (rootAdmissibleInsert lam S β hβ hins).val.val then
                if herase : ∀ i,
                    0 ≤ signedRootWeight lam
                      (((rootAdmissibleInsert lam S β hβ hins).val.val).erase α) i
                  then
                    (realExteriorRootSign (insert β S.val.val) β *
                      realExteriorRootSign
                        (rootAdmissibleInsert lam S β hβ hins).val.val α) •
                      polarization r n
                        (positiveRootSecond β) (positiveRootFirst β)
                          (polarization r n
                            (positiveRootFirst α) (positiveRootSecond α)
                              (((f (rootAdmissibleErase lam
                                (rootAdmissibleInsert lam S β hβ hins)
                                α hα herase)).val :
                                youngMultihomogeneousSubmodule n
                                  (rootWedgeWeight lam
                                    (rootAdmissibleErase lam
                                      (rootAdmissibleInsert lam S β hβ hins)
                                      α hα herase))) :
                                PolynomialSpace r n))
                else 0
              else 0
          else 0 := by
  classical
  rw [weightedExteriorActionDifferential_apply_coe]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hβ hins
  · rfl
  · rw [weightedExteriorActionCoboundary_apply_erase_coe]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα herase
    · rw [map_smul, smul_smul]
    · simp
    · simp
  · rfl

def rootPolynomialActionCoboundaryDifferentialIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) : PolynomialSpace r n :=
  if hα : α ∈ S.val.val then
    if herase : ∀ i,
        0 ≤ signedRootWeight lam (S.val.val.erase α) i then
      if hβ : β ∈
          (rootAdmissibleErase lam S α hα herase).val.val then 0
      else if hins : ∀ i,
          0 ≤ signedRootWeight lam
            (insert β
              (rootAdmissibleErase lam S α hα herase).val.val) i
        then
          (realExteriorRootSign S.val.val α *
            realExteriorRootSign
              (insert β
                (rootAdmissibleErase lam S α hα herase).val.val)
              β) •
            polarization r n
              (positiveRootFirst α) (positiveRootSecond α)
                (polarization r n
                  (positiveRootSecond β) (positiveRootFirst β)
                    (((f (rootAdmissibleInsert lam
                      (rootAdmissibleErase lam S α hα herase)
                      β hβ hins)).val :
                      youngMultihomogeneousSubmodule n
                        (rootWedgeWeight lam
                          (rootAdmissibleInsert lam
                            (rootAdmissibleErase lam S α hα herase)
                            β hβ hins))) :
                      PolynomialSpace r n))
      else 0
    else 0
  else 0

def rootPolynomialActionDifferentialCoboundaryIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (β α : PositiveRoot r) : PolynomialSpace r n :=
  if hβ : β ∈ S.val.val then 0
  else if hins : ∀ i,
      0 ≤ signedRootWeight lam (insert β S.val.val) i then
    if hα : α ∈
        (rootAdmissibleInsert lam S β hβ hins).val.val then
      if herase : ∀ i,
          0 ≤ signedRootWeight lam
            (((rootAdmissibleInsert lam S β hβ hins).val.val).erase α) i
        then
          (realExteriorRootSign (insert β S.val.val) β *
            realExteriorRootSign
              (rootAdmissibleInsert lam S β hβ hins).val.val α) •
            polarization r n
              (positiveRootSecond β) (positiveRootFirst β)
                (polarization r n
                  (positiveRootFirst α) (positiveRootSecond α)
                    (((f (rootAdmissibleErase lam
                      (rootAdmissibleInsert lam S β hβ hins)
                      α hα herase)).val :
                      youngMultihomogeneousSubmodule n
                        (rootWedgeWeight lam
                          (rootAdmissibleErase lam
                            (rootAdmissibleInsert lam S β hβ hins)
                            α hα herase))) :
                      PolynomialSpace r n))
      else 0
    else 0
  else 0

theorem weightedExteriorActionCoboundary_differential_apply_coe_eq_incidence_sum
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionCoboundary n lam k
      (weightedExteriorActionDifferential n lam k f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β := by
  classical
  rw [weightedExteriorActionCoboundary_differential_apply_coe]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα herase
  · apply Finset.sum_congr rfl
    intro β _
    simp only [rootPolynomialActionCoboundaryDifferentialIncidence,
      dif_pos hα, dif_pos herase]
  · simp [rootPolynomialActionCoboundaryDifferentialIncidence, hα, herase]
  · simp [rootPolynomialActionCoboundaryDifferentialIncidence, hα]

theorem weightedExteriorActionDifferential_coboundary_apply_coe_eq_incidence_sum
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionDifferential n lam (k + 1)
      (weightedExteriorActionCoboundary n lam (k + 1) f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ β : PositiveRoot r, ∑ α : PositiveRoot r,
          rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α := by
  classical
  rw [weightedExteriorActionDifferential_coboundary_apply_coe]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hβ hins
  · simp [rootPolynomialActionDifferentialCoboundaryIncidence, hβ]
  · apply Finset.sum_congr rfl
    intro α _
    simp only [rootPolynomialActionDifferentialCoboundaryIncidence,
      dif_neg hβ, dif_pos hins]
  · simp [rootPolynomialActionDifferentialCoboundaryIncidence, hβ, hins]

theorem sum_rootIncidence_eq_diagonal_add_offDiagonal
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (F : ι → ι → M) :
    (∑ a : ι, ∑ b : ι, F a b) =
      (∑ a : ι, F a a) +
        ∑ a : ι, ∑ b : ι, if a = b then 0 else F a b := by
  classical
  calc
    (∑ a : ι, ∑ b : ι, F a b) =
        ∑ a : ι, ∑ b : ι,
          ((if a = b then F a b else 0) +
            (if a = b then 0 else F a b)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    _ = (∑ a : ι, ∑ b : ι, if a = b then F a b else 0) +
        (∑ a : ι, ∑ b : ι, if a = b then 0 else F a b) := by
      simp_rw [Finset.sum_add_distrib]
    _ = _ := by simp

theorem sum_rootIncidence_pair_eq_diagonal_add_offDiagonal
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (F G : ι → ι → M) :
    (∑ a : ι, ∑ b : ι, F a b) +
        (∑ b : ι, ∑ a : ι, G b a) =
      (∑ a : ι, (F a a + G a a)) +
        ∑ a : ι, ∑ b : ι,
          if a = b then 0 else (F a b + G b a) := by
  classical
  rw [Finset.sum_comm (f := fun b a => G b a)]
  calc
    (∑ a : ι, ∑ b : ι, F a b) +
        (∑ a : ι, ∑ b : ι, G b a) =
      ∑ a : ι, ∑ b : ι, (F a b + G b a) := by
        simp_rw [Finset.sum_add_distrib]
    _ = _ := sum_rootIncidence_eq_diagonal_add_offDiagonal
      (fun a b => F a b + G b a)

def rootPolynomialActionHodgeDiagonalIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) : PolynomialSpace r n :=
  ∑ α : PositiveRoot r,
    (rootPolynomialActionCoboundaryDifferentialIncidence lam f S α α +
      rootPolynomialActionDifferentialCoboundaryIncidence lam f S α α)

def rootPolynomialActionHodgeOffDiagonalIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) : PolynomialSpace r n :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    if α = β then 0
    else
      (rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β +
        rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α)

theorem weightedExteriorActionHodge_apply_coe_eq_diagonal_add_offDiagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      rootPolynomialActionHodgeDiagonalIncidence lam f S +
        rootPolynomialActionHodgeOffDiagonalIncidence lam f S := by
  change
    (((weightedExteriorActionCoboundary n lam k
      (weightedExteriorActionDifferential n lam k f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
      (((weightedExteriorActionDifferential n lam (k + 1)
        (weightedExteriorActionCoboundary n lam (k + 1) f) S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = _
  rw [weightedExteriorActionCoboundary_differential_apply_coe_eq_incidence_sum,
    weightedExteriorActionDifferential_coboundary_apply_coe_eq_incidence_sum]
  exact sum_rootIncidence_pair_eq_diagonal_add_offDiagonal
    (rootPolynomialActionCoboundaryDifferentialIncidence lam f S)
    (rootPolynomialActionDifferentialCoboundaryIncidence lam f S)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

theorem activeRootRaisedWeight_cast {r : ℕ}
    (μ : Fin (r + 1) → ℕ)
    (γ : ActivePositiveRoot μ)
    (i : Fin (r + 1)) :
    ((activeRootRaisedWeight μ γ i : ℕ) : ℤ) =
      (μ i : ℤ) + rootCharge γ.val i := by
  by_cases hfirst : i = positiveRootFirst γ.val
  · subst i
    have hne := positiveRootFirst_ne_second γ.val
    simp [activeRootRaisedWeight, activeRootBaseWeight,
      rootCharge, hne]
  · by_cases hsecond : i = positiveRootSecond γ.val
    · subst i
      have hne := (positiveRootFirst_ne_second γ.val).symm
      simp [activeRootRaisedWeight, activeRootBaseWeight,
        rootCharge, hne]
      exact Int.ofNat_sub (show 1 ≤ μ (positiveRootSecond γ.val) by
        exact γ.property)
    · simp [activeRootRaisedWeight, activeRootBaseWeight,
        rootCharge, hfirst, hsecond]

theorem rootSwapUpperStructureEdge_weight {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0) :
    activeRootRaisedWeight
        (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
        ⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
          hadm hstructure⟩ =
      rootWedgeWeight lam S := by
  funext i
  have hupper := rootAdmissibleSwap_upper_charge lam S α β γ
    hα hβ hadm hstructure i
  have hcast := activeRootRaisedWeight_cast
    (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
    (⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
      hadm hstructure⟩ :
        ActivePositiveRoot
          (rootWedgeWeight lam
            (rootAdmissibleSwap lam S α β hα hβ hadm))) i
  exact_mod_cast hcast.trans hupper

theorem rootSwapLowerStructureEdge_weight {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0) :
    lowerRootWeight
        (rootWedgeWeight lam
          (rootAdmissibleSwap lam S α β hα hβ hadm)) γ =
      rootWedgeWeight lam S := by
  funext i
  have hlower := rootAdmissibleSwap_lower_charge lam S α β γ
    hα hβ hadm hstructure i
  have hcast := lowerRootWeight_cast
    (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm)) γ
    (rootAdmissibleSwap_lower_first_pos lam S α β γ hα hβ hadm
      hstructure) i
  exact_mod_cast hcast.trans hlower

def rootSwapUpperStructureEdge {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0) :
    JointHarmonicWeightSpace n
        (rootWedgeWeight lam
          (rootAdmissibleSwap lam S α β hα hβ hadm)) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n
    (activeRootRaisedWeight
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
      ⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
        hadm hstructure⟩)
    (rootWedgeWeight lam S)
    (rootSwapUpperStructureEdge_weight lam S α β γ hα hβ hadm
      hstructure)).toLinearMap.comp
    (activePositiveRootRaise n
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
      ⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
        hadm hstructure⟩)

def rootSwapLowerStructureEdge {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0) :
    JointHarmonicWeightSpace n
        (rootWedgeWeight lam
          (rootAdmissibleSwap lam S α β hα hβ hadm)) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n
    (lowerRootWeight
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm)) γ)
    (rootWedgeWeight lam S)
    (rootSwapLowerStructureEdge_weight lam S α β γ hα hβ hadm
      hstructure)).toLinearMap.comp
    (weightedPositiveRootOperator n
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm)) γ
      (rootAdmissibleSwap_lower_first_pos lam S α β γ hα hβ hadm
        hstructure))

@[simp] theorem rootSwapUpperStructureEdge_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    (((rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hstructure p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
    (p.val : PolynomialSpace r n) := by
  unfold rootSwapUpperStructureEdge
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    jointHarmonicWeightCast_coe, activePositiveRootRaise_coe]

@[simp] theorem rootSwapLowerStructureEdge_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    (((rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hstructure p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
    (p.val : PolynomialSpace r n) := by
  unfold rootSwapLowerStructureEdge
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    jointHarmonicWeightCast_coe, weightedPositiveRootOperator_coe]
  rfl

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem sum_mul_rootCharge {r : ℕ}
    (u : Fin (r + 1) → ℤ) (α : PositiveRoot r) :
    (∑ i, u i * rootCharge α i) =
      u (positiveRootFirst α) - u (positiveRootSecond α) := by
  classical
  simp only [rootCharge, mul_ite, mul_one, mul_neg, mul_zero]
  have hsplit (i : Fin (r + 1)) :
      (if i = positiveRootFirst α then u i
        else if i = positiveRootSecond α then -u i else 0) =
        (if i = positiveRootFirst α then u i else 0) +
          (if i = positiveRootSecond α then -u i else 0) := by
    by_cases hi : i = positiveRootFirst α
    · subst i
      simp [positiveRootFirst_ne_second α]
    · simp [hi]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact (sub_eq_add_neg _ _).symm

theorem sum_mul_rootFamilyCharge {r : ℕ}
    (u : Fin (r + 1) → ℤ) (S : Finset (PositiveRoot r)) :
    (∑ i, u i * rootFamilyCharge S i) =
      ∑ α ∈ S,
        (u (positiveRootFirst α) - u (positiveRootSecond α)) := by
  classical
  simp_rw [rootFamilyCharge, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_mul_rootCharge]

theorem exists_rootFamilyCharge_ne_zero_of_nonempty {r : ℕ}
    (S : Finset (PositiveRoot r)) (hS : S.Nonempty) :
    ∃ i : Fin (r + 1), rootFamilyCharge S i ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hpair := sum_mul_rootFamilyCharge
    (fun i : Fin (r + 1) => (i.val : ℤ)) S
  have hzero :
      (∑ α ∈ S,
        (((positiveRootFirst α).val : ℤ) -
          ((positiveRootSecond α).val : ℤ))) = 0 := by
    simpa [h] using hpair.symm
  have hpositive :
      0 < ∑ α ∈ S,
        (((positiveRootSecond α).val : ℤ) -
          ((positiveRootFirst α).val : ℤ)) := by
    apply Finset.sum_pos
    · intro α _
      exact sub_pos.mpr (by
        exact_mod_cast positiveRootFirst_lt_second α)
    · exact hS
  have hcancel :
      (∑ α ∈ S,
        (((positiveRootFirst α).val : ℤ) -
          ((positiveRootSecond α).val : ℤ))) +
      (∑ α ∈ S,
        (((positiveRootSecond α).val : ℤ) -
          ((positiveRootFirst α).val : ℤ))) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro α _
    omega
  omega

theorem sum_signedRootWeight_root_difference {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (S : Finset (PositiveRoot r)) :
    (∑ α ∈ S,
      (signedRootWeight lam S (positiveRootFirst α) -
        signedRootWeight lam S (positiveRootSecond α))) =
      (∑ α ∈ S,
        ((lam (positiveRootFirst α) : ℤ) -
          (lam (positiveRootSecond α) : ℤ))) +
        ∑ i : Fin (r + 1),
          rootFamilyCharge S i * rootFamilyCharge S i := by
  classical
  calc
    (∑ α ∈ S,
      (signedRootWeight lam S (positiveRootFirst α) -
        signedRootWeight lam S (positiveRootSecond α))) =
        ∑ i : Fin (r + 1),
          signedRootWeight lam S i * rootFamilyCharge S i :=
      (sum_mul_rootFamilyCharge (signedRootWeight lam S) S).symm
    _ = (∑ i : Fin (r + 1),
          (lam i : ℤ) * rootFamilyCharge S i) +
        ∑ i : Fin (r + 1),
          rootFamilyCharge S i * rootFamilyCharge S i := by
      simp_rw [signedRootWeight, add_mul, Finset.sum_add_distrib]
    _ = _ := by
      rw [sum_mul_rootFamilyCharge (fun i => (lam i : ℤ)) S]

theorem exists_signedRootWeight_descending_of_antitone {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (S : Finset (PositiveRoot r)) (hS : S.Nonempty) :
    ∃ α ∈ S,
      signedRootWeight lam S (positiveRootSecond α) <
        signedRootWeight lam S (positiveRootFirst α) := by
  classical
  obtain ⟨i, hi⟩ := exists_rootFamilyCharge_ne_zero_of_nonempty S hS
  have hdominant :
      0 ≤ ∑ α ∈ S,
        ((lam (positiveRootFirst α) : ℤ) -
          (lam (positiveRootSecond α) : ℤ)) := by
    apply Finset.sum_nonneg
    intro α _
    exact sub_nonneg.mpr (by
      exact_mod_cast hdom (positiveRootFirst_lt_second α).le)
  have hsquares :
      0 < ∑ j : Fin (r + 1),
        rootFamilyCharge S j * rootFamilyCharge S j := by
    apply (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_self_nonneg (rootFamilyCharge S j))).mpr
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hpositive :
      0 < ∑ α ∈ S,
        (signedRootWeight lam S (positiveRootFirst α) -
          signedRootWeight lam S (positiveRootSecond α)) := by
    rw [sum_signedRootWeight_root_difference lam S]
    omega
  by_contra h
  push Not at h
  have hnonpositive :
      (∑ α ∈ S,
        (signedRootWeight lam S (positiveRootFirst α) -
          signedRootWeight lam S (positiveRootSecond α))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro α hα
    exact sub_nonpos.mpr (h α hα)
  omega

theorem exists_rootWedgeWeight_descending_of_antitone {r k : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hk : 0 < k) (S : AdmissibleRootWedge lam k) :
    ∃ α ∈ S.val.val,
      rootWedgeWeight lam S (positiveRootSecond α) <
        rootWedgeWeight lam S (positiveRootFirst α) := by
  have hnonempty : S.val.val.Nonempty :=
    Finset.card_pos.mp (by simpa [S.val.property] using hk)
  obtain ⟨α, hα, hstrict⟩ :=
    exists_signedRootWeight_descending_of_antitone
      lam hdom S.val.val hnonempty
  refine ⟨α, hα, ?_⟩
  exact_mod_cast (show
    (rootWedgeWeight lam S (positiveRootSecond α) : ℤ) <
      (rootWedgeWeight lam S (positiveRootFirst α) : ℤ) by
      simpa only [rootWedgeWeight_cast] using hstrict)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedPositiveRootOperator_fischer_energy_gap
    {r n : ℕ} (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α))
    (p : JointHarmonicWeightSpace n μ) :
    (jointHarmonicWeightFischerCore n (lowerRootWeight μ α)).inner
        (weightedPositiveRootOperator n μ α hμ p)
        (weightedPositiveRootOperator n μ α hμ p) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n)) +
      ((μ (positiveRootFirst α) : ℝ) -
        (μ (positiveRootSecond α) : ℝ)) *
          (jointHarmonicWeightFischerCore n μ).inner p p := by
  have hfirst := youngMultihomogeneous_rowEuler μ p.val
    (positiveRootFirst α)
  have hsecond := youngMultihomogeneous_rowEuler μ p.val
    (positiveRootSecond α)
  have hcomm := FullRankClebsch.oppositePolarization_commutator
    (positiveRootFirst α) (positiveRootSecond α)
    (p.val : PolynomialSpace r n)
  rw [hfirst, hsecond] at hcomm
  have hpair := congrArg
    (fun q : PolynomialSpace r n =>
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        q (p.val : PolynomialSpace r n)) hcomm
  have hlower :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (polarization r n (positiveRootSecond α) (positiveRootFirst α)
            (p.val : PolynomialSpace r n)))
        (p.val : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n)) :=
    polynomialInner_polarization_harmonicLift
      (positiveRootFirst α) (positiveRootSecond α)
      (polarization r n (positiveRootSecond α) (positiveRootFirst α)
        (p.val : PolynomialSpace r n))
      (p.val : PolynomialSpace r n)
  have hupper :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (p.val : PolynomialSpace r n)))
        (p.val : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n)) :=
    polynomialInner_polarization_harmonicLift
      (positiveRootSecond α) (positiveRootFirst α)
      (polarization r n (positiveRootFirst α) (positiveRootSecond α)
        (p.val : PolynomialSpace r n))
      (p.val : PolynomialSpace r n)
  rw [SpherePacking.Fischer.polynomialInner_add_left,
    SpherePacking.Fischer.polynomialInner_add_left,
    SpherePacking.Fischer.polynomialInner_smul_left,
    SpherePacking.Fischer.polynomialInner_smul_left,
    hlower, hupper] at hpair
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  change
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n)) = _
  linear_combination hpair

theorem weightedPositiveRootOperator_fischer_energy_ge_gap
    {r n : ℕ} (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α))
    (p : JointHarmonicWeightSpace n μ) :
    ((μ (positiveRootFirst α) : ℝ) -
      (μ (positiveRootSecond α) : ℝ)) *
        (jointHarmonicWeightFischerCore n μ).inner p p ≤
      (jointHarmonicWeightFischerCore n (lowerRootWeight μ α)).inner
        (weightedPositiveRootOperator n μ α hμ p)
        (weightedPositiveRootOperator n μ α hμ p) := by
  rw [weightedPositiveRootOperator_fischer_energy_gap μ α hμ p]
  have hnonneg := SpherePacking.Fischer.polynomialInner_self_nonneg
    ((r + 1) * n)
    (polarization r n (positiveRootFirst α) (positiveRootSecond α)
      (p.val : PolynomialSpace r n))
  linarith

abbrev IncludedDescendingPositiveRoot {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :=
  {α : PositiveRoot r //
    α ∈ S.val.val ∧
      rootWedgeWeight lam S (positiveRootSecond α) <
        rootWedgeWeight lam S (positiveRootFirst α)}

theorem includedDescendingPositiveRoot_nonempty_of_antitone
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hk : 0 < k)
    (S : AdmissibleRootWedge lam k) :
    Nonempty (IncludedDescendingPositiveRoot lam S) := by
  obtain ⟨α, hα, hstrict⟩ :=
    exists_rootWedgeWeight_descending_of_antitone lam hdom hk S
  exact ⟨⟨α, hα, hstrict⟩⟩

theorem includedDescendingPositiveRoot_first_pos
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S) :
    0 < rootWedgeWeight lam S (positiveRootFirst α.val) := by
  omega

def includedDescendingPositiveRootOperator
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) :=
  weightedPositiveRootOperator n (rootWedgeWeight lam S) α.val
    (includedDescendingPositiveRoot_first_pos lam S α)

def includedDescendingPositiveRootOperatorStar
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  weightedPositiveRootOperatorStar n (rootWedgeWeight lam S) α.val
    (includedDescendingPositiveRoot_first_pos lam S α)

theorem includedDescendingPositiveRoot_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S)
    (p : JointHarmonicWeightSpace n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
      (includedDescendingPositiveRootOperatorStar n lam S α p) q =
        (jointHarmonicWeightFischerCore n
          (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner p
            (includedDescendingPositiveRootOperator n lam S α q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  exact polynomialInner_polarization_harmonicLift
    (positiveRootFirst α.val) (positiveRootSecond α.val)
    (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)

def includedDescendingPositiveRootFischerLaplacian
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  finiteFischerRootLaplacian
    (ι := IncludedDescendingPositiveRoot lam S)
    (V := JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (fun α : IncludedDescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedDescendingPositiveRootOperator n lam S)
    (includedDescendingPositiveRootOperatorStar n lam S)

theorem includedDescendingPositiveRootFischerLaplacian_energy
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (includedDescendingPositiveRootFischerLaplacian n lam S p) =
        ∑ α : IncludedDescendingPositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
              (includedDescendingPositiveRootOperator n lam S α p)
              (includedDescendingPositiveRootOperator n lam S α p) := by
  exact finiteFischerRootLaplacian_energy
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
    (fun α : IncludedDescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (fun α => jointHarmonicWeightFischerCore n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedDescendingPositiveRootOperator n lam S)
    (includedDescendingPositiveRootOperatorStar n lam S)
    (includedDescendingPositiveRoot_fischer_adjoint lam S) p

theorem includedDescendingPositiveRootFischerLaplacian_energy_ge_self
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p p ≤
      (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
        (includedDescendingPositiveRootFischerLaplacian n lam S p) := by
  rw [includedDescendingPositiveRootFischerLaplacian_energy lam S p]
  have hterm :
      (jointHarmonicWeightFischerCore n
        (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
          (includedDescendingPositiveRootOperator n lam S α p)
          (includedDescendingPositiveRootOperator n lam S α p) ≤
        ∑ β : IncludedDescendingPositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (lowerRootWeight (rootWedgeWeight lam S) β.val)).inner
              (includedDescendingPositiveRootOperator n lam S β p)
              (includedDescendingPositiveRootOperator n lam S β p) := by
    exact Finset.single_le_sum
      (fun β _ => by
        simpa using (jointHarmonicWeightFischerCore n
          (lowerRootWeight (rootWedgeWeight lam S) β.val)).re_inner_nonneg
            (includedDescendingPositiveRootOperator n lam S β p))
      (Finset.mem_univ α)
  have hnat :
      rootWedgeWeight lam S (positiveRootSecond α.val) + 1 ≤
        rootWedgeWeight lam S (positiveRootFirst α.val) := by
    omega
  have hreal :
      ((rootWedgeWeight lam S (positiveRootSecond α.val) + 1 : ℕ) : ℝ) ≤
        (rootWedgeWeight lam S (positiveRootFirst α.val) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  have hgap :
      (1 : ℝ) ≤ (rootWedgeWeight lam S (positiveRootFirst α.val) : ℝ) -
        (rootWedgeWeight lam S (positiveRootSecond α.val) : ℝ) := by
    linarith
  have hself :
      0 ≤ (jointHarmonicWeightFischerCore n
        (rootWedgeWeight lam S)).inner p p := by
    simpa using (jointHarmonicWeightFischerCore n
      (rootWedgeWeight lam S)).re_inner_nonneg p
  have hone := mul_le_mul_of_nonneg_right hgap hself
  have hroot := weightedPositiveRootOperator_fischer_energy_ge_gap
    (rootWedgeWeight lam S) α.val
    (includedDescendingPositiveRoot_first_pos lam S α) p
  exact le_trans (by simpa using hone) (le_trans hroot hterm)

def rootJointHarmonicIncludedDescendingFischerLaplacian {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k :=
  LinearMap.pi fun S : AdmissibleRootWedge lam k =>
    (includedDescendingPositiveRootFischerLaplacian n lam S).comp
      (LinearMap.proj S :
        RootJointHarmonicChain n lam k →ₗ[ℝ]
          JointHarmonicWeightSpace n (rootWedgeWeight lam S))

@[simp] theorem rootJointHarmonicIncludedDescendingFischerLaplacian_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f S =
      includedDescendingPositiveRootFischerLaplacian n lam S (f S) := rfl

theorem rootJointHarmonicIncludedDescendingFischerLaplacian_energy_ge_self
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hk : 0 < k)
    (f : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner f f ≤
      (rootJointHarmonicChainFischerCore n lam k).inner f
        (rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f) := by
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  apply Finset.sum_le_sum
  intro S _
  exact includedDescendingPositiveRootFischerLaplacian_energy_ge_self
    lam S
      (Classical.choice
        (includedDescendingPositiveRoot_nonempty_of_antitone
          lam hdom hk S)) (f S)

theorem rootJointHarmonicIncludedDescendingFischerLaplacian_energy_pos
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hk : 0 < k)
    (f : RootJointHarmonicChain n lam k) (hf : f ≠ 0) :
    0 < (rootJointHarmonicChainFischerCore n lam k).inner f
      (rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f) := by
  have hnonneg := (rootJointHarmonicChainFischerCore n lam k).re_inner_nonneg f
  have hnonzero :
      (rootJointHarmonicChainFischerCore n lam k).inner f f ≠ 0 := by
    intro h
    exact hf ((rootJointHarmonicChainFischerCore n lam k).definite f h)
  have hpositive :
      0 < (rootJointHarmonicChainFischerCore n lam k).inner f f :=
    lt_of_le_of_ne (by simpa using hnonneg) (Ne.symm hnonzero)
  exact lt_of_lt_of_le hpositive
    (rootJointHarmonicIncludedDescendingFischerLaplacian_energy_ge_self
      lam hdom hk f)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHarmonicYoung

abbrev IncludedNondescendingPositiveRoot {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :=
  {α : PositiveRoot r //
    α ∈ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootFirst α) ∧
        rootWedgeWeight lam S (positiveRootFirst α) ≤
          rootWedgeWeight lam S (positiveRootSecond α)}

abbrev ExcludedActivePositiveRoot {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :=
  {α : PositiveRoot r //
    α ∉ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootSecond α)}

def includedNondescendingPositiveRootOperator
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedNondescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) :=
  weightedPositiveRootOperator n (rootWedgeWeight lam S) α.val
    α.property.2.1

def includedNondescendingPositiveRootOperatorStar
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedNondescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  weightedPositiveRootOperatorStar n (rootWedgeWeight lam S) α.val
    α.property.2.1

theorem includedNondescendingPositiveRoot_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedNondescendingPositiveRoot lam S)
    (p : JointHarmonicWeightSpace n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
        (includedNondescendingPositiveRootOperatorStar n lam S α p) q =
      (jointHarmonicWeightFischerCore n
        (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
          p (includedNondescendingPositiveRootOperator n lam S α q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  exact polynomialInner_polarization_harmonicLift
    (positiveRootFirst α.val) (positiveRootSecond α.val)
    (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)

def includedNondescendingPositiveRootFischerLaplacian
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  finiteFischerRootLaplacian
    (ι := IncludedNondescendingPositiveRoot lam S)
    (V := JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (fun α : IncludedNondescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedNondescendingPositiveRootOperator n lam S)
    (includedNondescendingPositiveRootOperatorStar n lam S)

def excludedActivePositiveRootOperator
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : ExcludedActivePositiveRoot lam S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩) :=
  activePositiveRootRaise n (rootWedgeWeight lam S)
    ⟨α.val, α.property.2⟩

def excludedActivePositiveRootOperatorStar
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : ExcludedActivePositiveRoot lam S) :
    JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  activePositiveRootLower n (rootWedgeWeight lam S)
    ⟨α.val, α.property.2⟩

theorem excludedActivePositiveRoot_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : ExcludedActivePositiveRoot lam S)
    (p : JointHarmonicWeightSpace n
      (activeRootRaisedWeight (rootWedgeWeight lam S)
        ⟨α.val, α.property.2⟩))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
      (excludedActivePositiveRootOperatorStar n lam S α p) q =
      (jointHarmonicWeightFischerCore n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩)).inner
        p (excludedActivePositiveRootOperator n lam S α q) :=
  activePositiveRoot_fischer_adjoint
    (rootWedgeWeight lam S) ⟨α.val, α.property.2⟩ p q

def excludedActivePositiveRootFischerLaplacian
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  finiteFischerRootLaplacian
    (ι := ExcludedActivePositiveRoot lam S)
    (V := JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (fun α : ExcludedActivePositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩))
    (excludedActivePositiveRootOperator n lam S)
    (excludedActivePositiveRootOperatorStar n lam S)

def rootJointHarmonicHodgeDiagonal {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k :=
  LinearMap.pi fun S : AdmissibleRootWedge lam k =>
    (includedDescendingPositiveRootFischerLaplacian n lam S +
      includedNondescendingPositiveRootFischerLaplacian n lam S +
      excludedActivePositiveRootFischerLaplacian n lam S).comp
        (LinearMap.proj S)

@[simp] theorem rootJointHarmonicHodgeDiagonal_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicHodgeDiagonal n lam k f S =
      includedDescendingPositiveRootFischerLaplacian n lam S (f S) +
        includedNondescendingPositiveRootFischerLaplacian n lam S (f S) +
        excludedActivePositiveRootFischerLaplacian n lam S (f S) := rfl

theorem includedNondescendingPositiveRootFischerLaplacian_energy
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (includedNondescendingPositiveRootFischerLaplacian n lam S p) =
        ∑ α : IncludedNondescendingPositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
              (includedNondescendingPositiveRootOperator n lam S α p)
              (includedNondescendingPositiveRootOperator n lam S α p) := by
  exact finiteFischerRootLaplacian_energy
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
    (fun α : IncludedNondescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (fun α => jointHarmonicWeightFischerCore n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedNondescendingPositiveRootOperator n lam S)
    (includedNondescendingPositiveRootOperatorStar n lam S)
    (includedNondescendingPositiveRoot_fischer_adjoint lam S) p

theorem includedNondescendingPositiveRootFischerLaplacian_energy_nonneg
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    0 ≤ (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (includedNondescendingPositiveRootFischerLaplacian n lam S p) := by
  rw [includedNondescendingPositiveRootFischerLaplacian_energy]
  apply Finset.sum_nonneg
  intro α _
  exact (jointHarmonicWeightFischerCore n
    (lowerRootWeight (rootWedgeWeight lam S) α.val)).re_inner_nonneg
      (includedNondescendingPositiveRootOperator n lam S α p)

theorem excludedActivePositiveRootFischerLaplacian_energy
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (excludedActivePositiveRootFischerLaplacian n lam S p) =
        ∑ α : ExcludedActivePositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (activeRootRaisedWeight (rootWedgeWeight lam S)
              ⟨α.val, α.property.2⟩)).inner
                (excludedActivePositiveRootOperator n lam S α p)
                (excludedActivePositiveRootOperator n lam S α p) := by
  exact finiteFischerRootLaplacian_energy
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
    (fun α : ExcludedActivePositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩))
    (fun α => jointHarmonicWeightFischerCore n
      (activeRootRaisedWeight (rootWedgeWeight lam S)
        ⟨α.val, α.property.2⟩))
    (excludedActivePositiveRootOperator n lam S)
    (excludedActivePositiveRootOperatorStar n lam S)
    (excludedActivePositiveRoot_fischer_adjoint lam S) p

theorem excludedActivePositiveRootFischerLaplacian_energy_nonneg
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    0 ≤ (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (excludedActivePositiveRootFischerLaplacian n lam S p) := by
  rw [excludedActivePositiveRootFischerLaplacian_energy]
  apply Finset.sum_nonneg
  intro α _
  exact (jointHarmonicWeightFischerCore n
    (activeRootRaisedWeight (rootWedgeWeight lam S)
      ⟨α.val, α.property.2⟩)).re_inner_nonneg
        (excludedActivePositiveRootOperator n lam S α p)

theorem rootJointHarmonicHodgeDiagonal_energy_ge_included
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner f
      (rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f) ≤
      (rootJointHarmonicChainFischerCore n lam k).inner f
        (rootJointHarmonicHodgeDiagonal n lam k f) := by
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  apply Finset.sum_le_sum
  intro S _
  rw [rootJointHarmonicIncludedDescendingFischerLaplacian_apply,
    rootJointHarmonicHodgeDiagonal_apply,
    jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  change
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((f S).val : PolynomialSpace r n)
        (((includedDescendingPositiveRootFischerLaplacian n lam S
          (f S)).val : youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam S)) : PolynomialSpace r n) ≤
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((f S).val : PolynomialSpace r n)
        ((((includedDescendingPositiveRootFischerLaplacian n lam S (f S)).val :
            youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
              PolynomialSpace r n) +
          (((includedNondescendingPositiveRootFischerLaplacian n lam S
              (f S)).val : youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam S)) : PolynomialSpace r n) +
          (((excludedActivePositiveRootFischerLaplacian n lam S
              (f S)).val : youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam S)) : PolynomialSpace r n))
  rw [SpherePacking.Fischer.polynomialInner_add_right,
    SpherePacking.Fischer.polynomialInner_add_right]
  have hnonneg :=
    includedNondescendingPositiveRootFischerLaplacian_energy_nonneg
      lam S (f S)
  have hexcluded :=
    excludedActivePositiveRootFischerLaplacian_energy_nonneg
      lam S (f S)
  rw [jointHarmonicWeightFischerCore_inner] at hnonneg hexcluded
  linarith

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootSwapExteriorHodgeSign {r k : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (S : AdmissibleRootWedge lam k)
    (α β : PositiveRoot r) : ℝ :=
  realExteriorRootSign S.val.val α *
    realExteriorRootSign (insert β (S.val.val.erase α)) β

def rootJointHarmonicActionUpperRootStructureCross {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k := by
  classical
  refine LinearMap.pi fun S : AdmissibleRootWedge lam k => ?_
  exact ∑ α : PositiveRoot r,
    if hα : α ∈ S.val.val then
      ∑ β : PositiveRoot r,
        if hβ : β ∈ S.val.val then 0
        else if hadm : ∀ i,
            0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
          ∑ γ : PositiveRoot r,
            if hγ : rootStructureConstant β γ α = 0 then 0
            else (rootSwapExteriorHodgeSign S α β *
                rootStructureConstant β γ α) •
              (rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                (LinearMap.proj
                  (rootAdmissibleSwap lam S α β hα hβ hadm))
        else 0
    else 0

def rootJointHarmonicActionLowerRootStructureCross {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k := by
  classical
  refine LinearMap.pi fun S : AdmissibleRootWedge lam k => ?_
  exact ∑ α : PositiveRoot r,
    if hα : α ∈ S.val.val then
      ∑ β : PositiveRoot r,
        if hβ : β ∈ S.val.val then 0
        else if hadm : ∀ i,
            0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
          ∑ γ : PositiveRoot r,
            if hγ : rootStructureConstant α γ β = 0 then 0
            else (rootSwapExteriorHodgeSign S α β *
                rootStructureConstant α γ β) •
              (rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                (LinearMap.proj
                  (rootAdmissibleSwap lam S α β hα hβ hadm))
        else 0
    else 0

def rootJointHarmonicActionHodgeOffDiagonal {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k :=
  rootJointHarmonicActionUpperRootStructureCross n lam k +
    rootJointHarmonicActionLowerRootStructureCross n lam k

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonicActionUpperRootStructureCross_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicActionUpperRootStructureCross n lam k f S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant β γ α = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant β γ α) •
                  rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hγ
                    (f (rootAdmissibleSwap lam S α β hα hβ hadm))
            else 0
        else 0 := by
  classical
  unfold rootJointHarmonicActionUpperRootStructureCross
  change
    (∑ α : PositiveRoot r,
      if hα : α ∈ S.val.val then
        ∑ β : PositiveRoot r,
          if hβ : β ∈ S.val.val then 0
          else if hadm : ∀ i,
              0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
            ∑ γ : PositiveRoot r,
              if hγ : rootStructureConstant β γ α = 0 then 0
              else (rootSwapExteriorHodgeSign S α β *
                  rootStructureConstant β γ α) •
                (rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                  (LinearMap.proj
                    (rootAdmissibleSwap lam S α β hα hβ hadm))
          else 0
      else 0) f = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · rfl
    · rw [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · rfl
      · rfl
    · rfl
  · rfl

theorem rootJointHarmonicActionLowerRootStructureCross_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicActionLowerRootStructureCross n lam k f S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant α γ β = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant α γ β) •
                  rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hγ
                    (f (rootAdmissibleSwap lam S α β hα hβ hadm))
            else 0
        else 0 := by
  classical
  unfold rootJointHarmonicActionLowerRootStructureCross
  change
    (∑ α : PositiveRoot r,
      if hα : α ∈ S.val.val then
        ∑ β : PositiveRoot r,
          if hβ : β ∈ S.val.val then 0
          else if hadm : ∀ i,
              0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
            ∑ γ : PositiveRoot r,
              if hγ : rootStructureConstant α γ β = 0 then 0
              else (rootSwapExteriorHodgeSign S α β *
                  rootStructureConstant α γ β) •
                (rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                  (LinearMap.proj
                    (rootAdmissibleSwap lam S α β hα hβ hadm))
          else 0
      else 0) f = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · rfl
    · rw [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · rfl
      · rfl
    · rfl
  · rfl

theorem includedDescendingPositiveRootFischerLaplacian_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (((includedDescendingPositiveRootFischerLaplacian n lam S p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      ∑ α : IncludedDescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n)) := by
  classical
  unfold includedDescendingPositiveRootFischerLaplacian
    finiteFischerRootLaplacian
  rw [LinearMap.sum_apply]
  change
    (↑((∑ α : IncludedDescendingPositiveRoot lam S,
      includedDescendingPositiveRootOperatorStar n lam S α
        (includedDescendingPositiveRootOperator n lam S α p)).val) :
      PolynomialSpace r n) = _
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ α : IncludedDescendingPositiveRoot lam S,
          includedDescendingPositiveRootOperatorStar n lam S α
            (includedDescendingPositiveRootOperator n lam S α p)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rfl

theorem includedNondescendingPositiveRootFischerLaplacian_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (((includedNondescendingPositiveRootFischerLaplacian n lam S p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      ∑ α : IncludedNondescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n)) := by
  classical
  unfold includedNondescendingPositiveRootFischerLaplacian
    finiteFischerRootLaplacian
  rw [LinearMap.sum_apply]
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ α : IncludedNondescendingPositiveRoot lam S,
          includedNondescendingPositiveRootOperatorStar n lam S α
            (includedNondescendingPositiveRootOperator n lam S α p)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rfl

theorem excludedActivePositiveRootFischerLaplacian_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (((excludedActivePositiveRootFischerLaplacian n lam S p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      ∑ α : ExcludedActivePositiveRoot lam S,
        polarization r n (positiveRootSecond α.val)
          (positiveRootFirst α.val)
          (polarization r n (positiveRootFirst α.val)
            (positiveRootSecond α.val) (p.val : PolynomialSpace r n)) := by
  classical
  unfold excludedActivePositiveRootFischerLaplacian
    finiteFischerRootLaplacian
  rw [LinearMap.sum_apply]
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ α : ExcludedActivePositiveRoot lam S,
          excludedActivePositiveRootOperatorStar n lam S α
            (excludedActivePositiveRootOperator n lam S α p)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rfl

theorem rootJointHarmonicHodgeDiagonal_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicHodgeDiagonal n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      (∑ α : IncludedDescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) ((f S).val : PolynomialSpace r n))) +
      (∑ α : IncludedNondescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) ((f S).val : PolynomialSpace r n))) +
      (∑ α : ExcludedActivePositiveRoot lam S,
        polarization r n (positiveRootSecond α.val)
          (positiveRootFirst α.val)
          (polarization r n (positiveRootFirst α.val)
            (positiveRootSecond α.val) ((f S).val : PolynomialSpace r n))) := by
  rw [rootJointHarmonicHodgeDiagonal_apply]
  change
    (((includedDescendingPositiveRootFischerLaplacian n lam S (f S)).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) +
      (((includedNondescendingPositiveRootFischerLaplacian n lam S (f S)).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
          PolynomialSpace r n) +
      (((excludedActivePositiveRootFischerLaplacian n lam S (f S)).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
          PolynomialSpace r n) = _
  rw [includedDescendingPositiveRootFischerLaplacian_apply_coe,
    includedNondescendingPositiveRootFischerLaplacian_apply_coe,
    excludedActivePositiveRootFischerLaplacian_apply_coe]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem sum_rootSubtype_eq_indicator
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (P : ι → Prop) [DecidablePred P] (F : ι → M) :
    (∑ a : {a : ι // P a}, F a.val) =
      ∑ a : ι, if P a then F a else 0 := by
  classical
  calc
    (∑ a : {a : ι // P a}, F a.val) =
        ∑ a ∈ Finset.univ.filter P, F a :=
      (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm
    _ = _ := Finset.sum_filter _ _

theorem rootPolynomialIncludedActionHodgeDiagonal_eq_subtype_sums
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then
        if 0 < rootWedgeWeight lam S (positiveRootFirst α) then
          polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (polarization r n (positiveRootSecond α) (positiveRootFirst α)
              (p.val : PolynomialSpace r n))
        else 0
      else 0) =
      (∑ α : IncludedDescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n))) +
      (∑ α : IncludedNondescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n))) := by
  classical
  let F : PositiveRoot r → PolynomialSpace r n := fun α =>
    polarization r n (positiveRootFirst α) (positiveRootSecond α)
      (polarization r n (positiveRootSecond α) (positiveRootFirst α)
        (p.val : PolynomialSpace r n))
  let P : PositiveRoot r → Prop := fun α =>
    α ∈ S.val.val ∧
      rootWedgeWeight lam S (positiveRootSecond α) <
        rootWedgeWeight lam S (positiveRootFirst α)
  let Q : PositiveRoot r → Prop := fun α =>
    α ∈ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootFirst α) ∧
        rootWedgeWeight lam S (positiveRootFirst α) ≤
          rootWedgeWeight lam S (positiveRootSecond α)
  change
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then
        if 0 < rootWedgeWeight lam S (positiveRootFirst α) then F α
        else 0
      else 0) =
      (∑ α : {α : PositiveRoot r // P α}, F α.val) +
        (∑ α : {α : PositiveRoot r // Q α}, F α.val)
  rw [sum_rootSubtype_eq_indicator P F,
    sum_rootSubtype_eq_indicator Q F, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hmem : α ∈ S.val.val
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootFirst α)
    · by_cases hdesc :
        rootWedgeWeight lam S (positiveRootSecond α) <
          rootWedgeWeight lam S (positiveRootFirst α)
      · have hnon : ¬ rootWedgeWeight lam S (positiveRootFirst α) ≤
            rootWedgeWeight lam S (positiveRootSecond α) := by omega
        simp [P, Q, hmem, hpos, hdesc, hnon]
      · have hnon : rootWedgeWeight lam S (positiveRootFirst α) ≤
            rootWedgeWeight lam S (positiveRootSecond α) := by omega
        simp [P, Q, hmem, hpos, hdesc, hnon]
    · have hdesc : ¬ rootWedgeWeight lam S (positiveRootSecond α) <
          rootWedgeWeight lam S (positiveRootFirst α) := by omega
      simp [P, Q, hmem, hpos, hdesc]
  · simp [P, Q, hmem]

theorem rootPolynomialExcludedActionHodgeDiagonal_eq_subtype_sum
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then 0
      else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then
        polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (p.val : PolynomialSpace r n))
      else 0) =
      ∑ α : ExcludedActivePositiveRoot lam S,
        polarization r n (positiveRootSecond α.val)
          (positiveRootFirst α.val)
          (polarization r n (positiveRootFirst α.val)
            (positiveRootSecond α.val) (p.val : PolynomialSpace r n)) := by
  classical
  let F : PositiveRoot r → PolynomialSpace r n := fun α =>
    polarization r n (positiveRootSecond α) (positiveRootFirst α)
      (polarization r n (positiveRootFirst α) (positiveRootSecond α)
        (p.val : PolynomialSpace r n))
  let P : PositiveRoot r → Prop := fun α =>
    α ∉ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootSecond α)
  change
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then 0
      else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then F α
      else 0) =
      ∑ α : {α : PositiveRoot r // P α}, F α.val
  rw [sum_rootSubtype_eq_indicator P F]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hmem : α ∈ S.val.val
  · simp [P, hmem]
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootSecond α)
    · simp [P, hmem, hpos]
    · simp [P, hmem, hpos]

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung

def rootJointHarmonicPolynomialInclusion {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootPolynomialChain r n k where
  toFun f S :=
    if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
      ((f ⟨S, h⟩).val : PolynomialSpace r n)
    else 0
  map_add' f g := by
    funext S
    dsimp
    split_ifs <;> simp
  map_smul' c f := by
    funext S
    dsimp
    split_ifs <;> simp

@[simp] theorem rootJointHarmonicPolynomialInclusion_apply_admissible
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicPolynomialInclusion n lam k f S.val =
      ((f S).val : PolynomialSpace r n) := by
  simp [rootJointHarmonicPolynomialInclusion, S.property]

theorem rootJointHarmonicPolynomialInclusion_injective
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    Function.Injective (rootJointHarmonicPolynomialInclusion n lam k) := by
  intro f g hfg
  funext S
  apply Subtype.ext
  apply Subtype.ext
  have h := congrFun hfg S.val
  simpa only [rootJointHarmonicPolynomialInclusion_apply_admissible]
    using h

theorem positiveRootOperator_eq_zero_of_inadmissible_target
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (T : RootWedge r k)
    (hT : ¬∀ i, 0 ≤ signedRootWeight lam T.val i)
    (α : PositiveRoot r) (hα : α ∉ T.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        ⟨rootWedgeInsert T α hα, hadm⟩)) :
    positiveRootOperator n α (p.val : PolynomialSpace r n) = 0 := by
  classical
  push Not at hT
  obtain ⟨i, hi⟩ := hT
  have hins := signedRootWeight_insert lam T.val α hα i
  have hsource := hadm i
  have hfirst : i = positiveRootFirst α := by
    by_contra hne
    have hcharge : rootCharge α i ≤ 0 := by
      unfold rootCharge
      rw [if_neg hne]
      split_ifs <;> omega
    omega
  subst i
  rw [rootCharge_first] at hins
  have hdegree :
      rootWedgeWeight lam
        ⟨rootWedgeInsert T α hα, hadm⟩
          (positiveRootFirst α) = 0 := by
    have hcast := rootWedgeWeight_cast lam
      (⟨rootWedgeInsert T α hα, hadm⟩ :
        AdmissibleRootWedge lam (k + 1))
      (positiveRootFirst α)
    change
      (rootWedgeWeight lam
        (⟨rootWedgeInsert T α hα, hadm⟩ :
          AdmissibleRootWedge lam (k + 1))
        (positiveRootFirst α) : ℤ) =
        signedRootWeight lam (insert α T.val)
          (positiveRootFirst α) at hcast
    omega
  exact youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
    (rootWedgeWeight lam ⟨rootWedgeInsert T α hα, hadm⟩)
    p.val (positiveRootSecond α) (positiveRootFirst α) hdegree

private theorem weightedExteriorRootEdge_polynomial_metriccodes2_04385d3c {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
    (((weightedExteriorRootEdge n lam T α hα hadm p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) =
        positiveRootOperator n α (p.val : PolynomialSpace r n) := by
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

theorem rootJointHarmonicPolynomialInclusion_action_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam k).comp
        (weightedExteriorActionDifferential n lam k) =
      (rootActionBoundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  classical
  apply LinearMap.ext
  intro f
  funext T
  simp only [LinearMap.comp_apply]
  by_cases hT : ∀ i, 0 ≤ signedRootWeight lam T.val i
  · let U : AdmissibleRootWedge lam k := ⟨T, hT⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedExteriorActionDifferential n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ : AdmissibleRootWedge lam k))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hT]
    change
      (((weightedExteriorActionDifferential n lam k f U).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam U)) :
          PolynomialSpace r n) =
        rootActionBoundary r n k
          (rootJointHarmonicPolynomialInclusion n lam (k + 1) f) T
    rw [weightedExteriorActionDifferential_apply,
      rootActionBoundary_apply]
    simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm
    · simp
    · simp only [Submodule.coe_smul,
        weightedExteriorRootEdge_polynomial_metriccodes2_04385d3c]
      change _ =
        realExteriorRootSign (insert α T.val) α •
          positiveRootOperator n α
            (if h : ∀ i, 0 ≤ signedRootWeight lam
              (insert α T.val) i then
              ((f ⟨rootWedgeInsert T α hα, h⟩).val :
                PolynomialSpace r n)
            else 0)
      rw [dif_pos hadm]
      rfl
    · change (0 : PolynomialSpace r n) =
        realExteriorRootSign (insert α T.val) α •
          positiveRootOperator n α
            (if h : ∀ i, 0 ≤ signedRootWeight lam
              (insert α T.val) i then
              ((f ⟨rootWedgeInsert T α hα, h⟩).val :
                PolynomialSpace r n)
            else 0)
      rw [dif_neg hadm, map_zero, smul_zero]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedExteriorActionDifferential n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ : AdmissibleRootWedge lam k))) :
          PolynomialSpace r n)
      else 0) =
        rootActionBoundary r n k
          (rootJointHarmonicPolynomialInclusion n lam (k + 1) f) T
    rw [dif_neg hT]
    rw [rootActionBoundary_apply]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro α _
    split_ifs with hα
    · rfl
    · by_cases hadm : ∀ i, 0 ≤ signedRootWeight lam
          (insert α T.val) i
      · have hzero := positiveRootOperator_eq_zero_of_inadmissible_target
          lam T hT α hα hadm
          (f ⟨rootWedgeInsert T α hα, hadm⟩)
        simp [rootJointHarmonicPolynomialInclusion, hadm, hzero]
      · simp [rootJointHarmonicPolynomialInclusion, hadm]

theorem rootJointHarmonicPolynomialInclusion_bracket_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam k).comp
        (weightedRootBracketBoundary n lam k) =
      (rootBracketBoundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  classical
  apply LinearMap.ext
  intro f
  funext T
  simp only [LinearMap.comp_apply]
  let P : RootWedge r (k + 1) → Prop :=
    fun S => ∀ i, 0 ≤ signedRootWeight lam S.val i
  let F : RootWedge r (k + 1) → PolynomialSpace r n :=
    fun S =>
      if h : P S then
        rootBracketBoundaryCoefficient S T •
          ((f (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
            PolynomialSpace r n)
      else 0
  by_cases hT : ∀ i, 0 ≤ signedRootWeight lam T.val i
  · let U : AdmissibleRootWedge lam k := ⟨T, hT⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedRootBracketBoundary n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ :
              AdmissibleRootWedge lam k))) : PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hT, weightedRootBracketBoundary_apply,
      rootBracketBoundary_apply]
    simp only [Submodule.coe_sum]
    have hleft :
        (∑ S : AdmissibleRootWedge lam (k + 1),
          (((if h : rootBracketBoundaryCoefficient S.val U.val = 0 then 0
              else rootBracketBoundaryCoefficient S.val U.val •
                weightedRootBracketEdge n lam S U h (f S)).val :
            youngMultihomogeneousSubmodule n (rootWedgeWeight lam U)) :
            PolynomialSpace r n)) =
          ∑ S : AdmissibleRootWedge lam (k + 1), F S.val := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hcoeff : rootBracketBoundaryCoefficient S.val U.val = 0
      · have hcoeff' : rootBracketBoundaryCoefficient S.val T = 0 := by
          simpa [U] using hcoeff
        simp [hcoeff, hcoeff', F, P, S.property]
      · simp [hcoeff, F, P, S.property,
          weightedRootBracketEdge_coe, U]
    rw [hleft]
    change
      (∑ S : {S : RootWedge r (k + 1) // P S}, F S.val) =
        ∑ S : RootWedge r (k + 1),
          rootBracketBoundaryCoefficient S T •
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f S)
    calc
      (∑ S : {S : RootWedge r (k + 1) // P S}, F S.val) =
          ∑ S ∈ Finset.univ.filter P, F S :=
        (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm
      _ = ∑ S : RootWedge r (k + 1), F S := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : P S
        · rw [if_pos hS]
        · rw [if_neg hS]
          simp [F, hS]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : P S
        · change
            (if h : P S then
              rootBracketBoundaryCoefficient S T •
                ((f (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
                  PolynomialSpace r n)
            else 0) =
              rootBracketBoundaryCoefficient S T •
                (if h : P S then
                  ((f (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
                    PolynomialSpace r n)
                else 0)
          simp only [dif_pos hS]
        · simp [F, rootJointHarmonicPolynomialInclusion, P, hS]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedRootBracketBoundary n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ :
              AdmissibleRootWedge lam k))) : PolynomialSpace r n)
      else 0) = _
    rw [dif_neg hT, rootBracketBoundary_apply]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : ∀ i, 0 ≤ signedRootWeight lam S.val i
    · have hcoeff : rootBracketBoundaryCoefficient S T = 0 := by
        by_contra hnonzero
        apply hT
        intro i
        rw [← signedRootWeight_eq_of_bracketBoundaryCoefficient_ne_zero
          lam S T hnonzero i]
        exact hS i
      simp [hcoeff]
    · simp [rootJointHarmonicPolynomialInclusion, hS]

theorem rootJointHarmonicPolynomialInclusion_chevalley_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam k).comp
        (weightedChevalleyEilenbergDifferential n lam k) =
      (rootChevalleyEilenbergBoundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  rw [weightedChevalleyEilenbergDifferential,
    rootChevalleyEilenbergBoundary,
    LinearMap.comp_add, LinearMap.add_comp,
    rootJointHarmonicPolynomialInclusion_action_intertwines,
    rootJointHarmonicPolynomialInclusion_bracket_intertwines]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def positiveRootOrderCode {r : ℕ} (α : PositiveRoot r) :
    Fin ((r + 1) * (r + 1)) :=
  (finProdFinEquiv (m := r + 1) (n := r + 1)) α.val

theorem sum_offDiagonal_eq_sum_orderedPairs
    {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder κ]
    [AddCommMonoid M] (key : ι → κ) (hkey : Function.Injective key)
    (F : ι → ι → M) :
    (∑ a : ι, ∑ b : ι, if a = b then 0 else F a b) =
      ∑ a : ι, ∑ b : ι,
        if key a < key b then F a b + F b a else 0 := by
  classical
  have hsplit : ∀ a b : ι,
      (if a = b then 0 else F a b) =
        (if key a < key b then F a b else 0) +
          (if key b < key a then F a b else 0) := by
    intro a b
    rcases lt_trichotomy (key a) (key b) with hab | hab | hab
    · have hne : a ≠ b := by
        intro hab'
        exact (lt_irrefl _ (hab' ▸ hab))
      simp [hab, hne, not_lt_of_gt hab]
    · have hab' : a = b := hkey hab
      subst b
      simp
    · have hne : a ≠ b := by
        intro hab'
        exact (lt_irrefl _ (hab' ▸ hab))
      simp [hab, hne, not_lt_of_gt hab]
  have hswap :
      (∑ a : ι, ∑ b : ι, if key b < key a then F a b else 0) =
        ∑ a : ι, ∑ b : ι, if key a < key b then F b a else 0 := by
    rw [Finset.sum_comm]
  calc
    (∑ a : ι, ∑ b : ι, if a = b then 0 else F a b) =
        ∑ a : ι, ∑ b : ι,
          ((if key a < key b then F a b else 0) +
            (if key b < key a then F a b else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact hsplit a b
    _ = (∑ a : ι, ∑ b : ι, if key a < key b then F a b else 0) +
        (∑ a : ι, ∑ b : ι, if key b < key a then F a b else 0) := by
      simp_rw [Finset.sum_add_distrib]
    _ = (∑ a : ι, ∑ b : ι, if key a < key b then F a b else 0) +
        (∑ a : ι, ∑ b : ι, if key a < key b then F b a else 0) := by
      rw [hswap]
    _ = ∑ a : ι, ∑ b : ι,
        if key a < key b then F a b + F b a else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

theorem realExteriorRootSign_mul_self (S : Finset ι) (a : ι) :
    realExteriorRootSign S a * realExteriorRootSign S a = 1 := by
  unfold realExteriorRootSign exteriorRootSign
  push_cast
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

def actualExteriorRootContraction (M : Type*)
    [AddCommGroup M] [Module ℝ M] (a : ι) :
    Module.End ℝ (Finset ι → M) where
  toFun f S :=
    if a ∈ S then 0
    else realExteriorRootSign (insert a S) a • f (insert a S)
  map_add' f g := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_add]
  map_smul' c f := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_smul, mul_comm]

def actualExteriorRootCreation (M : Type*)
    [AddCommGroup M] [Module ℝ M] (a : ι) :
    Module.End ℝ (Finset ι → M) where
  toFun f S :=
    if a ∈ S then realExteriorRootSign S a • f (S.erase a)
    else 0
  map_add' f g := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_add]
  map_smul' c f := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_smul, mul_comm]

@[simp] theorem actualExteriorRootContraction_apply (a : ι)
    (f : Finset ι → M) (S : Finset ι) :
    actualExteriorRootContraction M a f S =
      if a ∈ S then 0
      else realExteriorRootSign (insert a S) a • f (insert a S) := rfl

@[simp] theorem actualExteriorRootCreation_apply (a : ι)
    (f : Finset ι → M) (S : Finset ι) :
    actualExteriorRootCreation M a f S =
      if a ∈ S then realExteriorRootSign S a • f (S.erase a)
      else 0 := rfl

theorem realExteriorRootSign_insert_insert_anticommute
    (S : Finset ι) (a b : ι)
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    realExteriorRootSign (insert a S) a *
        realExteriorRootSign (insert b (insert a S)) b =
      -(realExteriorRootSign (insert b S) b *
        realExteriorRootSign (insert a (insert b S)) a) := by
  let U : Finset ι := insert b (insert a S)
  have hUa : a ∈ U := by simp [U]
  have hUb : b ∈ U := by simp [U]
  have heraseb : U.erase b = insert a S := by
    ext z
    simp only [U, Finset.mem_erase, Finset.mem_insert]
    aesop
  have herasea : U.erase a = insert b S := by
    ext z
    simp only [U, Finset.mem_erase, Finset.mem_insert]
    aesop
  have hanti := realExteriorRootSign_erase_anticommute
    U hUb hUa hab.symm
  rw [heraseb, herasea] at hanti
  have hUa' : realExteriorRootSign U a =
      realExteriorRootSign (insert a (insert b S)) a := by
    congr 1
    exact Finset.insert_comm b a S
  rw [hUa'] at hanti
  linarith

theorem realExteriorRootSign_insert_erase_anticommute
    (S : Finset ι) (a b : ι)
    (ha : a ∉ S) (hb : b ∈ S) (hab : a ≠ b) :
    realExteriorRootSign (insert a S) a *
        realExteriorRootSign (insert a S) b =
      -(realExteriorRootSign S b *
        realExteriorRootSign (insert a (S.erase b)) a) := by
  let U : Finset ι := insert a S
  have hUa : a ∈ U := by simp [U]
  have hUb : b ∈ U := by simp [U, hb]
  have herasea : U.erase a = S := by
    simpa [U] using ha
  have heraseb : U.erase b = insert a (S.erase b) := by
    ext z
    simp only [U, Finset.mem_erase, Finset.mem_insert]
    aesop
  have hanti := realExteriorRootSign_erase_anticommute
    U hUa hUb hab
  rw [herasea, heraseb] at hanti
  have hsquareS := realExteriorRootSign_mul_self S b
  have hsquareU := realExteriorRootSign_mul_self U b
  dsimp [U] at hanti hsquareU
  calc
    realExteriorRootSign (insert a S) a *
        realExteriorRootSign (insert a S) b =
        (realExteriorRootSign (insert a S) a *
          realExteriorRootSign S b) *
            (realExteriorRootSign S b *
              realExteriorRootSign (insert a S) b) := by
      calc
        _ = realExteriorRootSign (insert a S) a *
              (realExteriorRootSign S b * realExteriorRootSign S b) *
                realExteriorRootSign (insert a S) b := by
          rw [hsquareS]
          ring
        _ = _ := by ring
    _ = -(realExteriorRootSign (insert a S) b *
          realExteriorRootSign (insert a (S.erase b)) a) *
            (realExteriorRootSign S b *
              realExteriorRootSign (insert a S) b) := by
      rw [hanti]
    _ = -(realExteriorRootSign S b *
          realExteriorRootSign (insert a (S.erase b)) a) *
            (realExteriorRootSign (insert a S) b *
              realExteriorRootSign (insert a S) b) := by ring
    _ = -(realExteriorRootSign S b *
        realExteriorRootSign (insert a (S.erase b)) a) := by
      rw [hsquareU]
      ring

theorem actualExteriorRootContraction_anticommute (a b : ι) :
    actualExteriorRootContraction M a *
        actualExteriorRootContraction M b +
      actualExteriorRootContraction M b *
        actualExteriorRootContraction M a = 0 := by
  classical
  ext f S
  change
    actualExteriorRootContraction M a
        (actualExteriorRootContraction M b f) S +
      actualExteriorRootContraction M b
        (actualExteriorRootContraction M a f) S = 0
  by_cases hab : a = b
  · subst b
    by_cases ha : a ∈ S <;>
      simp [actualExteriorRootContraction_apply, ha]
  · have hba : b ≠ a := Ne.symm hab
    by_cases ha : a ∈ S
    · simp [actualExteriorRootContraction_apply, ha,
        Finset.mem_insert, hab, hba]
    · by_cases hb : b ∈ S
      · simp [actualExteriorRootContraction_apply, ha, hb,
          Finset.mem_insert, hab, hba]
      · have hsign :=
          realExteriorRootSign_insert_insert_anticommute
            S a b ha hb hab
        have hset : insert b (insert a S) = insert a (insert b S) :=
          Finset.insert_comm b a S
        simp only [actualExteriorRootContraction_apply,
          Finset.mem_insert, ha, hb, hab, hba,
          false_or, ↓reduceIte, smul_smul]
        rw [hset]
        rw [hset] at hsign
        rw [hsign, neg_smul]
        exact neg_add_cancel _

theorem actualExteriorRootContraction_creation_anticommute
    (a b : ι) :
    actualExteriorRootContraction M a *
        actualExteriorRootCreation M b +
      actualExteriorRootCreation M b *
        actualExteriorRootContraction M a =
      if a = b then 1 else 0 := by
  classical
  ext f S
  by_cases hab : a = b
  · subst b
    simp only [if_pos rfl, Module.End.one_apply]
    change
      actualExteriorRootContraction M a
          (actualExteriorRootCreation M a f) S +
        actualExteriorRootCreation M a
          (actualExteriorRootContraction M a f) S = f S
    by_cases ha : a ∈ S
    · simp [actualExteriorRootContraction_apply,
        actualExteriorRootCreation_apply, ha,
        Finset.insert_erase ha, smul_smul,
        realExteriorRootSign_mul_self, Module.End.one_apply]
    · simp [actualExteriorRootContraction_apply,
        actualExteriorRootCreation_apply, ha,
        Finset.erase_insert ha, smul_smul,
        realExteriorRootSign_mul_self, Module.End.one_apply]
  · have hba : b ≠ a := Ne.symm hab
    simp only [if_neg hab, LinearMap.zero_apply]
    change
      actualExteriorRootContraction M a
          (actualExteriorRootCreation M b f) S +
        actualExteriorRootCreation M b
          (actualExteriorRootContraction M a f) S = 0
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S <;>
        simp [actualExteriorRootContraction_apply,
          actualExteriorRootCreation_apply, ha, hb,
          Finset.mem_erase, hab, hba]
    · by_cases hb : b ∈ S
      · have hsign := realExteriorRootSign_insert_erase_anticommute
          S a b ha hb hab
        have herase : (insert a S).erase b = insert a (S.erase b) :=
          Finset.erase_insert_of_ne hab
        simp only [actualExteriorRootContraction_apply,
          actualExteriorRootCreation_apply, Finset.mem_insert,
          Finset.mem_erase, ha, hb, hab, hba,
          false_or, true_and, ↓reduceIte, smul_smul]
        rw [herase, hsign, neg_smul]
        simp only [and_false, ↓reduceIte, smul_smul]
        exact neg_add_cancel
          ((realExteriorRootSign S b *
            realExteriorRootSign (insert a (S.erase b)) a) •
              f (insert a (S.erase b)))
      · simp [actualExteriorRootContraction_apply,
          actualExteriorRootCreation_apply, ha, hb,
          Finset.mem_insert, hab, hba]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootAdmissibleErase_nonnegative_iff_first_pos
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val) :
    (∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) ↔
      0 < rootWedgeWeight lam S (positiveRootFirst α) := by
  constructor
  · intro h
    have hfirst := h (positiveRootFirst α)
    rw [signedRootWeight_erase lam S.val.val α hα,
      rootCharge_first] at hfirst
    have hcast := rootWedgeWeight_cast lam S (positiveRootFirst α)
    omega
  · intro hpos i
    rw [signedRootWeight_erase lam S.val.val α hα]
    by_cases hfirst : i = positiveRootFirst α
    · subst i
      rw [rootCharge_first]
      have hcast := rootWedgeWeight_cast lam S (positiveRootFirst α)
      omega
    · unfold rootCharge
      rw [if_neg hfirst]
      split_ifs <;> have hnonneg := S.property i <;> omega

theorem rootAdmissibleInsert_nonnegative_iff_second_pos
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (β : PositiveRoot r) (hβ : β ∉ S.val.val) :
    (∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i) ↔
      0 < rootWedgeWeight lam S (positiveRootSecond β) := by
  constructor
  · intro h
    have hsecond := h (positiveRootSecond β)
    rw [signedRootWeight_insert lam S.val.val β hβ,
      rootCharge_second] at hsecond
    have hcast := rootWedgeWeight_cast lam S (positiveRootSecond β)
    omega
  · intro hpos i
    rw [signedRootWeight_insert lam S.val.val β hβ]
    by_cases hsecond : i = positiveRootSecond β
    · subst i
      rw [rootCharge_second]
      have hcast := rootWedgeWeight_cast lam S (positiveRootSecond β)
      omega
    · unfold rootCharge
      split_ifs with hfirst <;>
        have hnonneg := S.property i <;> omega

theorem rootSwapExteriorActionPathSigns_anticommute
    {r : ℕ} (S : Finset (PositiveRoot r))
    (α β : PositiveRoot r) (hα : α ∈ S) (hβ : β ∉ S) :
    realExteriorRootSign (insert β S) β *
        realExteriorRootSign (insert β S) α =
      -(realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) := by
  have hne : β ≠ α := by
    intro h
    subst β
    exact hβ hα
  classical
  convert realExteriorRootSign_insert_erase_anticommute S β α hβ hα hne using 1
  · congr 1
    · apply congrArg (fun U : Finset (PositiveRoot r) =>
        realExteriorRootSign U β)
      ext z
      simp
    · apply congrArg (fun U : Finset (PositiveRoot r) =>
        realExteriorRootSign U α)
      ext z
      simp
  · congr 1
    congr 1
    apply congrArg (fun U : Finset (PositiveRoot r) =>
      realExteriorRootSign U β)
    ext z
    simp

theorem rootSwap_twoActionPaths_eq_signed_commutator
    {r n : ℕ} (S : Finset (PositiveRoot r))
    (α β : PositiveRoot r) (hα : α ∈ S) (hβ : β ∉ S)
    (p : PolynomialSpace r n) :
    (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n α (positiveRootOperator n β p) +
      (realExteriorRootSign (insert β S) β *
        realExteriorRootSign (insert β S) α) •
          positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          (((positiveRootUpperOperator n α).comp
            (positiveRootOperator n β) -
          (positiveRootOperator n β).comp
            (positiveRootUpperOperator n α)) p) := by
  rw [rootSwapExteriorActionPathSigns_anticommute S α β hα hβ]
  change
    (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n α (positiveRootOperator n β p) +
      (-(realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β)) •
          positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
        (positiveRootUpperOperator n α (positiveRootOperator n β p) -
          positiveRootOperator n β (positiveRootUpperOperator n α p))
  rw [neg_smul, smul_sub, sub_eq_add_neg]

theorem rootSwap_twoActionPaths_eq_signed_structureRoots
    {r n : ℕ} (S : Finset (PositiveRoot r))
    (α β : PositiveRoot r) (hα : α ∈ S) (hβ : β ∉ S)
    (p : PolynomialSpace r n) :
    (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n α (positiveRootOperator n β p) +
      (realExteriorRootSign (insert β S) β *
        realExteriorRootSign (insert β S) α) •
          positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
        ((∑ γ : PositiveRoot r,
          rootStructureConstant β γ α • positiveRootUpperOperator n γ) p +
        (∑ γ : PositiveRoot r,
          rootStructureConstant α γ β • positiveRootOperator n γ) p) := by
  rw [rootSwap_twoActionPaths_eq_signed_commutator S α β hα hβ]
  rw [positiveRootUpper_lower_commutator_eq_cartan_add_bracket]
  have hne : α ≠ β := by
    intro h
    subst β
    exact hβ hα
  simp [hne]

theorem rootPolynomialActionCoboundaryDifferentialIncidence_diag
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) :
    rootPolynomialActionCoboundaryDifferentialIncidence lam f S α α =
      if α ∈ S.val.val then
        if 0 < rootWedgeWeight lam S (positiveRootFirst α) then
          polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (polarization r n (positiveRootSecond α) (positiveRootFirst α)
              ((f S).val : PolynomialSpace r n))
        else 0
      else 0 := by
  classical
  by_cases hα : α ∈ S.val.val
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootFirst α)
    · have herase : ∀ i,
          0 ≤ signedRootWeight lam (S.val.val.erase α) i :=
        (rootAdmissibleErase_nonnegative_iff_first_pos lam S α hα).2 hpos
      have hnot : α ∉ (rootAdmissibleErase lam S α hα herase).val.val := by
        simp
      have hins : ∀ i,
          0 ≤ signedRootWeight lam
            (insert α (rootAdmissibleErase lam S α hα herase).val.val) i := by
        simpa [Finset.insert_erase hα] using S.property
      have hround :
          rootAdmissibleInsert lam
            (rootAdmissibleErase lam S α hα herase) α hnot hins = S := by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.insert_erase hα
      have hsign :
          realExteriorRootSign S.val.val α *
              realExteriorRootSign
                (insert α
                  (rootAdmissibleErase lam S α hα herase).val.val) α = 1 := by
        simpa [Finset.insert_erase hα] using
          realExteriorRootSign_mul_self S.val.val α
      simp only [rootPolynomialActionCoboundaryDifferentialIncidence,
        dif_pos hα, dif_pos herase, dif_neg hnot, dif_pos hins,
        hsign, one_smul, if_pos hα, if_pos hpos]
      rw [hround]
    · have herase : ¬∀ i,
          0 ≤ signedRootWeight lam (S.val.val.erase α) i := by
        simpa [rootAdmissibleErase_nonnegative_iff_first_pos lam S α hα]
          using hpos
      simp [rootPolynomialActionCoboundaryDifferentialIncidence,
        hα, herase, hpos]
  · simp [rootPolynomialActionCoboundaryDifferentialIncidence, hα]

theorem rootPolynomialActionDifferentialCoboundaryIncidence_diag
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) :
    rootPolynomialActionDifferentialCoboundaryIncidence lam f S α α =
      if α ∈ S.val.val then 0
      else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then
        polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (polarization r n (positiveRootFirst α) (positiveRootSecond α)
            ((f S).val : PolynomialSpace r n))
      else 0 := by
  classical
  by_cases hα : α ∈ S.val.val
  · simp [rootPolynomialActionDifferentialCoboundaryIncidence, hα]
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootSecond α)
    · have hins : ∀ i,
          0 ≤ signedRootWeight lam (insert α S.val.val) i :=
        (rootAdmissibleInsert_nonnegative_iff_second_pos lam S α hα).2 hpos
      have hmem : α ∈ (rootAdmissibleInsert lam S α hα hins).val.val := by
        simp
      have herase : ∀ i,
          0 ≤ signedRootWeight lam
            (((rootAdmissibleInsert lam S α hα hins).val.val).erase α) i := by
        simpa [Finset.erase_insert hα] using S.property
      have hround :
          rootAdmissibleErase lam
            (rootAdmissibleInsert lam S α hα hins) α hmem herase = S := by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.erase_insert hα
      have hsign :
          realExteriorRootSign (insert α S.val.val) α *
              realExteriorRootSign
                (rootAdmissibleInsert lam S α hα hins).val.val α = 1 := by
        exact realExteriorRootSign_mul_self (insert α S.val.val) α
      simp only [rootPolynomialActionDifferentialCoboundaryIncidence,
        dif_neg hα, dif_pos hins, dif_pos hmem, dif_pos herase,
        hsign, one_smul, if_neg hα, if_pos hpos]
      rw [hround]
    · have hins : ¬∀ i,
          0 ≤ signedRootWeight lam (insert α S.val.val) i := by
        simpa [rootAdmissibleInsert_nonnegative_iff_second_pos lam S α hα]
          using hpos
      simp [rootPolynomialActionDifferentialCoboundaryIncidence,
        hα, hins, hpos]

theorem rootPolynomialActionHodgeDiagonalIncidence_eq_positive_root_sums
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeDiagonalIncidence lam f S =
      (∑ α : PositiveRoot r,
        if α ∈ S.val.val then
          if 0 < rootWedgeWeight lam S (positiveRootFirst α) then
            polarization r n (positiveRootFirst α) (positiveRootSecond α)
              (polarization r n (positiveRootSecond α) (positiveRootFirst α)
                ((f S).val : PolynomialSpace r n))
          else 0
        else 0) +
      (∑ α : PositiveRoot r,
        if α ∈ S.val.val then 0
        else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then
          polarization r n (positiveRootSecond α) (positiveRootFirst α)
            (polarization r n (positiveRootFirst α) (positiveRootSecond α)
              ((f S).val : PolynomialSpace r n))
        else 0) := by
  classical
  unfold rootPolynomialActionHodgeDiagonalIncidence
  simp_rw [rootPolynomialActionCoboundaryDifferentialIncidence_diag,
    rootPolynomialActionDifferentialCoboundaryIncidence_diag]
  rw [Finset.sum_add_distrib]

theorem rootPolynomialActionHodgeDiagonalIncidence_eq_hodgeDiagonal_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeDiagonalIncidence lam f S =
      (((rootJointHarmonicHodgeDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  rw [rootPolynomialActionHodgeDiagonalIncidence_eq_positive_root_sums,
    rootPolynomialIncludedActionHodgeDiagonal_eq_subtype_sums lam S (f S),
    rootPolynomialExcludedActionHodgeDiagonal_eq_subtype_sum lam S (f S),
    rootJointHarmonicHodgeDiagonal_apply_coe]

theorem weightedExteriorActionHodge_apply_coe_eq_hodgeDiagonal_add_offDiagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      (((rootJointHarmonicHodgeDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) +
      rootPolynomialActionHodgeOffDiagonalIncidence lam f S := by
  rw [weightedExteriorActionHodge_apply_coe_eq_diagonal_add_offDiagonal,
    rootPolynomialActionHodgeDiagonalIncidence_eq_hodgeDiagonal_apply_coe]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootAdmissibleSwap_first_eq_and_source_first_zero_of_inadmissible_erase
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    positiveRootFirst α = positiveRootFirst β ∧
      rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootFirst β) = 0 := by
  have hnotpos : ¬0 < rootWedgeWeight lam S (positiveRootFirst α) := by
    intro hpos
    exact hbad
      ((rootAdmissibleErase_nonnegative_iff_first_pos lam S α hα).2 hpos)
  have hsource : rootWedgeWeight lam S (positiveRootFirst α) = 0 := by
    omega
  have hcastS := rootWedgeWeight_cast lam S (positiveRootFirst α)
  have hcastU := rootWedgeWeight_cast lam
    (rootAdmissibleSwap lam S α β hα hβ hadm)
    (positiveRootFirst α)
  have hswap := signedRootWeight_admissibleSwap
    lam S α β hα hβ hadm (positiveRootFirst α)
  rw [rootCharge_first] at hswap
  have hfirst : positiveRootFirst α = positiveRootFirst β := by
    by_contra hne
    have hcharge : rootCharge β (positiveRootFirst α) ≤ 0 := by
      unfold rootCharge
      rw [if_neg hne]
      split_ifs <;> omega
    omega
  refine ⟨hfirst, ?_⟩
  have hcharge : rootCharge β (positiveRootFirst α) = 1 := by
    rw [hfirst, rootCharge_first]
  have hzero : rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm)
      (positiveRootFirst α) = 0 := by
    omega
  simpa [hfirst] using hzero

theorem rootAdmissibleSwap_upper_lower_eq_zero_of_inadmissible_erase
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    positiveRootUpperOperator n α
      (positiveRootOperator n β (p.val : PolynomialSpace r n)) = 0 := by
  obtain ⟨_, hzero⟩ :=
    rootAdmissibleSwap_first_eq_and_source_first_zero_of_inadmissible_erase
      lam S α β hα hβ hadm hbad
  have hpolarization :=
    youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))
      p.val (positiveRootSecond β) (positiveRootFirst β) hzero
  change positiveRootUpperOperator n α
    (polarization r n (positiveRootSecond β)
      (positiveRootFirst β) (p.val : PolynomialSpace r n)) = 0
  rw [hpolarization, map_zero]

theorem rootAdmissibleSwap_second_eq_and_source_second_zero_of_inadmissible_insert
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i) :
    positiveRootSecond α = positiveRootSecond β ∧
      rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootSecond α) = 0 := by
  have hnotpos : ¬0 < rootWedgeWeight lam S (positiveRootSecond β) := by
    intro hpos
    exact hbad
      ((rootAdmissibleInsert_nonnegative_iff_second_pos lam S β hβ).2 hpos)
  have hsource : rootWedgeWeight lam S (positiveRootSecond β) = 0 := by
    omega
  have hcastS := rootWedgeWeight_cast lam S (positiveRootSecond β)
  have hcastU := rootWedgeWeight_cast lam
    (rootAdmissibleSwap lam S α β hα hβ hadm)
    (positiveRootSecond β)
  have hswap := signedRootWeight_admissibleSwap
    lam S α β hα hβ hadm (positiveRootSecond β)
  rw [rootCharge_second] at hswap
  have hsecond : positiveRootSecond α = positiveRootSecond β := by
    by_contra hne
    have hcharge : 0 ≤ rootCharge α (positiveRootSecond β) := by
      unfold rootCharge
      split_ifs with hfirst hsecond
      · omega
      · exact False.elim (hne hsecond.symm)
      · omega
    omega
  refine ⟨hsecond, ?_⟩
  have hcharge : rootCharge α (positiveRootSecond β) = -1 := by
    rw [← hsecond, rootCharge_second]
  rw [hsecond]
  omega

theorem rootAdmissibleSwap_lower_upper_eq_zero_of_inadmissible_insert
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    positiveRootOperator n β
      (positiveRootUpperOperator n α (p.val : PolynomialSpace r n)) = 0 := by
  obtain ⟨_, hzero⟩ :=
    rootAdmissibleSwap_second_eq_and_source_second_zero_of_inadmissible_insert
      lam S α β hα hβ hadm hbad
  have hpolarization :=
    youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))
      p.val (positiveRootFirst α) (positiveRootSecond α) hzero
  change positiveRootOperator n β
    (polarization r n (positiveRootFirst α)
      (positiveRootSecond α) (p.val : PolynomialSpace r n)) = 0
  rw [hpolarization, map_zero]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialActionCoboundaryDifferentialIncidence_swap
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β =
      (realExteriorRootSign S.val.val α *
        realExteriorRootSign (insert β (S.val.val.erase α)) β) •
        positiveRootUpperOperator n α
          (positiveRootOperator n β
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) := by
  classical
  by_cases herase : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i
  · have hβ' : β ∉ (rootAdmissibleErase lam S α hα herase).val.val := by
      intro h
      exact hβ (Finset.mem_of_mem_erase h)
    have hins : ∀ i,
        0 ≤ signedRootWeight lam
          (insert β (rootAdmissibleErase lam S α hα herase).val.val) i := by
      simpa using hadm
    have hswap :
        rootAdmissibleInsert lam
          (rootAdmissibleErase lam S α hα herase) β hβ' hins =
        rootAdmissibleSwap lam S α β hα hβ hadm := by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    unfold rootPolynomialActionCoboundaryDifferentialIncidence
    rw [dif_pos hα, dif_pos herase, dif_neg hβ', dif_pos hins, hswap]
    rfl
  · have hzero :=
      rootAdmissibleSwap_upper_lower_eq_zero_of_inadmissible_erase
        lam S α β hα hβ hadm herase
        (f (rootAdmissibleSwap lam S α β hα hβ hadm))
    unfold rootPolynomialActionCoboundaryDifferentialIncidence
    rw [dif_pos hα, dif_neg herase, hzero, smul_zero]

theorem rootPolynomialActionDifferentialCoboundaryIncidence_swap
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α =
      (realExteriorRootSign (insert β S.val.val) β *
        realExteriorRootSign (insert β S.val.val) α) •
        positiveRootOperator n β
          (positiveRootUpperOperator n α
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) := by
  classical
  have hne : β ≠ α := by
    intro heq
    subst β
    exact hβ hα
  by_cases hins : ∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i
  · have hα' : α ∈ (rootAdmissibleInsert lam S β hβ hins).val.val := by
      simp [hα]
    have hset :
        (insert β S.val.val).erase α = insert β (S.val.val.erase α) := by
      ext γ
      simp only [Finset.mem_erase, Finset.mem_insert]
      aesop
    have herase : ∀ i,
        0 ≤ signedRootWeight lam
          (((rootAdmissibleInsert lam S β hβ hins).val.val).erase α) i := by
      simpa [hset] using hadm
    have hswap :
        rootAdmissibleErase lam
          (rootAdmissibleInsert lam S β hβ hins) α hα' herase =
        rootAdmissibleSwap lam S α β hα hβ hadm := by
      apply Subtype.ext
      apply Subtype.ext
      exact hset
    unfold rootPolynomialActionDifferentialCoboundaryIncidence
    rw [dif_neg hβ, dif_pos hins, dif_pos hα', dif_pos herase, hswap]
    rfl
  · have hzero :=
      rootAdmissibleSwap_lower_upper_eq_zero_of_inadmissible_insert
        lam S α β hα hβ hadm hins
        (f (rootAdmissibleSwap lam S α β hα hβ hadm))
    unfold rootPolynomialActionDifferentialCoboundaryIncidence
    rw [dif_neg hβ, dif_neg hins, hzero, smul_zero]

theorem rootPolynomialActionIncidence_pair_eq_structureRoots
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β +
        rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α =
      (∑ γ : PositiveRoot r,
        if hγ : rootStructureConstant β γ α = 0 then 0
        else (rootSwapExteriorHodgeSign S α β *
            rootStructureConstant β γ α) •
          polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) +
      (∑ γ : PositiveRoot r,
        if hγ : rootStructureConstant α γ β = 0 then 0
        else (rootSwapExteriorHodgeSign S α β *
            rootStructureConstant α γ β) •
          polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) := by
  classical
  rw [rootPolynomialActionCoboundaryDifferentialIncidence_swap
      lam f S α β hα hβ hadm,
    rootPolynomialActionDifferentialCoboundaryIncidence_swap
      lam f S α β hα hβ hadm,
    rootSwap_twoActionPaths_eq_signed_structureRoots S.val.val α β hα hβ]
  simp only [LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro γ _
    by_cases hγ : rootStructureConstant β γ α = 0
    · simp [hγ]
    · rw [dif_neg hγ, smul_smul]
      change
        (realExteriorRootSign S.val.val α *
          realExteriorRootSign (insert β (S.val.val.erase α)) β *
          rootStructureConstant β γ α) •
            positiveRootUpperOperator n γ _ = _
      rfl
  · apply Finset.sum_congr rfl
    intro γ _
    by_cases hγ : rootStructureConstant α γ β = 0
    · simp [hγ]
    · rw [dif_neg hγ, smul_smul]
      change
        (realExteriorRootSign S.val.val α *
          realExteriorRootSign (insert β (S.val.val.erase α)) β *
          rootStructureConstant α γ β) •
            positiveRootOperator n γ _ = _
      rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonicActionUpperRootStructureCross_polynomial_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionUpperRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant β γ α = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant β γ α) •
                  polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionUpperRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapUpperStructureEdge_coe]
    · simp
  · simp

theorem rootJointHarmonicActionLowerRootStructureCross_polynomial_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionLowerRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant α γ β = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant α γ β) •
                  polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionLowerRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapLowerStructureEdge_coe]
    · simp
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe_aux
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeOffDiagonalIncidence lam f S =
      (((rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  classical
  change rootPolynomialActionHodgeOffDiagonalIncidence lam f S =
    (((rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
    (((rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n)
  rw [rootJointHarmonicActionUpperRootStructureCross_polynomial_apply,
    rootJointHarmonicActionLowerRootStructureCross_polynomial_apply,
    ← Finset.sum_add_distrib]
  unfold rootPolynomialActionHodgeOffDiagonalIncidence
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val.val
  · simp only [dif_pos hα]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro β _
    by_cases heq : α = β
    · subst β
      simp [hα]
    · simp only [heq, ↓reduceIte]
      by_cases hβ : β ∈ S.val.val
      · simp only [dif_pos hβ, zero_add]
        simp [rootPolynomialActionCoboundaryDifferentialIncidence,
          rootPolynomialActionDifferentialCoboundaryIncidence,
          hα, hβ, Ne.symm heq]
      · simp only [dif_neg hβ]
        by_cases hadm : ∀ i,
            0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i
        · simp only [dif_pos hadm]
          exact rootPolynomialActionIncidence_pair_eq_structureRoots
            lam f S α β hα hβ hadm
        · simp only [dif_neg hadm, add_zero]
          simp [rootPolynomialActionCoboundaryDifferentialIncidence,
            rootPolynomialActionDifferentialCoboundaryIncidence,
            hα, hβ, heq, hadm,
            Finset.erase_insert_of_ne (Ne.symm heq)]
  · simp only [dif_neg hα, zero_add]
    apply Finset.sum_eq_zero
    intro β _
    by_cases heq : α = β
    · simp [heq]
    · simp [rootPolynomialActionCoboundaryDifferentialIncidence,
        rootPolynomialActionDifferentialCoboundaryIncidence,
        hα, heq, Finset.mem_insert]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeOffDiagonalIncidence lam f S =
      (((rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) :=
  rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe_aux
    lam f S

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def weightedRootBracketEdgeAdjoint {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam T) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n (rootWedgeWeight lam T)
    (rootWedgeWeight lam S)
    (rootWedgeWeight_eq_of_bracketBoundaryCoefficient_ne_zero
      lam S T h).symm).toLinearMap

@[simp] theorem weightedRootBracketEdgeAdjoint_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (((weightedRootBracketEdgeAdjoint n lam S T h p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      (p.val : PolynomialSpace r n) :=
  jointHarmonicWeightCast_coe
    (rootWedgeWeight lam T) (rootWedgeWeight lam S)
    (rootWedgeWeight_eq_of_bracketBoundaryCoefficient_ne_zero
      lam S T h).symm p

theorem weightedRootBracketEdge_fischer_adjoint {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
        (weightedRootBracketEdge n lam S T h p) q =
      (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
        p (weightedRootBracketEdgeAdjoint n lam S T h q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner,
    weightedRootBracketEdge_coe,
    weightedRootBracketEdgeAdjoint_coe]

def weightedRootBracketCoboundary {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) := by
  classical
  refine
    { toFun := fun f S =>
        ∑ T : AdmissibleRootWedge lam k,
          if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
          else rootBracketBoundaryCoefficient S.val T.val •
            weightedRootBracketEdgeAdjoint n lam S T h (f T)
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext S
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs with h
    · simp
    · simp [map_add, smul_add]
  · intro c f
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs with h
    · simp
    · simp [map_smul, smul_smul, mul_comm]

@[simp] theorem weightedRootBracketCoboundary_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    weightedRootBracketCoboundary n lam k f S =
      ∑ T : AdmissibleRootWedge lam k,
        if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
        else rootBracketBoundaryCoefficient S.val T.val •
          weightedRootBracketEdgeAdjoint n lam S T h (f T) := by
  classical
  rfl

private theorem bracketFischerCore_inner_comm_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p q : V) :
    c.inner p q = c.inner q p := by
  simpa using c.conj_inner_symm q p

private theorem bracketFischerCore_zero_left_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner 0 p = 0 := by
  have h := c.add_left (0 : V) 0 p
  simp only [zero_add] at h
  linarith

private theorem bracketFischerCore_zero_right_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner p 0 = 0 := by
  rw [bracketFischerCore_inner_comm_metriccodes2_9c41043c, bracketFischerCore_zero_left_metriccodes2_9c41043c]

private theorem bracketFischerCore_sum_left_metriccodes2_9c41043c
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : ι → V) (q : V) :
    c.inner (∑ i, p i) q = ∑ i, c.inner (p i) q := by
  classical
  have h (s : Finset ι) :
      c.inner (∑ i ∈ s, p i) q = ∑ i ∈ s, c.inner (p i) q := by
    induction s using Finset.induction_on with
    | empty => simp [bracketFischerCore_zero_left_metriccodes2_9c41043c]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, c.add_left, ih]
  simpa using h Finset.univ

private theorem bracketFischerCore_sum_right_metriccodes2_9c41043c
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : V) (q : ι → V) :
    c.inner p (∑ i, q i) = ∑ i, c.inner p (q i) := by
  rw [bracketFischerCore_inner_comm_metriccodes2_9c41043c,
    bracketFischerCore_sum_left_metriccodes2_9c41043c]
  apply Finset.sum_congr rfl
  intro i _
  exact bracketFischerCore_inner_comm_metriccodes2_9c41043c c (q i) p

private theorem bracketFischerCore_smul_left_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner (a • p) q = a * c.inner p q := by
  simpa using c.smul_left p q a

private theorem bracketFischerCore_smul_right_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner p (a • q) = a * c.inner p q := by
  rw [bracketFischerCore_inner_comm_metriccodes2_9c41043c,
    bracketFischerCore_smul_left_metriccodes2_9c41043c,
    bracketFischerCore_inner_comm_metriccodes2_9c41043c c q p]

theorem weightedRootBracketBoundary_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner
        (weightedRootBracketBoundary n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        p (weightedRootBracketCoboundary n lam k q) := by
  classical
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  simp_rw [weightedRootBracketBoundary_apply,
    weightedRootBracketCoboundary_apply]
  calc
    _ = ∑ T : AdmissibleRootWedge lam k,
        ∑ S : AdmissibleRootWedge lam (k + 1),
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
            (if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
             else rootBracketBoundaryCoefficient S.val T.val •
               weightedRootBracketEdge n lam S T h (p S)) (q T) := by
          apply Finset.sum_congr rfl
          intro T _
          exact bracketFischerCore_sum_left_metriccodes2_9c41043c
            (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T))
            (fun S : AdmissibleRootWedge lam (k + 1) =>
              if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
              else rootBracketBoundaryCoefficient S.val T.val •
                weightedRootBracketEdge n lam S T h (p S)) (q T)
    _ = ∑ S : AdmissibleRootWedge lam (k + 1),
        ∑ T : AdmissibleRootWedge lam k,
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
            (if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
             else rootBracketBoundaryCoefficient S.val T.val •
               weightedRootBracketEdge n lam S T h (p S)) (q T) := by
          rw [Finset.sum_comm]
    _ = ∑ S : AdmissibleRootWedge lam (k + 1),
        ∑ T : AdmissibleRootWedge lam k,
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
            (p S)
            (if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
             else rootBracketBoundaryCoefficient S.val T.val •
               weightedRootBracketEdgeAdjoint n lam S T h (q T)) := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro T _
          split_ifs with h
          · exact
              (bracketFischerCore_zero_left_metriccodes2_9c41043c
                (jointHarmonicWeightFischerCore n
                  (rootWedgeWeight lam T)) (q T)).trans
                (bracketFischerCore_zero_right_metriccodes2_9c41043c
                  (jointHarmonicWeightFischerCore n
                    (rootWedgeWeight lam S)) (p S)).symm
          · calc
              _ = rootBracketBoundaryCoefficient S.val T.val *
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam T)).inner
                        (weightedRootBracketEdge n lam S T h (p S))
                        (q T) :=
                  bracketFischerCore_smul_left_metriccodes2_9c41043c
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam T))
                    (rootBracketBoundaryCoefficient S.val T.val)
                    (weightedRootBracketEdge n lam S T h (p S)) (q T)
              _ = rootBracketBoundaryCoefficient S.val T.val *
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam S)).inner
                        (p S)
                        (weightedRootBracketEdgeAdjoint n lam S T h
                          (q T)) :=
                  congrArg
                    (fun x : ℝ =>
                      rootBracketBoundaryCoefficient S.val T.val * x)
                    (weightedRootBracketEdge_fischer_adjoint
                      lam S T h (p S) (q T))
              _ = _ :=
                  (bracketFischerCore_smul_right_metriccodes2_9c41043c
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam S))
                    (rootBracketBoundaryCoefficient S.val T.val)
                    (p S)
                    (weightedRootBracketEdgeAdjoint n lam S T h
                      (q T))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      exact (bracketFischerCore_sum_right_metriccodes2_9c41043c
        (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
        (p S)
        (fun T : AdmissibleRootWedge lam k =>
          if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
          else rootBracketBoundaryCoefficient S.val T.val •
            weightedRootBracketEdgeAdjoint n lam S T h (q T))).symm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedRootBracketCoboundary_apply_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedRootBracketCoboundary n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ T : AdmissibleRootWedge lam k,
          rootBracketBoundaryCoefficient S.val T.val •
            ((f T).val : PolynomialSpace r n) := by
  classical
  rw [weightedRootBracketCoboundary_apply]
  change
    (↑(∑ T : AdmissibleRootWedge lam k,
      if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
      else rootBracketBoundaryCoefficient S.val T.val •
        weightedRootBracketEdgeAdjoint n lam S T h (f T)) :
      PolynomialSpace r n) = _
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ T : AdmissibleRootWedge lam k,
          if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
          else rootBracketBoundaryCoefficient S.val T.val •
            weightedRootBracketEdgeAdjoint n lam S T h (f T)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro T _
  split_ifs with h
  · simp [h]
  · change
      rootBracketBoundaryCoefficient S.val T.val •
        (((weightedRootBracketEdgeAdjoint n lam S T h (f T)).val :
          youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
          PolynomialSpace r n) = _
    rw [weightedRootBracketEdgeAdjoint_coe]

end

noncomputable section

set_option autoImplicit false

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

theorem actualExteriorRootContraction_creation_creation_contraction_anticommute
    (a b c d : ι) :
    actualExteriorRootContraction M a *
          (actualExteriorRootCreation M b *
            (actualExteriorRootCreation M c *
              actualExteriorRootContraction M d)) +
        (actualExteriorRootCreation M b *
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d)) *
          actualExteriorRootContraction M a =
      (if a = b then
        actualExteriorRootCreation M c *
          actualExteriorRootContraction M d else 0) -
      (if a = c then
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M d else 0) := by
  have hab := actualExteriorRootContraction_creation_anticommute
    (M := M) a b
  have hac := actualExteriorRootContraction_creation_anticommute
    (M := M) a c
  have had := actualExteriorRootContraction_anticommute
    (M := M) a d
  calc
    _ =
        (actualExteriorRootContraction M a *
          actualExteriorRootCreation M b +
          actualExteriorRootCreation M b *
            actualExteriorRootContraction M a) *
            actualExteriorRootCreation M c *
              actualExteriorRootContraction M d -
        actualExteriorRootCreation M b *
          (actualExteriorRootContraction M a *
            actualExteriorRootCreation M c +
            actualExteriorRootCreation M c *
              actualExteriorRootContraction M a) *
              actualExteriorRootContraction M d +
        actualExteriorRootCreation M b *
          actualExteriorRootCreation M c *
          (actualExteriorRootContraction M a *
            actualExteriorRootContraction M d +
            actualExteriorRootContraction M d *
              actualExteriorRootContraction M a) := by
          noncomm_ring
    _ = _ := by
      rw [hab, hac, had]
      split_ifs <;> simp

theorem actualExteriorRootContraction_creation_contraction_contraction_anticommute
    (a b c d : ι) :
    actualExteriorRootContraction M a *
          (actualExteriorRootCreation M b *
            (actualExteriorRootContraction M c *
              actualExteriorRootContraction M d)) +
        (actualExteriorRootCreation M b *
          (actualExteriorRootContraction M c *
            actualExteriorRootContraction M d)) *
          actualExteriorRootContraction M a =
      if a = b then
        actualExteriorRootContraction M c *
          actualExteriorRootContraction M d else 0 := by
  have hab := actualExteriorRootContraction_creation_anticommute
    (M := M) a b
  have hac := actualExteriorRootContraction_anticommute
    (M := M) a c
  have had := actualExteriorRootContraction_anticommute
    (M := M) a d
  calc
    _ =
        (actualExteriorRootContraction M a *
          actualExteriorRootCreation M b +
          actualExteriorRootCreation M b *
            actualExteriorRootContraction M a) *
            actualExteriorRootContraction M c *
              actualExteriorRootContraction M d -
        actualExteriorRootCreation M b *
          (actualExteriorRootContraction M a *
            actualExteriorRootContraction M c +
            actualExteriorRootContraction M c *
              actualExteriorRootContraction M a) *
              actualExteriorRootContraction M d +
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M c *
          (actualExteriorRootContraction M a *
            actualExteriorRootContraction M d +
            actualExteriorRootContraction M d *
              actualExteriorRootContraction M a) := by
          noncomm_ring
    _ = _ := by
      rw [hab, hac, had]
      split_ifs <;> simp

def actualExteriorRootBracketCoboundary [Fintype ι]
    (structureConstant : ι → ι → ι → ℝ) :
    Module.End ℝ (Finset ι → M) :=
  ∑ b : ι, ∑ c : ι, ∑ d : ι,
    structureConstant b c d •
      (actualExteriorRootCreation M b *
        (actualExteriorRootCreation M c *
          actualExteriorRootContraction M d))

theorem actualExteriorRootContraction_bracketCoboundary_anticommute
    [Fintype ι]
    (structureConstant : ι → ι → ι → ℝ) (a : ι) :
    actualExteriorRootContraction M a *
          actualExteriorRootBracketCoboundary
            (M := M) structureConstant +
        actualExteriorRootBracketCoboundary
          (M := M) structureConstant *
            actualExteriorRootContraction M a =
      (∑ c : ι, ∑ d : ι,
        structureConstant a c d •
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d)) -
        (∑ b : ι, ∑ d : ι,
          structureConstant b a d •
            (actualExteriorRootCreation M b *
              actualExteriorRootContraction M d)) := by
  classical
  unfold actualExteriorRootBracketCoboundary
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  simp_rw [← Finset.sum_add_distrib, ← smul_add,
    actualExteriorRootContraction_creation_creation_contraction_anticommute,
    smul_sub, Finset.sum_sub_distrib]
  simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

abbrev FullRootExteriorPolynomialChain (r n : ℕ) :=
  Finset (PositiveRoot r) → PolynomialSpace r n

def fullRootExteriorPolynomialAction (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) where
  toFun f S := positiveRootOperator n α (f S)
  map_add' f g := by
    funext S
    exact (positiveRootOperator n α).map_add (f S) (g S)
  map_smul' c f := by
    funext S
    exact (positiveRootOperator n α).map_smul c (f S)

@[simp] theorem fullRootExteriorPolynomialAction_apply
    {r n : ℕ} (α : PositiveRoot r)
    (f : FullRootExteriorPolynomialChain r n)
    (S : Finset (PositiveRoot r)) :
    fullRootExteriorPolynomialAction r n α f S =
      positiveRootOperator n α (f S) := rfl

theorem fullRootExteriorPolynomialAction_contraction_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n α *
        actualExteriorRootContraction (PolynomialSpace r n) β =
      actualExteriorRootContraction (PolynomialSpace r n) β *
        fullRootExteriorPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorPolynomialAction_apply,
    actualExteriorRootContraction_apply]
  split_ifs <;> simp

theorem fullRootExteriorPolynomialAction_creation_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n α *
        actualExteriorRootCreation (PolynomialSpace r n) β =
      actualExteriorRootCreation (PolynomialSpace r n) β *
        fullRootExteriorPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorPolynomialAction_apply,
    actualExteriorRootCreation_apply]
  split_ifs <;> simp

theorem fullRootExteriorPolynomialAction_commutator
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n α *
        fullRootExteriorPolynomialAction r n β -
      fullRootExteriorPolynomialAction r n β *
        fullRootExteriorPolynomialAction r n α =
      ∑ γ : PositiveRoot r,
        rootStructureConstant α β γ •
          fullRootExteriorPolynomialAction r n γ := by
  classical
  apply LinearMap.ext
  intro f
  funext S
  simp only [LinearMap.sub_apply, Module.End.mul_apply,
    fullRootExteriorPolynomialAction_apply]
  change
    positiveRootOperator n α (positiveRootOperator n β (f S)) -
      positiveRootOperator n β (positiveRootOperator n α (f S)) =
      (∑ γ : PositiveRoot r,
        rootStructureConstant α β γ •
          fullRootExteriorPolynomialAction r n γ) f S
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,
    fullRootExteriorPolynomialAction_apply, Pi.smul_apply]
  simpa [LinearMap.sub_apply, LinearMap.comp_apply] using
    LinearMap.congr_fun (positiveRootOperator_commutator α β) (f S)

theorem actualExteriorRootContraction_mul_self_zero
    {r n : ℕ} (α : PositiveRoot r) :
    actualExteriorRootContraction (PolynomialSpace r n) α *
        actualExteriorRootContraction (PolynomialSpace r n) α = 0 := by
  classical
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply]
  by_cases h : α ∈ S <;>
    simp [actualExteriorRootContraction_apply, h]

def fullRootExteriorActionAtom (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  fullRootExteriorPolynomialAction r n α *
    actualExteriorRootContraction (PolynomialSpace r n) α

def fullRootExteriorAction (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, fullRootExteriorActionAtom r n α

def fullRootExteriorBracketAtom (r n : ℕ)
    (α β γ : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  actualExteriorRootCreation (PolynomialSpace r n) γ *
    (actualExteriorRootContraction (PolynomialSpace r n) β *
      actualExteriorRootContraction (PolynomialSpace r n) α)

def fullRootExteriorBracket (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) := by
  classical
  exact ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    if α < β then
      ∑ γ : PositiveRoot r,
        rootStructureConstant α β γ •
          fullRootExteriorBracketAtom r n α β γ
    else 0

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootPolynomialChainZeroExtension (r n k : ℕ) :
    RootPolynomialChain r n k →ₗ[ℝ]
      (Finset (PositiveRoot r) → PolynomialSpace r n) := by
  classical
  refine
    { toFun := fun f S =>
        if h : S.card = k then f ⟨S, h⟩ else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext S
    by_cases h : S.card = k <;> simp [h]
  · intro c f
    funext S
    by_cases h : S.card = k <;> simp [h]

@[simp] theorem rootPolynomialChainZeroExtension_apply {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) :
    rootPolynomialChainZeroExtension r n k f S =
      if h : S.card = k then f ⟨S, h⟩ else 0 := by
  classical
  rfl

@[simp] theorem rootPolynomialChainZeroExtension_wedge {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : RootWedge r k) :
    rootPolynomialChainZeroExtension r n k f S.val = f S := by
  classical
  simp [rootPolynomialChainZeroExtension_apply, S.property]

theorem rootPolynomialChainZeroExtension_of_card_ne {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) (h : S.card ≠ k) :
    rootPolynomialChainZeroExtension r n k f S = 0 := by
  simp [rootPolynomialChainZeroExtension_apply, h]

theorem rootActionBoundary_eq_exteriorContraction_zeroExtension
    {r n k : ℕ}
    (f : RootPolynomialChain r n (k + 1))
    (T : RootWedge r k) :
    rootActionBoundary r n k f T =
      ∑ α : PositiveRoot r,
        positiveRootOperator n α
          (actualExteriorRootContraction (PolynomialSpace r n) α
            (rootPolynomialChainZeroExtension r n (k + 1) f) T.val) := by
  classical
  rw [rootActionBoundary_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ T.val
  · simp [actualExteriorRootContraction_apply, hα]
  · have hcard : (insert α T.val).card = k + 1 := by
      simp [hα, T.property]
    have hwedge : rootWedgeInsert T α hα =
        (⟨insert α T.val, hcard⟩ : RootWedge r (k + 1)) := by
      apply Subtype.ext
      rfl
    simp only [hα, ↓reduceDIte, actualExteriorRootContraction_apply,
      ↓reduceIte, rootPolynomialChainZeroExtension_apply,
      map_smul]
    split_ifs with hcard'
    · convert congrArg
        (fun p : PolynomialSpace r n =>
          realExteriorRootSign (insert α T.val) α •
            positiveRootOperator n α p)
        (congrArg f hwedge) using 1
      congr 2
      · ext x
        simp
      · congr 1
        apply Subtype.ext
        ext x
        simp
    · exfalso
      apply hcard'
      simp [hα, T.property]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootWedgeErase {r k : ℕ}
    (S : RootWedge r (k + 1)) (α : PositiveRoot r)
    (hα : α ∈ S.val) : RootWedge r k := by
  refine ⟨S.val.erase α, ?_⟩
  rw [Finset.card_erase_of_mem hα, S.property]
  omega

@[simp] theorem rootWedgeErase_val {r k : ℕ}
    (S : RootWedge r (k + 1)) (α : PositiveRoot r)
    (hα : α ∈ S.val) :
    (rootWedgeErase S α hα).val = S.val.erase α := rfl

def rootActionCoboundary (r n k : ℕ) :
    RootPolynomialChain r n k →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) := by
  classical
  exact LinearMap.pi fun S =>
    ∑ α : PositiveRoot r,
      if hα : α ∈ S.val then
        realExteriorRootSign S.val α •
          (positiveRootUpperOperator n α).comp
            (LinearMap.proj (rootWedgeErase S α hα))
      else 0

@[simp] theorem rootActionCoboundary_apply {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    rootActionCoboundary r n k f S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val then
          realExteriorRootSign S.val α •
            positiveRootUpperOperator n α
              (f (rootWedgeErase S α hα))
        else 0 := by
  classical
  change
    (∑ α : PositiveRoot r,
      if hα : α ∈ S.val then
        realExteriorRootSign S.val α •
          (positiveRootUpperOperator n α).comp
            (LinearMap.proj (rootWedgeErase S α hα))
      else 0) f = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα <;> simp

def rootBracketCoboundary (r n k : ℕ) :
    RootPolynomialChain r n k →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) :=
  LinearMap.pi fun S =>
    ∑ T : RootWedge r k,
      rootBracketBoundaryCoefficient S T •
        (LinearMap.proj T :
          RootPolynomialChain r n k →ₗ[ℝ] PolynomialSpace r n)

@[simp] theorem rootBracketCoboundary_apply {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    rootBracketCoboundary r n k f S =
      ∑ T : RootWedge r k,
        rootBracketBoundaryCoefficient S T • f T := by
  classical
  simp [rootBracketCoboundary]

theorem rootJointHarmonicPolynomialInclusion_bracketCoboundary_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (weightedRootBracketCoboundary n lam k) =
      (rootBracketCoboundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam k) := by
  classical
  apply LinearMap.ext
  intro f
  funext S
  simp only [LinearMap.comp_apply]
  let P : RootWedge r k → Prop :=
    fun T => ∀ i, 0 ≤ signedRootWeight lam T.val i
  let F : RootWedge r k → PolynomialSpace r n :=
    fun T =>
      if h : P T then
        rootBracketBoundaryCoefficient S T •
          ((f (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
            PolynomialSpace r n)
      else 0
  by_cases hS : ∀ i, 0 ≤ signedRootWeight lam S.val i
  · let U : AdmissibleRootWedge lam (k + 1) := ⟨S, hS⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedRootBracketCoboundary n lam k f
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hS, weightedRootBracketCoboundary_apply_coe,
      rootBracketCoboundary_apply]
    have hleft :
        (∑ T : AdmissibleRootWedge lam k,
          rootBracketBoundaryCoefficient
            (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1)).val T.val •
              ((f T).val : PolynomialSpace r n)) =
          ∑ T : {T : RootWedge r k // P T}, F T.val := by
      apply Finset.sum_congr rfl
      intro T _
      simp [F, P, T.property]
    rw [hleft]
    change
      (∑ T : {T : RootWedge r k // P T}, F T.val) =
        ∑ T : RootWedge r k,
          rootBracketBoundaryCoefficient S T •
            rootJointHarmonicPolynomialInclusion n lam k f T
    calc
      (∑ T : {T : RootWedge r k // P T}, F T.val) =
          ∑ T ∈ Finset.univ.filter P, F T :=
        (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm
      _ = ∑ T : RootWedge r k, F T := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro T _
        by_cases hT : P T
        · rw [if_pos hT]
        · rw [if_neg hT]
          simp [F, hT]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases hT : P T
        · change
            (if h : P T then
              rootBracketBoundaryCoefficient S T •
                ((f (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
                  PolynomialSpace r n)
            else 0) =
              rootBracketBoundaryCoefficient S T •
                (if h : P T then
                  ((f (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
                    PolynomialSpace r n)
                else 0)
          simp only [dif_pos hT]
        · simp [F, rootJointHarmonicPolynomialInclusion, P, hT]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedRootBracketCoboundary n lam k f
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_neg hS, rootBracketCoboundary_apply]
    symm
    apply Finset.sum_eq_zero
    intro T _
    by_cases hT : ∀ i, 0 ≤ signedRootWeight lam T.val i
    · have hcoeff : rootBracketBoundaryCoefficient S T = 0 := by
        by_contra hnonzero
        apply hS
        intro i
        rw [signedRootWeight_eq_of_bracketBoundaryCoefficient_ne_zero
          lam S T hnonzero i]
        exact hT i
      simp [hcoeff]
    · simp [rootJointHarmonicPolynomialInclusion, hT]

theorem upperRootOperator_eq_zero_of_inadmissible_insert
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hbad : ¬ ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    polarization r n (positiveRootFirst α) (positiveRootSecond α)
      (p.val : PolynomialSpace r n) = 0 := by
  classical
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  have hins := signedRootWeight_insert lam T.val.val α hα i
  have hsource := T.property i
  have hsecond : i = positiveRootSecond α := by
    by_contra hne
    have hcharge : 0 ≤ rootCharge α i := by
      by_cases hfirst : i = positiveRootFirst α
      · simp [rootCharge, hfirst]
      · simp [rootCharge, hfirst, hne]
    omega
  subst i
  rw [rootCharge_second] at hins
  have hdegree :
      rootWedgeWeight lam T (positiveRootSecond α) = 0 := by
    have hcast := rootWedgeWeight_cast lam T (positiveRootSecond α)
    omega
  exact youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
    (rootWedgeWeight lam T) p.val
    (positiveRootFirst α) (positiveRootSecond α) hdegree

theorem positiveRootUpperOperator_eq_zero_of_inadmissible_target
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : RootWedge r (k + 1))
    (hS : ¬ ∀ i, 0 ≤ signedRootWeight lam S.val i)
    (α : PositiveRoot r) (hα : α ∈ S.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (⟨rootWedgeErase S α hα, hadm⟩ :
          AdmissibleRootWedge lam k))) :
    positiveRootUpperOperator n α
      (p.val : PolynomialSpace r n) = 0 := by
  let T : AdmissibleRootWedge lam k :=
    ⟨rootWedgeErase S α hα, hadm⟩
  have hnot : α ∉ T.val.val := by
    change α ∉ S.val.erase α
    simp
  have hbad : ¬ ∀ i,
      0 ≤ signedRootWeight lam (insert α T.val.val) i := by
    intro hgood
    apply hS
    simpa [T, Finset.insert_erase hα] using hgood
  exact upperRootOperator_eq_zero_of_inadmissible_insert
    lam T α hnot hbad p

theorem rootActionCoboundary_eq_exteriorCreation_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    rootActionCoboundary r n k f S =
      ∑ α : PositiveRoot r,
        positiveRootUpperOperator n α
          (actualExteriorRootCreation (PolynomialSpace r n) α
            (rootPolynomialChainZeroExtension r n k f) S.val) := by
  classical
  rw [rootActionCoboundary_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val
  · have hcard : (S.val.erase α).card = k := by
      rw [Finset.card_erase_of_mem hα, S.property]
      omega
    have hwedge : rootWedgeErase S α hα =
        (⟨S.val.erase α, hcard⟩ : RootWedge r k) := by
      apply Subtype.ext
      rfl
    simp only [hα, ↓reduceDIte, actualExteriorRootCreation_apply,
      ↓reduceIte, rootPolynomialChainZeroExtension_apply,
      map_smul]
    split_ifs with hcard'
    · congr 2
      apply congrArg f
      apply Subtype.ext
      ext x
      simp
    · exfalso
      apply hcard'
      convert hcard using 1
      congr 1
      ext x
      simp
  · simp [actualExteriorRootCreation_apply, hα]

def fullRootExteriorUpperPolynomialAction (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (Finset (PositiveRoot r) → PolynomialSpace r n) where
  toFun f S := positiveRootUpperOperator n α (f S)
  map_add' f g := by
    funext S
    exact (positiveRootUpperOperator n α).map_add (f S) (g S)
  map_smul' c f := by
    funext S
    exact (positiveRootUpperOperator n α).map_smul c (f S)

@[simp] theorem fullRootExteriorUpperPolynomialAction_apply
    {r n : ℕ} (α : PositiveRoot r)
    (f : Finset (PositiveRoot r) → PolynomialSpace r n)
    (S : Finset (PositiveRoot r)) :
    fullRootExteriorUpperPolynomialAction r n α f S =
      positiveRootUpperOperator n α (f S) := rfl

def fullRootExteriorActionCoboundary (r n : ℕ) :
    Module.End ℝ (Finset (PositiveRoot r) → PolynomialSpace r n) :=
  ∑ α : PositiveRoot r,
    fullRootExteriorUpperPolynomialAction r n α *
      actualExteriorRootCreation (PolynomialSpace r n) α

theorem rootActionCoboundary_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n k) :
    rootPolynomialChainZeroExtension r n (k + 1)
        (rootActionCoboundary r n k f) =
      fullRootExteriorActionCoboundary r n
        (rootPolynomialChainZeroExtension r n k f) := by
  classical
  funext S
  by_cases hcard : S.card = k + 1
  · let W : RootWedge r (k + 1) := ⟨S, hcard⟩
    change
      rootPolynomialChainZeroExtension r n (k + 1)
          (rootActionCoboundary r n k f) W.val =
        fullRootExteriorActionCoboundary r n
          (rootPolynomialChainZeroExtension r n k f) W.val
    rw [rootPolynomialChainZeroExtension_wedge,
      rootActionCoboundary_eq_exteriorCreation_zeroExtension]
    simp only [fullRootExteriorActionCoboundary,
      LinearMap.sum_apply, Finset.sum_apply,
      fullRootExteriorUpperPolynomialAction_apply,
      Module.End.mul_apply]
  · rw [rootPolynomialChainZeroExtension_of_card_ne _ S hcard]
    unfold fullRootExteriorActionCoboundary
    rw [LinearMap.sum_apply, Finset.sum_apply]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro α _
    simp only [Module.End.mul_apply,
      fullRootExteriorUpperPolynomialAction_apply,
      actualExteriorRootCreation_apply]
    by_cases hα : α ∈ S
    · rw [if_pos hα, map_smul]
      simp only [rootPolynomialChainZeroExtension_apply]
      split_ifs with he
      · exfalso
        apply hcard
        have hc : (S.erase α).card + 1 = S.card :=
          Finset.card_erase_add_one hα
        have he' : (S.erase α).card = k := by
          convert he using 1
          congr 1
          ext x
          simp
        omega
      · simp
    · simp [hα]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonicPolynomialInclusion_actionCoboundary_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (weightedExteriorActionCoboundary n lam k) =
      (rootActionCoboundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam k) := by
  classical
  apply LinearMap.ext
  intro q
  funext S
  simp only [LinearMap.comp_apply]
  by_cases hS : ∀ i, 0 ≤ signedRootWeight lam S.val i
  · let U : AdmissibleRootWedge lam (k + 1) := ⟨S, hS⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedExteriorActionCoboundary n lam k q
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hS, weightedExteriorActionCoboundary_apply_erase_coe,
      rootActionCoboundary_apply]
    apply Finset.sum_congr rfl
    intro α _
    by_cases hα : α ∈ S.val
    · simp only [hα, ↓reduceDIte]
      split_ifs with hadm
      · have hadm' : ∀ i,
            0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i := by
          simpa [rootWedgeErase] using hadm
        let T : AdmissibleRootWedge lam k :=
          ⟨rootWedgeErase S α hα, hadm'⟩
        have hT : rootAdmissibleErase lam
              (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1))
              α hα hadm = T := by
          apply Subtype.ext
          apply Subtype.ext
          ext x
          simp [T, rootWedgeErase]
        have hcoeff := congrArg
          (fun V : AdmissibleRootWedge lam k =>
            ((q V).val : PolynomialSpace r n)) hT
        have hincl := rootJointHarmonicPolynomialInclusion_apply_admissible
          lam q T
        change
          realExteriorRootSign S.val α •
            polarization r n (positiveRootFirst α) (positiveRootSecond α)
              (((q (rootAdmissibleErase lam
                (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1))
                α hα hadm)).val :
                youngMultihomogeneousSubmodule n
                  (rootWedgeWeight lam
                    (rootAdmissibleErase lam
                      (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1))
                      α hα hadm))) : PolynomialSpace r n) =
            realExteriorRootSign S.val α •
              positiveRootUpperOperator n α
                (rootJointHarmonicPolynomialInclusion n lam k q T.val)
        rw [hincl, positiveRootUpperOperator_apply, hcoeff]
      · have hadm' : ¬ ∀ i,
            0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i := by
          simpa [rootWedgeErase] using hadm
        have hincl : rootJointHarmonicPolynomialInclusion n lam k q
            (rootWedgeErase S α hα) = 0 := by
          change
            (if h : ∀ i,
                0 ≤ signedRootWeight lam
                  (rootWedgeErase S α hα).val i then
              ((q (⟨rootWedgeErase S α hα, h⟩ :
                AdmissibleRootWedge lam k)).val : PolynomialSpace r n)
            else 0) = 0
          rw [dif_neg hadm']
        rw [hincl, map_zero, smul_zero]
    · simp [hα]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedExteriorActionCoboundary n lam k q
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_neg hS, rootActionCoboundary_apply]
    symm
    apply Finset.sum_eq_zero
    intro α _
    by_cases hα : α ∈ S.val
    · simp only [hα, ↓reduceDIte]
      by_cases hadm : ∀ i,
          0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i
      · have hzero := positiveRootUpperOperator_eq_zero_of_inadmissible_target
          lam S hS α hα hadm
          (q (⟨rootWedgeErase S α hα, hadm⟩ :
            AdmissibleRootWedge lam k))
        let T : AdmissibleRootWedge lam k :=
          ⟨rootWedgeErase S α hα, hadm⟩
        have hincl := rootJointHarmonicPolynomialInclusion_apply_admissible
          lam q T
        change
          realExteriorRootSign S.val α •
            positiveRootUpperOperator n α
              (rootJointHarmonicPolynomialInclusion n lam k q T.val) = 0
        rw [hincl, hzero, smul_zero]
      · have hincl : rootJointHarmonicPolynomialInclusion n lam k q
            (rootWedgeErase S α hα) = 0 := by
          change
            (if h : ∀ i,
                0 ≤ signedRootWeight lam
                  (rootWedgeErase S α hα).val i then
              ((q (⟨rootWedgeErase S α hα, h⟩ :
                AdmissibleRootWedge lam k)).val : PolynomialSpace r n)
            else 0) = 0
          rw [dif_neg hadm]
        rw [hincl, map_zero, smul_zero]
    · simp [hα]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionHodge_eq_diagonal_add_offDiagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (weightedExteriorActionCoboundary n lam k).comp
        (weightedExteriorActionDifferential n lam k) +
      (weightedExteriorActionDifferential n lam (k + 1)).comp
        (weightedExteriorActionCoboundary n lam (k + 1)) =
      rootJointHarmonicHodgeDiagonal n lam (k + 1) +
        rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) := by
  apply LinearMap.ext
  intro f
  funext S
  apply Subtype.ext
  apply Subtype.ext
  change
    (((((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      (((rootJointHarmonicHodgeDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) +
      (((rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n)
  rw [weightedExteriorActionHodge_apply_coe_eq_hodgeDiagonal_add_offDiagonal,
    rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialChainZeroExtension_eq_sum_single
    {r n k : ℕ} (f : RootPolynomialChain r n k) :
    rootPolynomialChainZeroExtension r n k f =
      ∑ S : RootWedge r k,
        (Pi.single S.val (f S) :
          Finset (PositiveRoot r) → PolynomialSpace r n) := by
  classical
  funext U
  by_cases hU : U.card = k
  · let W : RootWedge r k := ⟨U, hU⟩
    have hmem (S : RootWedge r k) : U = S.val ↔ S = W := by
      constructor
      · intro h
        apply Subtype.ext
        exact h.symm
      · intro h
        cases h
        rfl
    simp [rootPolynomialChainZeroExtension_apply, hU,
      Pi.single_apply, hmem, W]
  · have hne (S : RootWedge r k) : S.val ≠ U := by
      intro h
      apply hU
      rw [← h]
      exact S.property
    simp [rootPolynomialChainZeroExtension_apply, hU,
      Pi.single_apply, hne]

theorem rootExteriorBracketAtom_support_iff
    {ι : Type*} [LinearOrder ι]
    (S T : Finset ι) (α β γ : ι) :
    (γ ∈ T ∧ β ∉ T.erase γ ∧
      α ∉ insert β (T.erase γ) ∧
      insert α (insert β (T.erase γ)) = S) ↔
      (α ∈ S ∧ β ∈ S.erase α ∧
        γ ∉ (S.erase α).erase β ∧
        T = insert γ ((S.erase α).erase β)) := by
  classical
  constructor
  · rintro ⟨hγ, hβ, hα, hS⟩
    have hSα : S.erase α = insert β (T.erase γ) := by
      rw [← hS, Finset.erase_insert hα]
    have hSαβ : (S.erase α).erase β = T.erase γ := by
      rw [hSα, Finset.erase_insert hβ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hS]
      simp
    · rw [hSα]
      simp
    · rw [hSαβ]
      simp
    · rw [hSαβ, Finset.insert_erase hγ]
  · rintro ⟨hα, hβ, hγ, hT⟩
    have hTγ : T.erase γ = (S.erase α).erase β := by
      rw [hT, Finset.erase_insert hγ]
    have hTγβ : insert β (T.erase γ) = S.erase α := by
      rw [hTγ, Finset.insert_erase hβ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hT]
      simp
    · rw [hTγ]
      simp
    · rw [hTγβ]
      simp
    · rw [hTγβ, Finset.insert_erase hα]

theorem fullRootExteriorAction_zeroExtension_apply
    {r n k : ℕ}
    (f : RootPolynomialChain r n (k + 1))
    (T : RootWedge r k) :
    fullRootExteriorAction r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) T.val =
      rootActionBoundary r n k f T := by
  classical
  rw [rootActionBoundary_eq_exteriorContraction_zeroExtension]
  simp [fullRootExteriorAction, fullRootExteriorActionAtom,
    fullRootExteriorPolynomialAction_apply, Module.End.mul_apply]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem rootStructureConstant_coboundaryIncidence_swap
    {r : ℕ} (a : PositiveRoot r) :
    (∑ b : PositiveRoot r, ∑ d : PositiveRoot r,
      rootStructureConstant b a d •
        (actualExteriorRootCreation M b *
          actualExteriorRootContraction M d)) =
      -(∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
        rootStructureConstant a c d •
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d)) := by
  classical
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [rootStructureConstant_swap a b d]
  exact neg_smul (rootStructureConstant a b d)
    (actualExteriorRootCreation M b * actualExteriorRootContraction M d)

def actualOrderedRootBracketCoboundary {r : ℕ} :
    Module.End ℝ (Finset (PositiveRoot r) → M) :=
  ((2 : ℝ)⁻¹) •
    actualExteriorRootBracketCoboundary (M := M)
      (rootStructureConstant (r := r))

theorem actualExteriorRootContraction_orderedBracketCoboundary_anticommute
    {r : ℕ} (a : PositiveRoot r) :
    actualExteriorRootContraction M a *
          (actualOrderedRootBracketCoboundary (M := M) (r := r)) +
        (actualOrderedRootBracketCoboundary (M := M) (r := r)) *
          actualExteriorRootContraction M a =
      ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
        rootStructureConstant a c d •
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d) := by
  classical
  let Z : Module.End ℝ (Finset (PositiveRoot r) → M) :=
    ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
      rootStructureConstant a c d •
        (actualExteriorRootCreation M c *
          actualExteriorRootContraction M d)
  calc
    _ = ((2 : ℝ)⁻¹) •
          (actualExteriorRootContraction M a *
              actualExteriorRootBracketCoboundary (M := M)
                (rootStructureConstant (r := r)) +
            actualExteriorRootBracketCoboundary (M := M)
                (rootStructureConstant (r := r)) *
              actualExteriorRootContraction M a) := by
          unfold actualOrderedRootBracketCoboundary
          rw [mul_smul_comm, smul_mul_assoc, smul_add]
    _ = ((2 : ℝ)⁻¹) • (Z - -Z) := by
          rw [actualExteriorRootContraction_bracketCoboundary_anticommute,
            rootStructureConstant_coboundaryIncidence_swap]
    _ = Z := by
          rw [sub_neg_eq_add, ← two_smul ℝ Z, smul_smul]
          norm_num
    _ = _ := rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootJointHarmonicBracketActionMixed {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  (weightedRootBracketCoboundary n lam k).comp
      (weightedExteriorActionDifferential n lam k) +
    (weightedExteriorActionDifferential n lam (k + 1)).comp
      (weightedRootBracketCoboundary n lam (k + 1))

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

def rootPolynomialBracketActionMixed (r n k : ℕ) :
    RootPolynomialChain r n (k + 1) →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) :=
  (rootBracketCoboundary r n k).comp (rootActionBoundary r n k) +
    (rootActionBoundary r n (k + 1)).comp
      (rootBracketCoboundary r n (k + 1))

theorem rootJointHarmonicPolynomialInclusion_bracketActionMixed_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (rootJointHarmonicBracketActionMixed n lam k) =
      (rootPolynomialBracketActionMixed r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  apply LinearMap.ext
  intro f
  have hfirst := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_bracketCoboundary_intertwines
      (n := n) (k := k) lam)
    (weightedExteriorActionDifferential n lam k f)
  have hsecond := congrArg (rootBracketCoboundary r n k)
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_action_intertwines
        (n := n) (k := k) lam) f)
  have hthird := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_action_intertwines
      (n := n) (k := k + 1) lam)
    (weightedRootBracketCoboundary n lam (k + 1) f)
  have hfourth := congrArg (rootActionBoundary r n (k + 1))
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_bracketCoboundary_intertwines
        (n := n) (k := k + 1) lam) f)
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (weightedRootBracketCoboundary n lam k
          (weightedExteriorActionDifferential n lam k f) +
          weightedExteriorActionDifferential n lam (k + 1)
            (weightedRootBracketCoboundary n lam (k + 1) f)) =
      rootBracketCoboundary r n k
          (rootActionBoundary r n k
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f)) +
        rootActionBoundary r n (k + 1)
          (rootBracketCoboundary r n (k + 1)
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f))
  rw [map_add]
  exact congrArg₂ (· + ·) (hfirst.trans hsecond) (hthird.trans hfourth)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootStructureConstant_output_eq_right_zero {r : ℕ}
    (γ α : PositiveRoot r) : rootStructureConstant γ α α = 0 := by
  by_contra h
  rcases (rootStructureConstant_ne_zero_iff γ α α).mp h with
    ⟨hjoin, hout⟩ | ⟨hjoin, hout⟩
  · have hsecond : α.val.2 = γ.val.2 := by
      simpa using congrArg
        (fun z : Fin (r + 1) × Fin (r + 1) => z.2) hout
    have hγ := γ.property
    omega
  · have hfirst : α.val.1 = γ.val.1 := by
      simpa using congrArg
        (fun z : Fin (r + 1) × Fin (r + 1) => z.1) hout
    have hγ := γ.property
    omega

theorem fullRootExteriorPolynomialAction_orderedBracketCoboundary_commute
    {r n : ℕ} (γ : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n γ *
        actualOrderedRootBracketCoboundary
          (M := PolynomialSpace r n) (r := r) =
      actualOrderedRootBracketCoboundary
          (M := PolynomialSpace r n) (r := r) *
        fullRootExteriorPolynomialAction r n γ := by
  classical
  unfold actualOrderedRootBracketCoboundary
    actualExteriorRootBracketCoboundary
  simp_rw [mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  apply congrArg (fun z => ((2 : ℝ)⁻¹) • z)
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro δ _
  rw [mul_smul_comm, smul_mul_assoc]
  apply congrArg (fun z => rootStructureConstant α β δ • z)
  have hα := fullRootExteriorPolynomialAction_creation_commute
    (n := n) γ α
  have hβ := fullRootExteriorPolynomialAction_creation_commute
    (n := n) γ β
  have hδ := fullRootExteriorPolynomialAction_contraction_commute
    (n := n) γ δ
  calc
    _ = (fullRootExteriorPolynomialAction r n γ *
          actualExteriorRootCreation (PolynomialSpace r n) α) *
        (actualExteriorRootCreation (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) δ) := by
          noncomm_ring
    _ = (actualExteriorRootCreation (PolynomialSpace r n) α *
          fullRootExteriorPolynomialAction r n γ) *
        (actualExteriorRootCreation (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) δ) := by
          rw [hα]
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        (fullRootExteriorPolynomialAction r n γ *
          actualExteriorRootCreation (PolynomialSpace r n) β) *
          actualExteriorRootContraction (PolynomialSpace r n) δ := by
          noncomm_ring
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        (actualExteriorRootCreation (PolynomialSpace r n) β *
          fullRootExteriorPolynomialAction r n γ) *
          actualExteriorRootContraction (PolynomialSpace r n) δ := by
          rw [hβ]
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootCreation (PolynomialSpace r n) β *
        (fullRootExteriorPolynomialAction r n γ *
          actualExteriorRootContraction (PolynomialSpace r n) δ) := by
          noncomm_ring
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootCreation (PolynomialSpace r n) β *
        (actualExteriorRootContraction (PolynomialSpace r n) δ *
          fullRootExteriorPolynomialAction r n γ) := by
          rw [hδ]
    _ = _ := by noncomm_ring

def fullRootExteriorLowerRootStructureIncidence (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r, ∑ γ : PositiveRoot r,
    rootStructureConstant γ α β •
      (fullRootExteriorPolynomialAction r n γ *
        (actualExteriorRootCreation (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β))

theorem fullRootExteriorAction_orderedBracketCoboundary_anticommute
    {r n : ℕ} :
    fullRootExteriorAction r n *
          actualOrderedRootBracketCoboundary
            (M := PolynomialSpace r n) (r := r) +
        actualOrderedRootBracketCoboundary
            (M := PolynomialSpace r n) (r := r) *
          fullRootExteriorAction r n =
      fullRootExteriorLowerRootStructureIncidence r n := by
  classical
  unfold fullRootExteriorAction fullRootExteriorActionAtom
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ γ : PositiveRoot r,
          fullRootExteriorPolynomialAction r n γ *
            (actualExteriorRootContraction (PolynomialSpace r n) γ *
              actualOrderedRootBracketCoboundary
                (M := PolynomialSpace r n) (r := r) +
              actualOrderedRootBracketCoboundary
                (M := PolynomialSpace r n) (r := r) *
                actualExteriorRootContraction (PolynomialSpace r n) γ) := by
          apply Finset.sum_congr rfl
          intro γ _
          have hcomm :=
            fullRootExteriorPolynomialAction_orderedBracketCoboundary_commute
              (n := n) γ
          calc
            _ = fullRootExteriorPolynomialAction r n γ *
                  actualExteriorRootContraction (PolynomialSpace r n) γ *
                    actualOrderedRootBracketCoboundary
                      (M := PolynomialSpace r n) (r := r) +
                (actualOrderedRootBracketCoboundary
                    (M := PolynomialSpace r n) (r := r) *
                  fullRootExteriorPolynomialAction r n γ) *
                    actualExteriorRootContraction (PolynomialSpace r n) γ := by
                  apply congrArg₂ (· + ·) rfl
                  exact (mul_assoc _ _ _).symm
            _ = fullRootExteriorPolynomialAction r n γ *
                  actualExteriorRootContraction (PolynomialSpace r n) γ *
                    actualOrderedRootBracketCoboundary
                      (M := PolynomialSpace r n) (r := r) +
                fullRootExteriorPolynomialAction r n γ *
                  actualOrderedRootBracketCoboundary
                    (M := PolynomialSpace r n) (r := r) *
                    actualExteriorRootContraction (PolynomialSpace r n) γ := by
                  rw [← hcomm]
            _ = _ := by noncomm_ring
    _ = ∑ γ : PositiveRoot r, ∑ α : PositiveRoot r,
          ∑ β : PositiveRoot r,
            rootStructureConstant γ α β •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootCreation (PolynomialSpace r n) α *
                  actualExteriorRootContraction (PolynomialSpace r n) β)) := by
          apply Finset.sum_congr rfl
          intro γ _
          rw [actualExteriorRootContraction_orderedBracketCoboundary_anticommute]
          simp_rw [Finset.mul_sum, mul_smul_comm]
    _ = fullRootExteriorLowerRootStructureIncidence r n := by
          unfold fullRootExteriorLowerRootStructureIncidence
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.sum_comm]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

section LowerStructureAtom

local instance positiveRootLowerIncidenceDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

end LowerStructureAtom

theorem rootJointHarmonicActionLowerRootStructureCross_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionLowerRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant α γ β = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant α γ β) •
                  polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionLowerRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapLowerStructureEdge_coe]
    · simp
  · simp

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem rootVectorBracket_single_rootBracket
    {r : ℕ} (α β γ : PositiveRoot r) :
    rootVectorBracket (Finsupp.single α (1 : ℝ)) (rootBracket β γ) =
      ∑ δ : PositiveRoot r,
        rootStructureConstant β γ δ • rootBracket α δ := by
  classical
  simp [rootVectorBracket, rootBracket, map_sum, map_smul]

theorem rootStructureConstant_jacobi
    {r : ℕ} (α β γ ε : PositiveRoot r) :
    (∑ δ : PositiveRoot r,
        rootStructureConstant β γ δ * rootStructureConstant α δ ε) +
      (∑ δ : PositiveRoot r,
        rootStructureConstant γ α δ * rootStructureConstant β δ ε) +
      (∑ δ : PositiveRoot r,
        rootStructureConstant α β δ * rootStructureConstant γ δ ε) = 0 := by
  have h := rootVectorBracket_jacobi
    (Finsupp.single α (1 : ℝ))
    (Finsupp.single β (1 : ℝ))
    (Finsupp.single γ (1 : ℝ))
  simp only [rootVectorBracket_single_single, one_mul, one_smul] at h
  simp only [rootVectorBracket_single_rootBracket] at h
  have hcoeff := congrArg (fun z : RootVector r => z ε) h
  simpa [Finset.sum_apply, Finsupp.smul_apply, rootBracket_apply] using hcoeff

theorem actualExteriorRootCreation_anticommute
    {ι M : Type*} [LinearOrder ι]
    [AddCommGroup M] [Module ℝ M]
    (a b : ι) :
    actualExteriorRootCreation M a * actualExteriorRootCreation M b +
      actualExteriorRootCreation M b * actualExteriorRootCreation M a = 0 := by
  classical
  ext f S
  change
    actualExteriorRootCreation M a
        (actualExteriorRootCreation M b f) S +
      actualExteriorRootCreation M b
        (actualExteriorRootCreation M a f) S = 0
  by_cases hab : a = b
  · subst b
    by_cases ha : a ∈ S <;>
      simp [actualExteriorRootCreation_apply, ha]
  · have hba : b ≠ a := Ne.symm hab
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have hbErase : b ∈ S.erase a := by simp [hb, hba]
        have haErase : a ∈ S.erase b := by simp [ha, hab]
        have hsign := realExteriorRootSign_erase_anticommute S ha hb hab
        have hset : (S.erase a).erase b = (S.erase b).erase a :=
          Finset.erase_right_comm
        simp only [actualExteriorRootCreation_apply, ha, hb,
          hbErase, haErase, ↓reduceIte, smul_smul]
        rw [hset, hsign, neg_smul]
        exact neg_add_cancel _
      · simp [actualExteriorRootCreation_apply, ha, hb]
    · simp [actualExteriorRootCreation_apply, ha,
        Finset.mem_erase, hba]

end

noncomputable section

set_option autoImplicit false

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

private theorem cubicExteriorExpansion_metriccodes2_a978fd60 {R : Type*} [Ring R]
    (G B A Z F D : R) :
    (G * (B * A)) * (Z * (F * D)) +
      (Z * (F * D)) * (G * (B * A)) =
      G * B * (A * Z + Z * A) * F * D -
      G * (B * Z + Z * B) * A * F * D +
      Z * F * (D * G + G * D) * B * A -
      Z * (F * G + G * F) * D * B * A +
      (G * Z + Z * G) * B * A * F * D +
      Z * G *
        (F * (D * B + B * D) * A -
          (F * B + B * F) * D * A +
          B * F * (D * A + A * D) -
          B * (F * A + A * F) * D) := by
  noncomm_ring

theorem actualExteriorRootCreation_contraction_contraction_cubic_anticommute
    (α β γ δ ε ζ : ι) :
    (actualExteriorRootCreation M γ *
        (actualExteriorRootContraction M β *
          actualExteriorRootContraction M α)) *
      (actualExteriorRootCreation M ζ *
        (actualExteriorRootContraction M ε *
          actualExteriorRootContraction M δ)) +
      (actualExteriorRootCreation M ζ *
        (actualExteriorRootContraction M ε *
          actualExteriorRootContraction M δ)) *
        (actualExteriorRootCreation M γ *
          (actualExteriorRootContraction M β *
            actualExteriorRootContraction M α)) =
      (if α = ζ then
        actualExteriorRootCreation M γ *
          (actualExteriorRootContraction M β *
            (actualExteriorRootContraction M ε *
              actualExteriorRootContraction M δ)) else 0) -
      (if β = ζ then
        actualExteriorRootCreation M γ *
          (actualExteriorRootContraction M α *
            (actualExteriorRootContraction M ε *
              actualExteriorRootContraction M δ)) else 0) +
      (if δ = γ then
        actualExteriorRootCreation M ζ *
          (actualExteriorRootContraction M ε *
            (actualExteriorRootContraction M β *
              actualExteriorRootContraction M α)) else 0) -
      (if ε = γ then
        actualExteriorRootCreation M ζ *
          (actualExteriorRootContraction M δ *
            (actualExteriorRootContraction M β *
              actualExteriorRootContraction M α)) else 0) := by
  let G : Module.End ℝ (Finset ι → M) := actualExteriorRootCreation M γ
  let B : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M β
  let A : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M α
  let Z : Module.End ℝ (Finset ι → M) := actualExteriorRootCreation M ζ
  let F : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M ε
  let D : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M δ
  change
    (G * (B * A)) * (Z * (F * D)) +
      (Z * (F * D)) * (G * (B * A)) =
      (if α = ζ then G * (B * (F * D)) else 0) -
      (if β = ζ then G * (A * (F * D)) else 0) +
      (if δ = γ then Z * (F * (B * A)) else 0) -
      (if ε = γ then Z * (D * (B * A)) else 0)
  have hαζ : A * Z + Z * A = if α = ζ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) α ζ
  have hβζ : B * Z + Z * B = if β = ζ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) β ζ
  have hδγ : D * G + G * D = if δ = γ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) δ γ
  have hεγ : F * G + G * F = if ε = γ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) ε γ
  have hγζ : G * Z + Z * G = 0 :=
    actualExteriorRootCreation_anticommute (M := M) γ ζ
  have hδβ : D * B + B * D = 0 :=
    actualExteriorRootContraction_anticommute (M := M) δ β
  have hεβ : F * B + B * F = 0 :=
    actualExteriorRootContraction_anticommute (M := M) ε β
  have hδα : D * A + A * D = 0 :=
    actualExteriorRootContraction_anticommute (M := M) δ α
  have hεα : F * A + A * F = 0 :=
    actualExteriorRootContraction_anticommute (M := M) ε α
  rw [cubicExteriorExpansion_metriccodes2_a978fd60, hαζ, hβζ, hδγ, hεγ,
    hγζ, hδβ, hεβ, hδα, hεα]
  split_ifs <;> simp <;> noncomm_ring

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorBracketAtom_swap
    {r n : ℕ} (α β γ : PositiveRoot r) :
    fullRootExteriorBracketAtom r n β α γ =
      -fullRootExteriorBracketAtom r n α β γ := by
  have h := actualExteriorRootContraction_anticommute
    (M := PolynomialSpace r n) α β
  have hswap :
      actualExteriorRootContraction (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β =
        -(actualExteriorRootContraction (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) α) :=
    eq_neg_of_add_eq_zero_left h
  change
    actualExteriorRootCreation (PolynomialSpace r n) γ *
        (actualExteriorRootContraction (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β) =
      -(actualExteriorRootCreation (PolynomialSpace r n) γ *
        (actualExteriorRootContraction (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) α))
  rw [hswap]
  exact LinearMap.comp_neg _ _

theorem fullRootExteriorBracket_weightedAtom_swap
    {r n : ℕ} (α β γ : PositiveRoot r) :
    rootStructureConstant β α γ •
        fullRootExteriorBracketAtom r n β α γ =
      rootStructureConstant α β γ •
        fullRootExteriorBracketAtom r n α β γ := by
  rw [rootStructureConstant_swap, fullRootExteriorBracketAtom_swap]
  simp

def fullRootExteriorBracketUnordered (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        fullRootExteriorBracketAtom r n α β γ

theorem rootStructureConstant_eq_zero_of_incomparable
    {r : ℕ} (α β γ : PositiveRoot r)
    (hαβ : ¬ α < β) (hβα : ¬ β < α) :
    rootStructureConstant α β γ = 0 := by
  have hfirst : α.val.1 ≠ β.val.2 := by
    intro h
    apply hβα
    change β.val < α.val
    apply (Prod.lt_iff).2
    left
    constructor
    · simpa [h] using β.property
    · exact le_of_lt (by simpa [h] using α.property)
  have hsecond : β.val.1 ≠ α.val.2 := by
    intro h
    apply hαβ
    change α.val < β.val
    apply (Prod.lt_iff).2
    left
    constructor
    · simpa [h] using α.property
    · exact le_of_lt (by simpa [h] using β.property)
  simp [rootStructureConstant, hfirst, hsecond]

theorem fullRootExteriorBracketUnordered_eq_two_smul
    (r n : ℕ) :
    fullRootExteriorBracketUnordered r n =
      (2 : ℝ) • fullRootExteriorBracket r n := by
  classical
  let F : PositiveRoot r → PositiveRoot r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
    fun α β => ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        fullRootExteriorBracketAtom r n α β γ
  have hswap : ∀ α β : PositiveRoot r, F β α = F α β := by
    intro α β
    dsimp [F]
    apply Finset.sum_congr rfl
    intro γ hγ
    exact fullRootExteriorBracket_weightedAtom_swap α β γ
  have hdiag : ∀ α : PositiveRoot r, F α α = 0 := by
    intro α
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ hγ
    have h := rootStructureConstant_swap α α γ
    have hz : rootStructureConstant α α γ = 0 := by linarith
    simp [hz]
  have hincomparable : ∀ α β : PositiveRoot r,
      (¬ α < β) → (¬ β < α) → F α β = 0 := by
    intro α β hαβ hβα
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ hγ
    simp [rootStructureConstant_eq_zero_of_incomparable α β γ hαβ hβα]
  change (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
    (2 : ℝ) •
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0)
  have hsplit :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then F α β else 0) +
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if β < α then F α β else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α hα
    apply Finset.sum_congr rfl
    intro β hβ
    by_cases hab : α < β
    · have hnot : ¬ β < α := fun h => (lt_asymm hab h).elim
      simp [hab, hnot]
    · by_cases hba : β < α
      · simp [hab, hba]
      · simp [hab, hba, hincomparable α β hab hba]
  have hreverse :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if β < α then F α β else 0) =
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α hα
    apply Finset.sum_congr rfl
    intro β hβ
    split_ifs with h
    · exact hswap α β
    · rfl
  rw [hsplit, hreverse]
  simp [two_smul]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem rootExteriorCoboundaryAtom_swap
    {r : ℕ} (α β γ : PositiveRoot r) :
    actualExteriorRootCreation M β *
        (actualExteriorRootCreation M α *
          actualExteriorRootContraction M γ) =
      -(actualExteriorRootCreation M α *
        (actualExteriorRootCreation M β *
          actualExteriorRootContraction M γ)) := by
  have h := actualExteriorRootCreation_anticommute
    (M := M) α β
  have hswap :
      actualExteriorRootCreation M β *
          actualExteriorRootCreation M α =
        -(actualExteriorRootCreation M α *
          actualExteriorRootCreation M β) :=
    eq_neg_of_add_eq_zero_right h
  rw [← mul_assoc, hswap]
  change
    (-(actualExteriorRootCreation M α).comp
      (actualExteriorRootCreation M β)).comp
      (actualExteriorRootContraction M γ) = _
  rw [LinearMap.neg_comp]
  rfl

theorem rootExteriorCoboundary_weightedAtom_swap
    {r : ℕ} (α β γ : PositiveRoot r) :
    rootStructureConstant β α γ •
        (actualExteriorRootCreation M β *
          (actualExteriorRootCreation M α *
            actualExteriorRootContraction M γ)) =
      rootStructureConstant α β γ •
        (actualExteriorRootCreation M α *
          (actualExteriorRootCreation M β *
            actualExteriorRootContraction M γ)) := by
  rw [rootStructureConstant_swap, rootExteriorCoboundaryAtom_swap]
  simp

theorem actualExteriorRootBracketCoboundary_eq_two_ordered_sum
    {r : ℕ} :
    actualExteriorRootBracketCoboundary (M := M)
        (rootStructureConstant (r := r)) =
      (2 : ℝ) •
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then
            ∑ γ : PositiveRoot r,
              rootStructureConstant α β γ •
                (actualExteriorRootCreation M α *
                  (actualExteriorRootCreation M β *
                    actualExteriorRootContraction M γ))
          else 0) := by
  classical
  let F : PositiveRoot r → PositiveRoot r →
      Module.End ℝ (Finset (PositiveRoot r) → M) :=
    fun α β => ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        (actualExteriorRootCreation M α *
          (actualExteriorRootCreation M β *
            actualExteriorRootContraction M γ))
  have hswap : ∀ α β : PositiveRoot r, F β α = F α β := by
    intro α β
    dsimp [F]
    apply Finset.sum_congr rfl
    intro γ _
    exact rootExteriorCoboundary_weightedAtom_swap (M := M) α β γ
  have hincomparable : ∀ α β : PositiveRoot r,
      (¬ α < β) → (¬ β < α) → F α β = 0 := by
    intro α β hαβ hβα
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ _
    simp [rootStructureConstant_eq_zero_of_incomparable α β γ hαβ hβα]
  change (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
    (2 : ℝ) •
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0)
  have hsplit :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then F α β else 0) +
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if β < α then F α β else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    by_cases hab : α < β
    · have hnot : ¬ β < α := fun h => (lt_asymm hab h).elim
      simp [hab, hnot]
    · by_cases hba : β < α
      · simp [hab, hba]
      · simp [hab, hba, hincomparable α β hab hba]
  have hreverse :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if β < α then F α β else 0) =
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with h
    · exact hswap α β
    · rfl
  rw [hsplit, hreverse]
  simp [two_smul]

theorem actualOrderedRootBracketCoboundary_eq_ordered_sum
    {r : ℕ} :
    actualOrderedRootBracketCoboundary (M := M) (r := r) =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (actualExteriorRootCreation M α *
                (actualExteriorRootCreation M β *
                  actualExteriorRootContraction M γ))
        else 0 := by
  unfold actualOrderedRootBracketCoboundary
  rw [actualExteriorRootBracketCoboundary_eq_two_ordered_sum,
    smul_smul]
  norm_num

theorem actualExteriorRootBracketCoboundary_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k + 1) :
    actualExteriorRootBracketCoboundary (M := PolynomialSpace r n)
      (rootStructureConstant (r := r))
      (rootPolynomialChainZeroExtension r n k f) S = 0 := by
  classical
  letI : DecidableEq (PositiveRoot r) :=
    (positiveRootLinearOrder r).toDecidableEq
  unfold actualExteriorRootBracketCoboundary
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro β _
  apply Finset.sum_eq_zero
  intro γ _
  simp only [Module.End.mul_apply, actualExteriorRootCreation_apply,
    actualExteriorRootContraction_apply,
    rootPolynomialChainZeroExtension_apply]
  split_ifs with hα hβ hγ hcard <;> simp
  exfalso
  apply hS
  have hcarderaseα := Finset.card_erase_add_one hα
  have hcarderaseβ := Finset.card_erase_add_one hβ
  have hcardinsert :
      (insert γ ((S.erase α).erase β)).card =
        ((S.erase α).erase β).card + 1 := by
    exact Finset.card_insert_of_notMem hγ
  omega

theorem actualOrderedRootBracketCoboundary_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k + 1) :
    actualOrderedRootBracketCoboundary (M := PolynomialSpace r n) (r := r)
      (rootPolynomialChainZeroExtension r n k f) S = 0 := by
  unfold actualOrderedRootBracketCoboundary
  simp [actualExteriorRootBracketCoboundary_zeroExtension_of_card_ne f S hS]

theorem actualOrderedRootBracketCoboundary_zeroExtension_apply_of_single
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1))
    (hsingle : ∀ (T : RootWedge r k) (p : PolynomialSpace r n),
      actualOrderedRootBracketCoboundary (M := PolynomialSpace r n) (r := r)
          (Pi.single T.val p) S.val =
        rootBracketBoundaryCoefficient S T • p) :
    actualOrderedRootBracketCoboundary (M := PolynomialSpace r n) (r := r)
        (rootPolynomialChainZeroExtension r n k f) S.val =
      rootBracketCoboundary r n k f S := by
  classical
  rw [rootPolynomialChainZeroExtension_eq_sum_single, map_sum,
    rootBracketCoboundary_apply]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro T _
  exact hsingle T (f T)

end

noncomputable section

set_option autoImplicit false

private theorem rootOrderCode_lt_of_first_lt_metriccodes2_356f06be {r : ℕ}
    (α β : PositiveRoot r) (hfirst : α.val.1 < β.val.1) :
    positiveRootOrderCode α < positiveRootOrderCode β := by
  change (finProdFinEquiv α.val).val < (finProdFinEquiv β.val).val
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have hfirst' : α.val.1.val < β.val.1.val := hfirst
  have hmul :
      (r + 1) * α.val.1.val + (r + 1) ≤
        (r + 1) * β.val.1.val := by
    simpa [Nat.mul_add] using
      Nat.mul_le_mul_left (r + 1) (Nat.succ_le_of_lt hfirst')
  have hbound : α.val.2.val < r + 1 := α.val.2.isLt
  omega

theorem positiveRootOrderCode_lt_iff_of_structureConstant_ne_zero
    {r : ℕ} (α β γ : PositiveRoot r)
    (h : rootStructureConstant α β γ ≠ 0) :
    positiveRootOrderCode α < positiveRootOrderCode β ↔ α < β := by
  rcases (rootStructureConstant_ne_zero_iff α β γ).mp h with
    ⟨hjoin, _⟩ | ⟨hjoin, _⟩
  · have hfirst : β.val.1 < α.val.1 := by
      rw [hjoin]
      exact β.property
    have hsecond : β.val.2 < α.val.2 := by
      rw [← hjoin]
      exact α.property
    have hcode : positiveRootOrderCode β < positiveRootOrderCode α :=
      rootOrderCode_lt_of_first_lt_metriccodes2_356f06be β α hfirst
    have hroot : β < α := by
      change β.val < α.val
      exact (Prod.lt_iff).2 (Or.inl ⟨hfirst, le_of_lt hsecond⟩)
    constructor
    · exact fun hbad => (not_lt_of_gt hcode hbad).elim
    · exact fun hbad => (not_lt_of_gt hroot hbad).elim
  · have hfirst : α.val.1 < β.val.1 := by
      rw [hjoin]
      exact α.property
    have hsecond : α.val.2 < β.val.2 := by
      rw [← hjoin]
      exact β.property
    have hcode : positiveRootOrderCode α < positiveRootOrderCode β :=
      rootOrderCode_lt_of_first_lt_metriccodes2_356f06be α β hfirst
    have hroot : α < β := by
      change α.val < β.val
      exact (Prod.lt_iff).2 (Or.inl ⟨hfirst, le_of_lt hsecond⟩)
    exact ⟨fun _ => hroot, fun _ => hcode⟩

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 4000

open scoped BigOperators

attribute [local instance] Classical.propDecidable

open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorActionAtom_mul_self_zero
    {r n : ℕ} (α : PositiveRoot r) :
    fullRootExteriorActionAtom r n α *
        fullRootExteriorActionAtom r n α = 0 := by
  let P := fullRootExteriorPolynomialAction r n α
  let C := actualExteriorRootContraction (PolynomialSpace r n) α
  have hcomm : P * C = C * P :=
    fullRootExteriorPolynomialAction_contraction_commute α α
  have hzero : C * C = 0 :=
    actualExteriorRootContraction_mul_self_zero α
  change (P * C) * (P * C) = 0
  calc
    (P * C) * (P * C) = P * (C * P) * C := by noncomm_ring
    _ = P * (P * C) * C := by rw [← hcomm]
    _ = P * P * (C * C) := by noncomm_ring
    _ = 0 := by rw [hzero]; simp

theorem fullRootExteriorActionAtom_pair
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β +
        fullRootExteriorActionAtom r n β *
          fullRootExteriorActionAtom r n α =
      (fullRootExteriorPolynomialAction r n α *
        fullRootExteriorPolynomialAction r n β -
        fullRootExteriorPolynomialAction r n β *
          fullRootExteriorPolynomialAction r n α) *
        (actualExteriorRootContraction (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β) := by
  let Pα := fullRootExteriorPolynomialAction r n α
  let Pβ := fullRootExteriorPolynomialAction r n β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  have hαβ : Pβ * Cα = Cα * Pβ :=
    fullRootExteriorPolynomialAction_contraction_commute β α
  have hβα : Pα * Cβ = Cβ * Pα :=
    fullRootExteriorPolynomialAction_contraction_commute α β
  have hanti : Cα * Cβ + Cβ * Cα = 0 :=
    actualExteriorRootContraction_anticommute α β
  have hreverse : Cβ * Cα = -(Cα * Cβ) := by
    exact eq_neg_of_add_eq_zero_right hanti
  change
    (Pα * Cα) * (Pβ * Cβ) + (Pβ * Cβ) * (Pα * Cα) =
      (Pα * Pβ - Pβ * Pα) * (Cα * Cβ)
  have hfirst :
      (Pα * Cα) * (Pβ * Cβ) =
        (Pα * Pβ) * (Cα * Cβ) := by
    calc
      _ = Pα * (Cα * Pβ) * Cβ := by noncomm_ring
      _ = Pα * (Pβ * Cα) * Cβ := by rw [← hαβ]
      _ = _ := by noncomm_ring
  have hsecond :
      (Pβ * Cβ) * (Pα * Cα) =
        (Pβ * Pα) * (Cβ * Cα) := by
    calc
      _ = Pβ * (Cβ * Pα) * Cα := by noncomm_ring
      _ = Pβ * (Pα * Cβ) * Cα := by rw [← hβα]
      _ = _ := by noncomm_ring
  rw [hfirst, hsecond, hreverse, sub_mul]
  apply LinearMap.ext
  intro f
  funext S
  simp [Module.End.mul_apply, sub_eq_add_neg]

theorem fullRootExteriorAction_square_eq_unordered_structureConstants
    (r n : ℕ) :
    fullRootExteriorAction r n * fullRootExteriorAction r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if positiveRootOrderCode α < positiveRootOrderCode β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootContraction (PolynomialSpace r n) α *
                  actualExteriorRootContraction (PolynomialSpace r n) β))
        else 0 := by
  classical
  have hcode : Function.Injective (positiveRootOrderCode (r := r)) := by
    intro α β h
    exact Subtype.ext
      ((finProdFinEquiv (m := r + 1) (n := r + 1)).injective h)
  unfold fullRootExteriorAction
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β) =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α = β then 0
        else fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β := by
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      split_ifs with h
      · subst β
        exact fullRootExteriorActionAtom_mul_self_zero α
      · rfl
    _ = ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if positiveRootOrderCode α < positiveRootOrderCode β then
          fullRootExteriorActionAtom r n α *
            fullRootExteriorActionAtom r n β +
          fullRootExteriorActionAtom r n β *
            fullRootExteriorActionAtom r n α
        else 0 :=
      sum_offDiagonal_eq_sum_orderedPairs
        (positiveRootOrderCode (r := r)) hcode
        (fun α β => fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β)
    _ = ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if positiveRootOrderCode α < positiveRootOrderCode β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootContraction (PolynomialSpace r n) α *
                  actualExteriorRootContraction (PolynomialSpace r n) β))
        else 0 := by
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      split_ifs with h
      · rw [fullRootExteriorActionAtom_pair α β,
          fullRootExteriorPolynomialAction_commutator α β,
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro γ _
        rw [smul_mul_assoc]
      · rfl

theorem fullRootExteriorPolynomialAction_bracketAtom_commute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n δ *
        fullRootExteriorBracketAtom r n α β γ =
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorPolynomialAction r n δ := by
  let P := fullRootExteriorPolynomialAction r n δ
  let E := actualExteriorRootCreation (PolynomialSpace r n) γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hE : P * E = E * P :=
    fullRootExteriorPolynomialAction_creation_commute δ γ
  have hβ : P * Cβ = Cβ * P :=
    fullRootExteriorPolynomialAction_contraction_commute δ β
  have hα : P * Cα = Cα * P :=
    fullRootExteriorPolynomialAction_contraction_commute δ α
  change P * (E * (Cβ * Cα)) = (E * (Cβ * Cα)) * P
  calc
    P * (E * (Cβ * Cα)) = (P * E) * (Cβ * Cα) := by noncomm_ring
    _ = (E * P) * (Cβ * Cα) := by rw [hE]
    _ = E * (P * Cβ) * Cα := by noncomm_ring
    _ = E * (Cβ * P) * Cα := by rw [hβ]
    _ = E * Cβ * (P * Cα) := by noncomm_ring
    _ = E * Cβ * (Cα * P) := by rw [hα]
    _ = (E * (Cβ * Cα)) * P := by noncomm_ring

theorem fullRootExteriorActionAtom_bracketAtom_anticommute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorActionAtom r n δ *
          fullRootExteriorBracketAtom r n α β γ +
        fullRootExteriorBracketAtom r n α β γ *
          fullRootExteriorActionAtom r n δ =
      if δ = γ then
        fullRootExteriorPolynomialAction r n γ *
          (actualExteriorRootContraction (PolynomialSpace r n) β *
            actualExteriorRootContraction (PolynomialSpace r n) α)
      else 0 := by
  classical
  let P := fullRootExteriorPolynomialAction r n δ
  let C := actualExteriorRootContraction (PolynomialSpace r n) δ
  let J := fullRootExteriorBracketAtom r n α β γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hcomm : P * J = J * P :=
    fullRootExteriorPolynomialAction_bracketAtom_commute δ α β γ
  have hcar : C * J + J * C =
      if δ = γ then Cβ * Cα else 0 := by
    by_cases h : δ = γ
    · subst γ
      simpa [C, J, Cβ, Cα, fullRootExteriorBracketAtom] using
        (actualExteriorRootContraction_creation_contraction_contraction_anticommute
          (M := PolynomialSpace r n) δ δ β α)
    · simpa [h, C, J, Cβ, Cα, fullRootExteriorBracketAtom] using
        (actualExteriorRootContraction_creation_contraction_contraction_anticommute
          (M := PolynomialSpace r n) δ γ β α)
  change
    (P * C) * J + J * (P * C) =
      if δ = γ then
        fullRootExteriorPolynomialAction r n γ * (Cβ * Cα) else 0
  calc
    (P * C) * J + J * (P * C) =
        P * (C * J) + (J * P) * C := by noncomm_ring
    _ = P * (C * J) + (P * J) * C := by rw [← hcomm]
    _ = P * (C * J + J * C) := by noncomm_ring
    _ = P * (if δ = γ then Cβ * Cα else 0) := by rw [hcar]
    _ = _ := by split_ifs with h <;> simp [h, P]

theorem fullRootExteriorAction_bracketAtom_anticommute
    {r n : ℕ} (α β γ : PositiveRoot r) :
    fullRootExteriorAction r n * fullRootExteriorBracketAtom r n α β γ +
        fullRootExteriorBracketAtom r n α β γ * fullRootExteriorAction r n =
      fullRootExteriorPolynomialAction r n γ *
        (actualExteriorRootContraction (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) α) := by
  classical
  unfold fullRootExteriorAction
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [fullRootExteriorActionAtom_bracketAtom_anticommute]
  simp

theorem fullRootExteriorAction_bracket_anticommute
    (r n : ℕ) :
    fullRootExteriorAction r n * fullRootExteriorBracket r n +
        fullRootExteriorBracket r n * fullRootExteriorAction r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootContraction (PolynomialSpace r n) β *
                  actualExteriorRootContraction (PolynomialSpace r n) α))
        else 0 := by
  classical
  unfold fullRootExteriorBracket
  simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, mul_smul_comm, smul_mul_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [← smul_add, fullRootExteriorAction_bracketAtom_anticommute]
  · simp

theorem fullRootExteriorAction_square_add_mixed_eq_zero
    (r n : ℕ) :
    fullRootExteriorAction r n * fullRootExteriorAction r n +
        fullRootExteriorAction r n * fullRootExteriorBracket r n +
        fullRootExteriorBracket r n * fullRootExteriorAction r n = 0 := by
  classical
  rw [show fullRootExteriorAction r n * fullRootExteriorAction r n +
        fullRootExteriorAction r n * fullRootExteriorBracket r n +
        fullRootExteriorBracket r n * fullRootExteriorAction r n =
      fullRootExteriorAction r n * fullRootExteriorAction r n +
        (fullRootExteriorAction r n * fullRootExteriorBracket r n +
          fullRootExteriorBracket r n * fullRootExteriorAction r n)
      by abel]
  rw [fullRootExteriorAction_square_eq_unordered_structureConstants,
    fullRootExteriorAction_bracket_anticommute,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro β _
  by_cases hcode : positiveRootOrderCode α < positiveRootOrderCode β
  · by_cases hproduct : α < β
    · simp only [hcode, hproduct, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro γ _
      rw [← smul_add, ← mul_add,
        actualExteriorRootContraction_anticommute]
      simp
    · simp only [hcode, hproduct, ↓reduceIte, add_zero]
      apply Finset.sum_eq_zero
      intro γ _
      have hconstant : rootStructureConstant α β γ = 0 := by
        by_contra hnonzero
        exact hproduct
          ((positiveRootOrderCode_lt_iff_of_structureConstant_ne_zero
            α β γ hnonzero).mp hcode)
      simp [hconstant]
  · by_cases hproduct : α < β
    · simp only [hcode, hproduct, ↓reduceIte, zero_add]
      apply Finset.sum_eq_zero
      intro γ _
      have hconstant : rootStructureConstant α β γ = 0 := by
        by_contra hnonzero
        exact hcode
          ((positiveRootOrderCode_lt_iff_of_structureConstant_ne_zero
            α β γ hnonzero).mpr hproduct)
      simp [hconstant]
    · simp [hcode, hproduct]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

local instance positiveRootExteriorBridgeDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

theorem fullRootExteriorBracketAtom_single_apply
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (α β γ : PositiveRoot r) (p : PolynomialSpace r n) :
    fullRootExteriorBracketAtom r n α β γ
        (Pi.single S.val p) T.val =
      if α ∈ S.val ∧ β ∈ S.val.erase α ∧
          γ ∉ (S.val.erase α).erase β ∧
          T.val = insert γ ((S.val.erase α).erase β) then
        (realExteriorRootSign S.val α *
          realExteriorRootSign (S.val.erase α) β *
          realExteriorRootSign T.val γ) • p
      else 0 := by
  classical
  have hsupport := rootExteriorBracketAtom_support_iff
    S.val T.val α β γ
  simp only [fullRootExteriorBracketAtom, Module.End.mul_apply,
    actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
    Pi.single_apply]
  by_cases hγ : γ ∈ T.val
  · by_cases hβ : β ∈ T.val.erase γ
    · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
          γ ∉ (S.val.erase α).erase β ∧
          T.val = insert γ ((S.val.erase α).erase β)) := by
        intro h
        exact (hsupport.mpr h).2.1 hβ
      rw [if_neg hnot]
      simp only [hγ, hβ, if_true, if_false, smul_zero]
    · by_cases hα : α ∈ insert β (T.val.erase γ)
      · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
            γ ∉ (S.val.erase α).erase β ∧
            T.val = insert γ ((S.val.erase α).erase β)) := by
          intro h
          exact (hsupport.mpr h).2.2.1 hα
        rw [if_neg hnot]
        simp only [hγ, hβ, hα, if_true, if_false, smul_zero]
      · by_cases hW : insert α (insert β (T.val.erase γ)) = S.val
        · have hsrc : α ∈ S.val ∧ β ∈ S.val.erase α ∧
              γ ∉ (S.val.erase α).erase β ∧
              T.val = insert γ ((S.val.erase α).erase β) :=
            hsupport.mp ⟨hγ, hβ, hα, hW⟩
          have hSα : S.val.erase α = insert β (T.val.erase γ) := by
            rw [← hW, Finset.erase_insert hα]
          rw [if_pos hsrc]
          simp only [hγ, hβ, hα, hW, if_true, if_false,
            smul_zero]
          rw [hSα, ← hW]
          simp only [smul_smul]
          congr 1
          ring
        · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
              γ ∉ (S.val.erase α).erase β ∧
              T.val = insert γ ((S.val.erase α).erase β)) := by
            intro h
            exact hW (hsupport.mpr h).2.2.2
          rw [if_neg hnot]
          simp only [hγ, hβ, hα, hW, if_true, if_false,
            smul_zero]
  · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
        γ ∉ (S.val.erase α).erase β ∧
        T.val = insert γ ((S.val.erase α).erase β)) := by
      intro h
      exact hγ (hsupport.mpr h).1
    rw [if_neg hnot]
    simp only [hγ, if_false]

theorem fullRootExteriorBracket_single_apply
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (p : PolynomialSpace r n) :
    fullRootExteriorBracket r n (Pi.single S.val p) T.val =
      rootBracketBoundaryCoefficient S T • p := by
  classical
  unfold fullRootExteriorBracket
  simp only [LinearMap.sum_apply, Finset.sum_apply, ite_apply, apply_ite,
    LinearMap.zero_apply, Pi.zero_apply, LinearMap.smul_apply,
    Pi.smul_apply]
  simp_rw [fullRootExteriorBracketAtom_single_apply]
  unfold rootBracketBoundaryCoefficient
  simp_rw [Finset.sum_smul, ite_smul, zero_smul, smul_ite,
    smul_zero, smul_smul]
  have houtα : ∀ α ∈ (Finset.univ : Finset (PositiveRoot r)),
      α ∉ S.val →
      (∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            if α ∈ S.val ∧ β ∈ S.val.erase α ∧
                γ ∉ (S.val.erase α).erase β ∧
                T.val = insert γ ((S.val.erase α).erase β) then
              (rootStructureConstant α β γ *
                (realExteriorRootSign S.val α *
                  realExteriorRootSign (S.val.erase α) β *
                  realExteriorRootSign T.val γ)) • p
            else 0
        else 0) = 0 := by
    intro α _ hα
    simp [hα]
  rw [← Finset.sum_subset (Finset.subset_univ S.val) houtα]
  apply Finset.sum_congr rfl
  intro α hα
  have houtβ : ∀ β ∈ (Finset.univ : Finset (PositiveRoot r)),
      β ∉ S.val.erase α →
      (if α < β then
        ∑ γ : PositiveRoot r,
          if α ∈ S.val ∧ β ∈ S.val.erase α ∧
              γ ∉ (S.val.erase α).erase β ∧
              T.val = insert γ ((S.val.erase α).erase β) then
            (rootStructureConstant α β γ *
              (realExteriorRootSign S.val α *
                realExteriorRootSign (S.val.erase α) β *
                realExteriorRootSign T.val γ)) • p
          else 0
      else 0) = 0 := by
    intro β _ hβ
    simp [hβ]
  rw [← Finset.sum_subset (Finset.subset_univ (S.val.erase α)) houtβ]
  apply Finset.sum_congr (by ext β; simp)
  intro β hβ
  split_ifs with hlt
  · rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro γ _
    have hβ' : β ∈ S.val.erase α := by
      simpa only [Finset.mem_erase] using hβ
    have herase : S.val.erase α =
        @Finset.erase (PositiveRoot r)
          (fun a b => Subtype.instDecidableEq a b) S.val α := by
      ext z
      simp only [Finset.mem_erase]
    simp only [hα, hβ', true_and, ite_smul, zero_smul,
      Finset.ext_iff, Finset.mem_insert, Finset.mem_erase]
    split_ifs
    · rw [herase]
      congr 1
      ring
    · rfl
  · rfl

theorem fullRootExteriorBracket_zeroExtension_apply
    {r n k : ℕ}
    (f : RootPolynomialChain r n (k + 1))
    (T : RootWedge r k) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) T.val =
      rootBracketBoundary r n k f T := by
  classical
  rw [rootPolynomialChainZeroExtension_eq_sum_single,
    map_sum, Finset.sum_apply, rootBracketBoundary_apply]
  apply Finset.sum_congr rfl
  intro S _
  convert fullRootExteriorBracket_single_apply S T (f S) using 1
  apply congrArg (fun q : Finset (PositiveRoot r) → PolynomialSpace r n =>
    fullRootExteriorBracket r n q T.val)
  funext U
  simp [Pi.single_apply]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 12000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem two_smul_sum_mul_sum_eq_sum_anticommutator
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (A : ι → Module.End ℝ V) :
    (2 : ℝ) • ((∑ i, A i) * (∑ i, A i)) =
      ∑ i, ∑ j, (A i * A j + A j * A i) := by
  classical
  have hswap :
      (∑ i, ∑ j, A j * A i) =
        ∑ i, ∑ j, A i * A j := by
    rw [Finset.sum_comm]
  calc
    (2 : ℝ) • ((∑ i, A i) * (∑ i, A i)) =
        ((∑ i, A i) * (∑ i, A i)) +
          ((∑ i, A i) * (∑ i, A i)) := by
      simp [two_smul]
    _ = (∑ i, ∑ j, A i * A j) +
          (∑ i, ∑ j, A j * A i) := by
      have hprod :
          (∑ i, A i) * (∑ i, A i) =
            ∑ i, ∑ j, A i * A j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      rw [hprod]
      rw [hswap]
    _ = ∑ i, ∑ j, (A i * A j + A j * A i) := by
      simp_rw [← Finset.sum_add_distrib]

theorem smul_operator_anticommutator
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ℝ) (A B : Module.End ℝ V) :
    (a • A) * (b • B) + (b • B) * (a • A) =
      (a * b) • (A * B + B * A) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.smul_apply, map_smul, smul_smul, smul_add]
  module

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 16000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def fullRootExteriorCubicIncidenceOne (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ε : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant δ ε α) •
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            (actualExteriorRootContraction (PolynomialSpace r n) β *
              (actualExteriorRootContraction (PolynomialSpace r n) ε *
                actualExteriorRootContraction (PolynomialSpace r n) δ)))

def fullRootExteriorCubicIncidenceTwo (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ε : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant δ ε β) •
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            (actualExteriorRootContraction (PolynomialSpace r n) α *
              (actualExteriorRootContraction (PolynomialSpace r n) ε *
                actualExteriorRootContraction (PolynomialSpace r n) δ)))

def fullRootExteriorCubicIncidenceThree (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ ε : PositiveRoot r,
      ∑ ζ : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant γ ε ζ) •
          (actualExteriorRootCreation (PolynomialSpace r n) ζ *
            (actualExteriorRootContraction (PolynomialSpace r n) ε *
              (actualExteriorRootContraction (PolynomialSpace r n) β *
                actualExteriorRootContraction (PolynomialSpace r n) α)))

def fullRootExteriorCubicIncidenceFour (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ζ : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant δ γ ζ) •
          (actualExteriorRootCreation (PolynomialSpace r n) ζ *
            (actualExteriorRootContraction (PolynomialSpace r n) δ *
              (actualExteriorRootContraction (PolynomialSpace r n) β *
                actualExteriorRootContraction (PolynomialSpace r n) α)))

theorem fullRootExteriorBracketUnordered_square_eq_cubicIncidences
    (r n : ℕ) :
    (2 : ℝ) •
        (fullRootExteriorBracketUnordered r n *
          fullRootExteriorBracketUnordered r n) =
      fullRootExteriorCubicIncidenceOne r n -
        fullRootExteriorCubicIncidenceTwo r n +
        fullRootExteriorCubicIncidenceThree r n -
        fullRootExteriorCubicIncidenceFour r n := by
  classical
  let I := PositiveRoot r × PositiveRoot r × PositiveRoot r
  let A : I → Module.End ℝ (FullRootExteriorPolynomialChain r n) := fun x =>
    rootStructureConstant x.1 x.2.1 x.2.2 •
      fullRootExteriorBracketAtom r n x.1 x.2.1 x.2.2
  have hU :
      fullRootExteriorBracketUnordered r n = ∑ x : I, A x := by
    simp only [fullRootExteriorBracketUnordered, A, I, Fintype.sum_prod_type]
  rw [hU, two_smul_sum_mul_sum_eq_sum_anticommutator]
  simp only [I, Fintype.sum_prod_type] at *
  dsimp [A]
  simp_rw [smul_operator_anticommutator]
  simp only [fullRootExteriorBracketAtom]
  simp_rw [actualExteriorRootCreation_contraction_contraction_cubic_anticommute]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_ite, smul_zero]
  simp [fullRootExteriorCubicIncidenceOne,
    fullRootExteriorCubicIncidenceTwo,
    fullRootExteriorCubicIncidenceThree,
    fullRootExteriorCubicIncidenceFour,
    Finset.sum_ite_irrel]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators

theorem actualExteriorRootContraction_triple_cyclic
    {r n : ℕ} (a b c : PositiveRoot r) :
    actualExteriorRootContraction (PolynomialSpace r n) a *
      (actualExteriorRootContraction (PolynomialSpace r n) b *
        actualExteriorRootContraction (PolynomialSpace r n) c) =
      actualExteriorRootContraction (PolynomialSpace r n) b *
        (actualExteriorRootContraction (PolynomialSpace r n) c *
          actualExteriorRootContraction (PolynomialSpace r n) a) := by
  have hab := actualExteriorRootContraction_anticommute
    (M := PolynomialSpace r n) a b
  have hac := actualExteriorRootContraction_anticommute
    (M := PolynomialSpace r n) a c
  calc
    _ =
        (actualExteriorRootContraction (PolynomialSpace r n) a *
          actualExteriorRootContraction (PolynomialSpace r n) b +
            actualExteriorRootContraction (PolynomialSpace r n) b *
              actualExteriorRootContraction (PolynomialSpace r n) a) *
                actualExteriorRootContraction (PolynomialSpace r n) c -
        actualExteriorRootContraction (PolynomialSpace r n) b *
          (actualExteriorRootContraction (PolynomialSpace r n) a *
            actualExteriorRootContraction (PolynomialSpace r n) c +
              actualExteriorRootContraction (PolynomialSpace r n) c *
                actualExteriorRootContraction (PolynomialSpace r n) a) +
        actualExteriorRootContraction (PolynomialSpace r n) b *
          (actualExteriorRootContraction (PolynomialSpace r n) c *
            actualExteriorRootContraction (PolynomialSpace r n) a) := by
      noncomm_ring
    _ = _ := by rw [hab, hac]; simp

private abbrev RootTriple_metriccodes2_177cedff (r : ℕ) :=
  PositiveRoot r × PositiveRoot r × PositiveRoot r

private def rootTripleCycle_metriccodes2_177cedff (r : ℕ) : RootTriple_metriccodes2_177cedff r ≃ RootTriple_metriccodes2_177cedff r where
  toFun x := (x.2.1, x.2.2, x.1)
  invFun x := (x.2.2, x.1, x.2.1)
  left_inv x := by rcases x with ⟨a, b, c⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c⟩; rfl

private abbrev RootQuintuple_metriccodes2_177cedff (r : ℕ) :=
  PositiveRoot r × PositiveRoot r × PositiveRoot r ×
    PositiveRoot r × PositiveRoot r

private def rootIncidenceQuintupleReindex_metriccodes2_177cedff (r : ℕ) :
    RootQuintuple_metriccodes2_177cedff r ≃ RootQuintuple_metriccodes2_177cedff r where
  toFun x := (x.2.2.1, x.2.1, x.2.2.2.2, x.2.2.2.1, x.1)
  invFun x := (x.2.2.2.2, x.2.1, x.1, x.2.2.2.1, x.2.2.1)
  left_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl

theorem rootStructureConstant_exteriorJacobi_sum_zero
    {r n : ℕ} (γ : PositiveRoot r) :
    (∑ x : PositiveRoot r × PositiveRoot r × PositiveRoot r,
      (∑ a : PositiveRoot r,
        rootStructureConstant x.2.1 x.2.2 a *
          rootStructureConstant x.1 a γ) •
        (actualExteriorRootCreation (PolynomialSpace r n) γ *
          (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2)))) = 0 := by
  let J : RootTriple_metriccodes2_177cedff r → ℝ := fun x =>
    ∑ a : PositiveRoot r,
      rootStructureConstant x.2.1 x.2.2 a *
        rootStructureConstant x.1 a γ
  let V : RootTriple_metriccodes2_177cedff r → Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
    fun x => actualExteriorRootCreation (PolynomialSpace r n) γ *
      (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
        (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
          actualExteriorRootContraction (PolynomialSpace r n) x.2.2))
  change (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) = 0
  have hV : ∀ x : RootTriple_metriccodes2_177cedff r,
      V (rootTripleCycle_metriccodes2_177cedff r x) = V x := by
    intro x
    change
      actualExteriorRootCreation (PolynomialSpace r n) γ *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n) x.1)) =
        actualExteriorRootCreation (PolynomialSpace r n) γ *
          (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2))
    rw [actualExteriorRootContraction_triple_cyclic x.1 x.2.1 x.2.2]
  have hJ : ∀ x : RootTriple_metriccodes2_177cedff r,
      J x + J (rootTripleCycle_metriccodes2_177cedff r x) +
        J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) = 0 := by
    intro x
    exact rootStructureConstant_jacobi x.1 x.2.1 x.2.2 γ
  have hcycle :
      (∑ x : RootTriple_metriccodes2_177cedff r, J (rootTripleCycle_metriccodes2_177cedff r x) • V x) =
        ∑ x : RootTriple_metriccodes2_177cedff r, J x • V x := by
    calc
      _ = ∑ x : RootTriple_metriccodes2_177cedff r,
          J (rootTripleCycle_metriccodes2_177cedff r x) • V (rootTripleCycle_metriccodes2_177cedff r x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hV]
      _ = _ := Equiv.sum_comp (rootTripleCycle_metriccodes2_177cedff r)
        (fun x => J x • V x)
  have hcycle2 :
      (∑ x : RootTriple_metriccodes2_177cedff r,
        J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) • V x) =
        ∑ x : RootTriple_metriccodes2_177cedff r, J x • V x := by
    calc
      _ = ∑ x : RootTriple_metriccodes2_177cedff r,
          J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) •
            V (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hV, hV]
      _ = _ := Equiv.sum_comp
        ((rootTripleCycle_metriccodes2_177cedff r).trans (rootTripleCycle_metriccodes2_177cedff r))
          (fun x => J x • V x)
  have hsum :
      (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) +
        (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) +
          (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) = 0 := by
    calc
      _ = (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) +
            (∑ x : RootTriple_metriccodes2_177cedff r,
              J (rootTripleCycle_metriccodes2_177cedff r x) • V x) +
            (∑ x : RootTriple_metriccodes2_177cedff r,
              J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) • V x) := by
        rw [hcycle, hcycle2]
      _ = ∑ x : RootTriple_metriccodes2_177cedff r,
          (J x + J (rootTripleCycle_metriccodes2_177cedff r x) +
            J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x))) • V x := by
        simp_rw [add_smul, Finset.sum_add_distrib]
      _ = 0 := by
        simp_rw [hJ, zero_smul]
        simp
  have hthree :
      (3 : ℝ) • (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) = 0 := by
    simpa [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul] using hsum
  exact (smul_eq_zero.mp hthree).resolve_left (by norm_num)

theorem fullRootExteriorBracket_incidence_sum_zero
    (r n : ℕ) :
    (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
      ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
        ∑ ε : PositiveRoot r,
          (rootStructureConstant α β γ *
            rootStructureConstant δ ε α) •
              (actualExteriorRootCreation (PolynomialSpace r n) γ *
                (actualExteriorRootContraction (PolynomialSpace r n) β *
                  (actualExteriorRootContraction (PolynomialSpace r n) ε *
                    actualExteriorRootContraction (PolynomialSpace r n) δ)))) = 0 := by
  let F : RootQuintuple_metriccodes2_177cedff r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) := fun x =>
    (rootStructureConstant x.1 x.2.1 x.2.2.1 *
      rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.1)))
  let G : RootQuintuple_metriccodes2_177cedff r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) := fun x =>
    (rootStructureConstant x.2.2.1 x.2.2.2.1 x.2.2.2.2 *
      rootStructureConstant x.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.1)))
  have hpoint : ∀ x : RootQuintuple_metriccodes2_177cedff r,
      F x = G (rootIncidenceQuintupleReindex_metriccodes2_177cedff r x) := by
    intro x
    rcases x with ⟨α, β, γ, δ, ε⟩
    change
      (rootStructureConstant α β γ * rootStructureConstant δ ε α) • _ =
        (rootStructureConstant ε δ α * rootStructureConstant β α γ) • _
    rw [rootStructureConstant_swap β α γ,
      rootStructureConstant_swap ε δ α]
    simp [rootIncidenceQuintupleReindex_metriccodes2_177cedff, mul_comm]
  have hG : (∑ x : RootQuintuple_metriccodes2_177cedff r, G x) = 0 := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro γ hγ
    have h := rootStructureConstant_exteriorJacobi_sum_zero
      (n := n) γ
    simp only [Fintype.sum_prod_type] at h
    simpa only [G, Finset.sum_smul] using h
  change (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ε : PositiveRoot r, F (α, β, γ, δ, ε)) = 0
  calc
    _ = ∑ x : RootQuintuple_metriccodes2_177cedff r, F x := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ x : RootQuintuple_metriccodes2_177cedff r, G x :=
      Fintype.sum_equiv (rootIncidenceQuintupleReindex_metriccodes2_177cedff r) F G hpoint
    _ = 0 := hG

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 16000000

open scoped BigOperators

private abbrev FiveRoots_metriccodes2_31abf157 (r : ℕ) :=
  PositiveRoot r × PositiveRoot r × PositiveRoot r ×
    PositiveRoot r × PositiveRoot r

private theorem sum_five_root_equiv_metriccodes2_31abf157
    {r : ℕ} {V : Type*} [AddCommMonoid V]
    (f g : FiveRoots_metriccodes2_31abf157 r → V) (e : FiveRoots_metriccodes2_31abf157 r ≃ FiveRoots_metriccodes2_31abf157 r)
    (h : ∀ x, f x = g (e x)) :
    (∑ a : PositiveRoot r, ∑ b : PositiveRoot r,
      ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
        ∑ k : PositiveRoot r, f (a, b, c, d, k)) =
      ∑ a : PositiveRoot r, ∑ b : PositiveRoot r,
        ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
          ∑ k : PositiveRoot r, g (a, b, c, d, k) := by
  calc
    _ = ∑ x : FiveRoots_metriccodes2_31abf157 r, f x := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ x : FiveRoots_metriccodes2_31abf157 r, g x := Fintype.sum_equiv e f g h
    _ = _ := by
      simp only [Fintype.sum_prod_type]

private def rootFiveSwapFirstTwo_metriccodes2_31abf157 (r : ℕ) : FiveRoots_metriccodes2_31abf157 r ≃ FiveRoots_metriccodes2_31abf157 r where
  toFun x := (x.2.1, x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
  invFun x := (x.2.1, x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
  left_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl

private def rootFiveSwapBracketTriples_metriccodes2_31abf157 (r : ℕ) :
    FiveRoots_metriccodes2_31abf157 r ≃ FiveRoots_metriccodes2_31abf157 r where
  toFun x := (x.2.2.1, x.2.2.2.1, x.2.2.2.2, x.1, x.2.1)
  invFun x := (x.2.2.2.1, x.2.2.2.2, x.1, x.2.1, x.2.2.1)
  left_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl

theorem fullRootExteriorCubicIncidenceTwo_eq_neg
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceTwo r n =
      -fullRootExteriorCubicIncidenceOne r n := by
  unfold fullRootExteriorCubicIncidenceOne
    fullRootExteriorCubicIncidenceTwo
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  apply sum_five_root_equiv_metriccodes2_31abf157
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.2.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1))))
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      -((rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1)))))
    (rootFiveSwapFirstTwo_metriccodes2_31abf157 r)
  intro x
  rcases x with ⟨a, b, c, d, e⟩
  simp only [rootFiveSwapFirstTwo_metriccodes2_31abf157, Equiv.coe_fn_mk]
  rw [rootStructureConstant_swap a b c]
  module

theorem fullRootExteriorCubicIncidenceThree_eq
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceThree r n =
      fullRootExteriorCubicIncidenceOne r n := by
  unfold fullRootExteriorCubicIncidenceOne
    fullRootExteriorCubicIncidenceThree
  apply sum_five_root_equiv_metriccodes2_31abf157
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.1 x.2.2.2.1 x.2.2.2.2) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.2.2 *
          (actualExteriorRootContraction (PolynomialSpace r n)
            x.2.2.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.1))))
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n)
              x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1))))
    (rootFiveSwapBracketTriples_metriccodes2_31abf157 r)
  intro x
  rcases x with ⟨a, b, c, d, e⟩
  simp [rootFiveSwapBracketTriples_metriccodes2_31abf157, mul_comm]

theorem fullRootExteriorCubicIncidenceFour_eq_neg
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceFour r n =
      -fullRootExteriorCubicIncidenceOne r n := by
  unfold fullRootExteriorCubicIncidenceOne
    fullRootExteriorCubicIncidenceFour
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  apply sum_five_root_equiv_metriccodes2_31abf157
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.1 x.2.2.2.2) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.2.2 *
          (actualExteriorRootContraction (PolynomialSpace r n)
            x.2.2.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.1))))
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      -((rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n)
              x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1)))))
    (rootFiveSwapBracketTriples_metriccodes2_31abf157 r)
  intro x
  rcases x with ⟨a, b, c, d, e⟩
  simp only [rootFiveSwapBracketTriples_metriccodes2_31abf157, Equiv.coe_fn_mk]
  rw [rootStructureConstant_swap c d e]
  module

theorem fullRootExteriorCubicIncidenceOne_eq_zero
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceOne r n = 0 := by
  exact fullRootExteriorBracket_incidence_sum_zero r n

theorem fullRootExteriorBracketUnordered_mul_self_zero
    (r n : ℕ) :
    fullRootExteriorBracketUnordered r n *
      fullRootExteriorBracketUnordered r n = 0 := by
  have h := fullRootExteriorBracketUnordered_square_eq_cubicIncidences r n
  rw [fullRootExteriorCubicIncidenceTwo_eq_neg,
    fullRootExteriorCubicIncidenceThree_eq,
    fullRootExteriorCubicIncidenceFour_eq_neg,
    fullRootExteriorCubicIncidenceOne_eq_zero] at h
  simp only [neg_zero, sub_zero, zero_add, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem fullRootExteriorBracket_mul_self_zero
    (r n : ℕ) :
    fullRootExteriorBracket r n * fullRootExteriorBracket r n = 0 := by
  have h := fullRootExteriorBracketUnordered_mul_self_zero r n
  rw [fullRootExteriorBracketUnordered_eq_two_smul] at h
  have hfour :
      (4 : ℝ) •
        (fullRootExteriorBracket r n * fullRootExteriorBracket r n) = 0 := by
    calc
      _ = ((2 : ℝ) • fullRootExteriorBracket r n) *
            ((2 : ℝ) • fullRootExteriorBracket r n) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        norm_num
      _ = 0 := h
  exact (smul_eq_zero.mp hfour).resolve_left (by norm_num)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

local instance positiveRootGradedMixedDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

theorem fullRootExteriorAction_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k) :
    fullRootExteriorAction r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) S = 0 := by
  classical
  unfold fullRootExteriorAction
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro α _
  unfold fullRootExteriorActionAtom
  simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply]
  by_cases hα : α ∈ S
  · simp [actualExteriorRootContraction_apply, hα]
  · have hcard : (insert α S).card ≠ k + 1 := by
      rw [Finset.card_insert_of_notMem hα]
      omega
    simp [actualExteriorRootContraction_apply, hα,
      rootPolynomialChainZeroExtension_apply, hcard, hS]

theorem fullRootExteriorAction_zeroExtension_eq_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1)) :
    fullRootExteriorAction r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) =
      rootPolynomialChainZeroExtension r n k
        (rootActionBoundary r n k f) := by
  classical
  funext S
  by_cases hS : S.card = k
  · rw [rootPolynomialChainZeroExtension_apply, dif_pos hS]
    exact fullRootExteriorAction_zeroExtension_apply f ⟨S, hS⟩
  · rw [fullRootExteriorAction_zeroExtension_of_card_ne f S hS]
    simp [rootPolynomialChainZeroExtension_apply, hS]

theorem fullRootExteriorBracketAtom_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k)
    (α β γ : PositiveRoot r) :
    fullRootExteriorBracketAtom r n α β γ
        (rootPolynomialChainZeroExtension r n (k + 1) f) S = 0 := by
  classical
  simp only [fullRootExteriorBracketAtom, Module.End.mul_apply,
    actualExteriorRootCreation_apply, actualExteriorRootContraction_apply]
  by_cases hγ : γ ∈ S
  · by_cases hβ : β ∈ S.erase γ
    · simp only [hγ, hβ, if_true, if_false, smul_zero]
    · by_cases hα : α ∈ insert β (S.erase γ)
      · simp only [hγ, hβ, hα, if_true, if_false, smul_zero]
      · have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨γ, hγ⟩
        have hcard : (insert α (insert β (S.erase γ))).card ≠ k + 1 := by
          rw [Finset.card_insert_of_notMem hα,
            Finset.card_insert_of_notMem hβ,
            Finset.card_erase_of_mem hγ]
          omega
        simp only [hγ, hβ, hα, if_true, if_false,
          rootPolynomialChainZeroExtension_apply, dif_neg hcard,
          smul_zero]
  · simp only [hγ, if_false]

theorem fullRootExteriorBracket_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) S = 0 := by
  classical
  unfold fullRootExteriorBracket
  simp only [LinearMap.sum_apply, Finset.sum_apply, apply_ite,
    LinearMap.zero_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro β _
  split_ifs with hαβ
  · simp only [LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply]
    apply Finset.sum_eq_zero
    intro γ _
    simp [fullRootExteriorBracketAtom_zeroExtension_of_card_ne
      f S hS α β γ]
  · rfl

theorem fullRootExteriorBracket_zeroExtension_eq_zeroExtension_of_apply
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (happly : ∀ T : RootWedge r k,
      fullRootExteriorBracket r n
          (rootPolynomialChainZeroExtension r n (k + 1) f) T.val =
        rootBracketBoundary r n k f T) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) =
      rootPolynomialChainZeroExtension r n k
        (rootBracketBoundary r n k f) := by
  classical
  funext S
  by_cases hS : S.card = k
  · rw [rootPolynomialChainZeroExtension_apply, dif_pos hS]
    exact happly ⟨S, hS⟩
  · rw [fullRootExteriorBracket_zeroExtension_of_card_ne f S hS]
    simp [rootPolynomialChainZeroExtension_apply, hS]

theorem rootActionBracketBoundary_mixed_square_eq_zero_of_bridge
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 2))
    (T : RootWedge r k)
    (hbridge : ∀ (j : ℕ) (g : RootPolynomialChain r n (j + 1))
      (U : RootWedge r j),
      fullRootExteriorBracket r n
          (rootPolynomialChainZeroExtension r n (j + 1) g) U.val =
        rootBracketBoundary r n j g U) :
    rootActionBoundary r n k
          (rootActionBoundary r n (k + 1) f) T +
        rootActionBoundary r n k
          (rootBracketBoundary r n (k + 1) f) T +
        rootBracketBoundary r n k
          (rootActionBoundary r n (k + 1) f) T = 0 := by
  classical
  have hB {j : ℕ} (g : RootPolynomialChain r n (j + 1)) :
      fullRootExteriorBracket r n
          (rootPolynomialChainZeroExtension r n (j + 1) g) =
        rootPolynomialChainZeroExtension r n j
          (rootBracketBoundary r n j g) :=
    fullRootExteriorBracket_zeroExtension_eq_zeroExtension_of_apply
      g (hbridge j g)
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 2) f) T.val)
    (fullRootExteriorAction_square_add_mixed_eq_zero r n)
  simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply,
    LinearMap.zero_apply, Pi.zero_apply] at hfull
  rw [fullRootExteriorAction_zeroExtension_eq_zeroExtension f,
    hB f] at hfull
  rw [fullRootExteriorAction_zeroExtension_apply,
    fullRootExteriorAction_zeroExtension_apply,
    hbridge] at hfull
  exact hfull

theorem fullRootExteriorBracket_zeroExtension_eq_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1)) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) =
      rootPolynomialChainZeroExtension r n k
        (rootBracketBoundary r n k f) := by
  apply fullRootExteriorBracket_zeroExtension_eq_zeroExtension_of_apply
  intro T
  exact fullRootExteriorBracket_zeroExtension_apply f T

theorem rootActionBracketBoundary_mixed_square_eq_zero
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 2))
    (T : RootWedge r k) :
    rootActionBoundary r n k
          (rootActionBoundary r n (k + 1) f) T +
        rootActionBoundary r n k
          (rootBracketBoundary r n (k + 1) f) T +
        rootBracketBoundary r n k
          (rootActionBoundary r n (k + 1) f) T = 0 := by
  apply rootActionBracketBoundary_mixed_square_eq_zero_of_bridge f T
  intro j g U
  exact fullRootExteriorBracket_zeroExtension_apply g U

theorem rootBracketBoundary_comp_self_apply_eq_zero
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 2))
    (T : RootWedge r k) :
    rootBracketBoundary r n k
        (rootBracketBoundary r n (k + 1) f) T = 0 := by
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 2) f) T.val)
    (fullRootExteriorBracket_mul_self_zero r n)
  simp only [Module.End.mul_apply, LinearMap.zero_apply,
    Pi.zero_apply] at hfull
  rw [fullRootExteriorBracket_zeroExtension_eq_zeroExtension f,
    fullRootExteriorBracket_zeroExtension_apply] at hfull
  exact hfull

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 800000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

private theorem lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d
    {r n : ℕ} (α β γ : PositiveRoot r)
    (f : FullRootExteriorPolynomialChain r n)
    (S : Finset (PositiveRoot r)) :
    (fullRootExteriorPolynomialAction r n γ *
      (actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootContraction (PolynomialSpace r n) β)) f S =
      if hα : α ∈ S then
        if hβ : β ∈ S.erase α then 0
        else (realExteriorRootSign S α *
            realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootOperator n γ (f (insert β (S.erase α)))
      else 0 := by
  classical
  by_cases hα : α ∈ S
  · by_cases hβ : β ∈ S.erase α
    · simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true]
      split
      · simp only [smul_zero, map_zero]
      · next h =>
          exfalso
          apply h
          simpa only [Finset.mem_erase] using hβ
    · simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true, dite_false, map_smul]
      split
      · next h =>
          exfalso
          apply hβ
          simpa only [Finset.mem_erase] using h
      · simp only [map_smul, smul_smul]
        congr 2
        · congr 1
          ext δ
          simp
        · congr 1
          ext δ
          simp
  · simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply,
      actualExteriorRootCreation_apply, hα, ite_false, dite_false, map_zero]

theorem fullRootExteriorLowerRootStructureIncidence_zeroExtension_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    fullRootExteriorLowerRootStructureIncidence r n
        (rootPolynomialChainZeroExtension r n k
          (rootJointHarmonicPolynomialInclusion n lam k f)) S.val.val =
      -(((rootJointHarmonicActionLowerRootStructureCross n lam k f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  classical
  rw [rootJointHarmonicActionLowerRootStructureCross_apply_coe,
    ← Finset.sum_neg_distrib]
  unfold fullRootExteriorLowerRootStructureIncidence
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val.val
  · rw [dif_pos hα, ← Finset.sum_neg_distrib]
    have hkpos : 0 < k := by
      have hcardpos : 0 < S.val.val.card :=
        Finset.card_pos.mpr ⟨α, hα⟩
      simpa [S.val.property] using hcardpos
    apply Finset.sum_congr rfl
    intro β _
    by_cases hβ : β ∈ S.val.val
    · rw [dif_pos hβ]
      simp only [neg_zero]
      apply Finset.sum_eq_zero
      intro γ _
      by_cases heq : β = α
      · subst β
        simp [rootStructureConstant_output_eq_right_zero]
      · have herase : β ∈ S.val.val.erase α := by
          simp [hβ, heq]
        rw [lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
        simp [hα, herase]
    · rw [dif_neg hβ]
      have herase : β ∉ S.val.val.erase α := by
        exact fun h => hβ (Finset.mem_of_mem_erase h)
      by_cases hadm : ∀ i,
          0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i
      · rw [dif_pos hadm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro γ _
        by_cases hγ : rootStructureConstant α γ β = 0
        · rw [dif_pos hγ]
          have hγ' : rootStructureConstant γ α β = 0 := by
            rw [rootStructureConstant_swap, hγ, neg_zero]
          simp [hγ']
        · rw [dif_neg hγ, lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
          simp only [hα, herase, ↓reduceDIte]
          have hcard : (insert β (S.val.val.erase α)).card = k := by
            rw [Finset.card_insert_of_notMem herase,
              Finset.card_erase_of_mem hα, S.val.property]
            omega
          let W : RootWedge r k :=
            ⟨insert β (S.val.val.erase α), hcard⟩
          let U : AdmissibleRootWedge lam k := ⟨W, hadm⟩
          have hswap :
              rootAdmissibleSwap lam S α β hα hβ hadm = U := by
            apply Subtype.ext
            apply Subtype.ext
            rfl
          have hinclusion :
              rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f)
                  (insert β (S.val.val.erase α)) =
                ((f U).val : PolynomialSpace r n) := by
            change
              rootPolynomialChainZeroExtension r n k
                (rootJointHarmonicPolynomialInclusion n lam k f) W.val = _
            rw [rootPolynomialChainZeroExtension_wedge]
            change rootJointHarmonicPolynomialInclusion n lam k f U.val = _
            exact rootJointHarmonicPolynomialInclusion_apply_admissible lam f U
          rw [hinclusion, hswap, rootStructureConstant_swap α γ β]
          change
            (-rootStructureConstant α γ β) •
              ((realExteriorRootSign S.val.val α *
                realExteriorRootSign (insert β (S.val.val.erase α)) β) •
                positiveRootOperator n γ
                  ((f U).val : PolynomialSpace r n)) =
              -((rootSwapExteriorHodgeSign S α β *
                rootStructureConstant α γ β) •
                polarization r n (positiveRootSecond γ)
                  (positiveRootFirst γ) ((f U).val : PolynomialSpace r n))
          unfold rootSwapExteriorHodgeSign positiveRootOperator
          rw [smul_smul, ← neg_smul]
          congr 1
          ring
      · rw [dif_neg hadm]
        simp only [neg_zero]
        apply Finset.sum_eq_zero
        intro γ _
        rw [lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
        simp only [hα, herase, ↓reduceDIte]
        have hcard : (insert β (S.val.val.erase α)).card = k := by
          rw [Finset.card_insert_of_notMem herase,
            Finset.card_erase_of_mem hα, S.val.property]
          omega
        let W : RootWedge r k :=
          ⟨insert β (S.val.val.erase α), hcard⟩
        have hzero :
            rootJointHarmonicPolynomialInclusion n lam k f W = 0 := by
          simp [rootJointHarmonicPolynomialInclusion, W, hadm]
        change
          rootStructureConstant γ α β •
            ((realExteriorRootSign S.val.val α *
              realExteriorRootSign (insert β (S.val.val.erase α)) β) •
              positiveRootOperator n γ
                (rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f) W.val)) = 0
        rw [rootPolynomialChainZeroExtension_wedge, hzero, map_zero]
        simp
  · rw [dif_neg hα]
    simp only [neg_zero]
    apply Finset.sum_eq_zero
    intro β _
    apply Finset.sum_eq_zero
    intro γ _
    rw [lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
    simp [hα]

section ExteriorTranspose

local instance positiveRootHodgeLowerDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

theorem actualOrderedRootBracketCoboundaryAtom_single_transpose
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (α β γ : PositiveRoot r) (p : PolynomialSpace r n) :
    (actualExteriorRootCreation (PolynomialSpace r n) α *
      (actualExteriorRootCreation (PolynomialSpace r n) β *
        actualExteriorRootContraction (PolynomialSpace r n) γ))
        (Pi.single T.val p) S.val =
      fullRootExteriorBracketAtom r n α β γ
        (Pi.single S.val p) T.val := by
  classical
  rw [fullRootExteriorBracketAtom_single_apply]
  simp only [Module.End.mul_apply, actualExteriorRootCreation_apply,
    actualExteriorRootContraction_apply, Pi.single_apply]
  by_cases hα : α ∈ S.val
  · by_cases hβ : β ∈ S.val.erase α
    · by_cases hγ : γ ∈ (S.val.erase α).erase β
      · simp [hα, hβ, hγ]
      · by_cases hT : T.val = insert γ ((S.val.erase α).erase β)
        · rw [hT]
          simp [hα, hβ, hγ, smul_smul, mul_assoc]
        · simp [hα, hβ, hγ, hT, Ne.symm hT]
    · simp [hα, hβ]
  · simp [hα]

theorem actualOrderedRootBracketCoboundary_single_apply
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (p : PolynomialSpace r n) :
    actualOrderedRootBracketCoboundary
        (M := PolynomialSpace r n) (r := r)
          (Pi.single T.val p) S.val =
      rootBracketBoundaryCoefficient S T • p := by
  classical
  rw [← fullRootExteriorBracket_single_apply S T p,
    actualOrderedRootBracketCoboundary_eq_ordered_sum]
  unfold fullRootExteriorBracket
  simp only [LinearMap.sum_apply, Finset.sum_apply, ite_apply,
    apply_ite, LinearMap.zero_apply, Pi.zero_apply,
    LinearMap.smul_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · apply Finset.sum_congr rfl
    intro γ _
    congr 1
    exact actualOrderedRootBracketCoboundaryAtom_single_transpose
      S T α β γ p
  · rfl

end ExteriorTranspose

theorem actualOrderedRootBracketCoboundary_zeroExtension_apply
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    actualOrderedRootBracketCoboundary
        (M := PolynomialSpace r n) (r := r)
          (rootPolynomialChainZeroExtension r n k f) S.val =
      rootBracketCoboundary r n k f S := by
  classical
  apply actualOrderedRootBracketCoboundary_zeroExtension_apply_of_single
  intro T p
  convert actualOrderedRootBracketCoboundary_single_apply S T p using 1
  apply congrArg (fun h : FullRootExteriorPolynomialChain r n =>
    actualOrderedRootBracketCoboundary
      (M := PolynomialSpace r n) (r := r) h S.val)
  funext U
  by_cases hU : U = T.val <;> simp [hU]

theorem actualOrderedRootBracketCoboundary_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n k) :
    actualOrderedRootBracketCoboundary
        (M := PolynomialSpace r n) (r := r)
          (rootPolynomialChainZeroExtension r n k f) =
      rootPolynomialChainZeroExtension r n (k + 1)
        (rootBracketCoboundary r n k f) := by
  classical
  funext S
  by_cases hS : S.card = k + 1
  · rw [rootPolynomialChainZeroExtension_apply, dif_pos hS]
    exact actualOrderedRootBracketCoboundary_zeroExtension_apply
      f ⟨S, hS⟩
  · rw [actualOrderedRootBracketCoboundary_zeroExtension_of_card_ne
      f S hS]
    simp [rootPolynomialChainZeroExtension_apply, hS]

theorem rootJointHarmonicBracketActionMixed_add_lowerStructure_eq_zero
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicBracketActionMixed n lam k +
      rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0 := by
  apply LinearMap.ext
  intro f
  funext S
  apply Subtype.ext
  apply Subtype.ext
  let g : RootPolynomialChain r n (k + 1) :=
    rootJointHarmonicPolynomialInclusion n lam (k + 1) f
  have hmixed := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_bracketActionMixed_intertwines lam) f
  have hmixedS := congrFun hmixed S.val
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 1) g) S.val.val)
    (fullRootExteriorAction_orderedBracketCoboundary_anticommute
      (r := r) (n := n))
  simp only [LinearMap.add_apply, Pi.add_apply,
    Module.End.mul_apply] at hfull
  rw [actualOrderedRootBracketCoboundary_zeroExtension g,
    fullRootExteriorAction_zeroExtension_eq_zeroExtension,
    fullRootExteriorAction_zeroExtension_eq_zeroExtension g,
    actualOrderedRootBracketCoboundary_zeroExtension,
    rootPolynomialChainZeroExtension_wedge,
    rootPolynomialChainZeroExtension_wedge] at hfull
  change
    (((rootJointHarmonicBracketActionMixed n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
      (((rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (rootJointHarmonicBracketActionMixed n lam k f) S.val =
      rootPolynomialBracketActionMixed r n k g S.val at hmixedS
  rw [rootJointHarmonicPolynomialInclusion_apply_admissible] at hmixedS
  rw [hmixedS]
  change
    rootBracketCoboundary r n k (rootActionBoundary r n k g) S.val +
        rootActionBoundary r n (k + 1)
          (rootBracketCoboundary r n (k + 1) g) S.val +
      (((rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  rw [add_comm
    (rootBracketCoboundary r n k (rootActionBoundary r n k g) S.val)
    (rootActionBoundary r n (k + 1)
      (rootBracketCoboundary r n (k + 1) g) S.val), hfull]
  rw [fullRootExteriorLowerRootStructureIncidence_zeroExtension_apply lam f S]
  exact neg_add_cancel _

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open scoped BigOperators

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

theorem actualExteriorRootCreation_creation_contraction_contraction_anticommute
    (a b c d : ι) :
    actualExteriorRootCreation M a *
          (actualExteriorRootCreation M b *
            (actualExteriorRootContraction M c *
              actualExteriorRootContraction M d)) +
        (actualExteriorRootCreation M b *
          (actualExteriorRootContraction M c *
            actualExteriorRootContraction M d)) *
          actualExteriorRootCreation M a =
      (if a = d then
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M c else 0) -
      (if a = c then
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M d else 0) := by
  have hac := actualExteriorRootContraction_creation_anticommute
    (M := M) c a
  have had := actualExteriorRootContraction_creation_anticommute
    (M := M) d a
  have hab := actualExteriorRootCreation_anticommute
    (M := M) a b
  calc
    _ =
        -(actualExteriorRootCreation M b *
          (actualExteriorRootContraction M c *
            actualExteriorRootCreation M a +
            actualExteriorRootCreation M a *
              actualExteriorRootContraction M c) *
              actualExteriorRootContraction M d) +
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M c *
            (actualExteriorRootContraction M d *
              actualExteriorRootCreation M a +
              actualExteriorRootCreation M a *
                actualExteriorRootContraction M d) +
        (actualExteriorRootCreation M a *
          actualExteriorRootCreation M b +
          actualExteriorRootCreation M b *
            actualExteriorRootCreation M a) *
              actualExteriorRootContraction M c *
                actualExteriorRootContraction M d := by
          noncomm_ring
    _ = _ := by
      rw [hac, had, hab]
      by_cases hc : c = a
      · subst c
        by_cases hd : d = a
        · subst d
          simp
        · have hda : a ≠ d := Ne.symm hd
          simp [hd, hda]
      · have hac' : a ≠ c := Ne.symm hc
        by_cases hd : d = a
        · subst d
          simp [hc, hac']
        · have had' : a ≠ d := Ne.symm hd
          simp [hc, hac', hd, had']

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators

attribute [local instance] Classical.propDecidable

open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorUpperPolynomialAction_creation_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorUpperPolynomialAction r n α *
        actualExteriorRootCreation (PolynomialSpace r n) β =
      actualExteriorRootCreation (PolynomialSpace r n) β *
        fullRootExteriorUpperPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorUpperPolynomialAction_apply,
    actualExteriorRootCreation_apply]
  split_ifs <;> simp

theorem fullRootExteriorUpperPolynomialAction_contraction_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorUpperPolynomialAction r n α *
        actualExteriorRootContraction (PolynomialSpace r n) β =
      actualExteriorRootContraction (PolynomialSpace r n) β *
        fullRootExteriorUpperPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorUpperPolynomialAction_apply,
    actualExteriorRootContraction_apply]
  split_ifs <;> simp

def fullRootExteriorUpperActionAtom (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  fullRootExteriorUpperPolynomialAction r n α *
    actualExteriorRootCreation (PolynomialSpace r n) α

theorem fullRootExteriorUpperPolynomialAction_bracketAtom_commute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorUpperPolynomialAction r n δ *
        fullRootExteriorBracketAtom r n α β γ =
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorUpperPolynomialAction r n δ := by
  let P := fullRootExteriorUpperPolynomialAction r n δ
  let E := actualExteriorRootCreation (PolynomialSpace r n) γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hE : P * E = E * P :=
    fullRootExteriorUpperPolynomialAction_creation_commute δ γ
  have hβ : P * Cβ = Cβ * P :=
    fullRootExteriorUpperPolynomialAction_contraction_commute δ β
  have hα : P * Cα = Cα * P :=
    fullRootExteriorUpperPolynomialAction_contraction_commute δ α
  change P * (E * (Cβ * Cα)) = (E * (Cβ * Cα)) * P
  calc
    P * (E * (Cβ * Cα)) = (P * E) * (Cβ * Cα) := by noncomm_ring
    _ = (E * P) * (Cβ * Cα) := by rw [hE]
    _ = E * (P * Cβ) * Cα := by noncomm_ring
    _ = E * (Cβ * P) * Cα := by rw [hβ]
    _ = E * Cβ * (P * Cα) := by noncomm_ring
    _ = E * Cβ * (Cα * P) := by rw [hα]
    _ = (E * (Cβ * Cα)) * P := by noncomm_ring

theorem fullRootExteriorUpperActionAtom_bracketAtom_anticommute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorUpperActionAtom r n δ *
        fullRootExteriorBracketAtom r n α β γ +
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorUpperActionAtom r n δ =
      (if δ = α then
        fullRootExteriorUpperPolynomialAction r n α *
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            actualExteriorRootContraction (PolynomialSpace r n) β)
        else 0) -
      (if δ = β then
        fullRootExteriorUpperPolynomialAction r n β *
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            actualExteriorRootContraction (PolynomialSpace r n) α)
        else 0) := by
  classical
  let P := fullRootExteriorUpperPolynomialAction r n δ
  let E := actualExteriorRootCreation (PolynomialSpace r n) δ
  let J := fullRootExteriorBracketAtom r n α β γ
  let Eγ := actualExteriorRootCreation (PolynomialSpace r n) γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hcomm : P * J = J * P :=
    fullRootExteriorUpperPolynomialAction_bracketAtom_commute δ α β γ
  have hcar : E * J + J * E =
      (if δ = α then Eγ * Cβ else 0) -
        (if δ = β then Eγ * Cα else 0) := by
    by_cases hδα : δ = α <;> by_cases hδβ : δ = β
    all_goals
      simpa [E, J, Eγ, Cβ, Cα, fullRootExteriorBracketAtom,
        hδα, hδβ] using
        actualExteriorRootCreation_creation_contraction_contraction_anticommute
          (M := PolynomialSpace r n) δ γ β α
  change
    (P * E) * J + J * (P * E) =
      (if δ = α then
        fullRootExteriorUpperPolynomialAction r n α * (Eγ * Cβ) else 0) -
      (if δ = β then
        fullRootExteriorUpperPolynomialAction r n β * (Eγ * Cα) else 0)
  calc
    (P * E) * J + J * (P * E) =
        P * (E * J) + (J * P) * E := by noncomm_ring
    _ = P * (E * J) + (P * J) * E := by rw [← hcomm]
    _ = P * (E * J + J * E) := by noncomm_ring
    _ = P * ((if δ = α then Eγ * Cβ else 0) -
        (if δ = β then Eγ * Cα else 0)) := by rw [hcar]
    _ = _ := by
      split_ifs <;> simp_all [P, mul_sub] <;> try abel
      simpa only [neg_one_zsmul] using
        mul_neg (fullRootExteriorUpperPolynomialAction r n β) (Eγ * Cα)

theorem fullRootExteriorActionCoboundary_bracketAtom_anticommute
    {r n : ℕ} (α β γ : PositiveRoot r) :
    fullRootExteriorActionCoboundary r n *
        fullRootExteriorBracketAtom r n α β γ +
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorActionCoboundary r n =
      fullRootExteriorUpperPolynomialAction r n α *
        (actualExteriorRootCreation (PolynomialSpace r n) γ *
          actualExteriorRootContraction (PolynomialSpace r n) β) -
      fullRootExteriorUpperPolynomialAction r n β *
        (actualExteriorRootCreation (PolynomialSpace r n) γ *
          actualExteriorRootContraction (PolynomialSpace r n) α) := by
  classical
  change
    (∑ δ : PositiveRoot r, fullRootExteriorUpperActionAtom r n δ) *
        fullRootExteriorBracketAtom r n α β γ +
      fullRootExteriorBracketAtom r n α β γ *
        (∑ δ : PositiveRoot r, fullRootExteriorUpperActionAtom r n δ) = _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [fullRootExteriorUpperActionAtom_bracketAtom_anticommute,
    Finset.sum_sub_distrib]
  simp

theorem fullRootExteriorActionCoboundary_bracket_anticommute
    (r n : ℕ) :
    fullRootExteriorActionCoboundary r n *
        fullRootExteriorBracket r n +
      fullRootExteriorBracket r n *
        fullRootExteriorActionCoboundary r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorUpperPolynomialAction r n α *
                (actualExteriorRootCreation (PolynomialSpace r n) γ *
                  actualExteriorRootContraction (PolynomialSpace r n) β) -
               fullRootExteriorUpperPolynomialAction r n β *
                (actualExteriorRootCreation (PolynomialSpace r n) γ *
                  actualExteriorRootContraction (PolynomialSpace r n) α))
        else 0 := by
  classical
  unfold fullRootExteriorBracket
  simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, mul_smul_comm, smul_mul_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [← smul_add,
      fullRootExteriorActionCoboundary_bracketAtom_anticommute]
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorUpperStructureAtom_apply
    {r n : ℕ} (α β γ : PositiveRoot r)
    (f : FullRootExteriorPolynomialChain r n)
    (S : Finset (PositiveRoot r)) :
    (fullRootExteriorUpperPolynomialAction r n γ *
      (actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootContraction (PolynomialSpace r n) β)) f S =
      if hα : α ∈ S then
        if hβ : β ∈ S.erase α then 0
        else (realExteriorRootSign S α *
            realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n γ (f (insert β (S.erase α)))
      else 0 := by
  classical
  by_cases hα : α ∈ S
  · by_cases hβ : β ∈ S.erase α
    · simp only [Module.End.mul_apply, fullRootExteriorUpperPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true]
      split
      · simp only [smul_zero, map_zero]
      · next h =>
          exfalso
          apply h
          simpa only [Finset.mem_erase] using hβ
    · simp only [Module.End.mul_apply, fullRootExteriorUpperPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true, dite_false, map_smul]
      split
      · next h =>
          exfalso
          apply hβ
          simpa only [Finset.mem_erase] using h
      · simp only [map_smul, smul_smul]
        congr 2
        · congr 1
          ext δ
          simp
        · congr 1
          ext δ
          simp
  · simp only [Module.End.mul_apply, fullRootExteriorUpperPolynomialAction_apply,
      actualExteriorRootCreation_apply, hα, ite_false, dite_false, map_zero]

theorem rootJointHarmonicActionUpperRootStructureCross_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionUpperRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant β γ α = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant β γ α) •
                  polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionUpperRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapUpperStructureEdge_coe]
    · simp
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootJointHarmonicActionBracketMixed {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  (weightedExteriorActionCoboundary n lam k).comp
      (weightedRootBracketBoundary n lam k) +
    (weightedRootBracketBoundary n lam (k + 1)).comp
      (weightedExteriorActionCoboundary n lam (k + 1))

def rootJointHarmonicFullMixedHodge {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  (weightedExteriorActionCoboundary n lam k).comp
      (weightedRootBracketBoundary n lam k) +
    (weightedRootBracketCoboundary n lam k).comp
      (weightedExteriorActionDifferential n lam k) +
    (weightedExteriorActionDifferential n lam (k + 1)).comp
      (weightedRootBracketCoboundary n lam (k + 1)) +
    (weightedRootBracketBoundary n lam (k + 1)).comp
      (weightedExteriorActionCoboundary n lam (k + 1))

theorem rootJointHarmonicFullMixedHodge_eq_halves
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicFullMixedHodge n lam k =
      rootJointHarmonicActionBracketMixed n lam k +
        ((weightedRootBracketCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedRootBracketCoboundary n lam (k + 1))) := by
  unfold rootJointHarmonicFullMixedHodge rootJointHarmonicActionBracketMixed
  abel

theorem rootJointHarmonicFullMixedHodge_eq_actionBracket_add_bracketAction
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicFullMixedHodge n lam k =
      rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicBracketActionMixed n lam k := by
  rw [rootJointHarmonicFullMixedHodge_eq_halves]
  rfl

theorem rootJointHarmonicFullMixedHodge_add_offDiagonal_eq_zero_of_halves
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hupper : rootJointHarmonicActionBracketMixed n lam k +
      rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0)
    (hlower : rootJointHarmonicBracketActionMixed n lam k +
      rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0) :
    rootJointHarmonicFullMixedHodge n lam k +
      rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) = 0 := by
  rw [rootJointHarmonicFullMixedHodge_eq_actionBracket_add_bracketAction]
  unfold rootJointHarmonicActionHodgeOffDiagonal
  calc
    (rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicBracketActionMixed n lam k) +
      (rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1)) =
      (rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicActionUpperRootStructureCross n lam (k + 1)) +
      (rootJointHarmonicBracketActionMixed n lam k +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1)) :=
      add_add_add_comm _ _ _ _
    _ = 0 := by rw [hupper, hlower, add_zero]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

def rootPolynomialActionBracketMixed (r n k : ℕ) :
    RootPolynomialChain r n (k + 1) →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) :=
  (rootActionCoboundary r n k).comp (rootBracketBoundary r n k) +
    (rootBracketBoundary r n (k + 1)).comp
      (rootActionCoboundary r n (k + 1))

theorem rootJointHarmonicPolynomialInclusion_actionBracketMixed_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (rootJointHarmonicActionBracketMixed n lam k) =
      (rootPolynomialActionBracketMixed r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  apply LinearMap.ext
  intro f
  have hfirst := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_actionCoboundary_intertwines
      (n := n) (k := k) lam)
    (weightedRootBracketBoundary n lam k f)
  have hsecond := congrArg (rootActionCoboundary r n k)
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_bracket_intertwines
        (n := n) (k := k) lam) f)
  have hthird := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_bracket_intertwines
      (n := n) (k := k + 1) lam)
    (weightedExteriorActionCoboundary n lam (k + 1) f)
  have hfourth := congrArg (rootBracketBoundary r n (k + 1))
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_actionCoboundary_intertwines
        (n := n) (k := k + 1) lam) f)
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (weightedExteriorActionCoboundary n lam k
          (weightedRootBracketBoundary n lam k f) +
          weightedRootBracketBoundary n lam (k + 1)
            (weightedExteriorActionCoboundary n lam (k + 1) f)) =
      rootActionCoboundary r n k
          (rootBracketBoundary r n k
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f)) +
        rootBracketBoundary r n (k + 1)
          (rootActionCoboundary r n (k + 1)
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f))
  rw [map_add]
  exact congrArg₂ (· + ·) (hfirst.trans hsecond) (hthird.trans hfourth)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

attribute [local instance] Classical.propDecidable

def fullRootExteriorUpperRootStructureIncidence (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r, ∑ γ : PositiveRoot r,
    rootStructureConstant β γ α •
      (fullRootExteriorUpperPolynomialAction r n γ *
        (actualExteriorRootCreation (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β))

theorem rootStructureConstant_output_eq_left_zero {r : ℕ}
    (α β : PositiveRoot r) : rootStructureConstant α β α = 0 := by
  calc
    rootStructureConstant α β α = -rootStructureConstant β α α :=
      rootStructureConstant_swap β α α
    _ = 0 := by rw [rootStructureConstant_output_eq_right_zero, neg_zero]

theorem sum_root_pairs_eq_ordered_add_reverse
    {r : ℕ} {V : Type*} [AddCommGroup V]
    (F : PositiveRoot r → PositiveRoot r → V)
    (hzero : ∀ α β, ¬ α < β → ¬ β < α → F α β = 0) :
    (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β + F β α else 0 := by
  classical
  have hsplit :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then F α β else 0) +
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if β < α then F α β else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    by_cases hαβ : α < β
    · have hβα : ¬ β < α := (lt_asymm hαβ)
      simp [hαβ, hβα]
    · by_cases hβα : β < α
      · simp [hαβ, hβα]
      · simp [hαβ, hβα, hzero α β hαβ hβα]
  have hreverse :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if β < α then F α β else 0) =
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F β α else 0) := by
    rw [Finset.sum_comm]
  rw [hsplit, hreverse, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs <;> simp

theorem fullRootExteriorActionCoboundary_bracket_eq_neg_upperStructure
    (r n : ℕ) :
    fullRootExteriorActionCoboundary r n * fullRootExteriorBracket r n +
      fullRootExteriorBracket r n * fullRootExteriorActionCoboundary r n =
      -fullRootExteriorUpperRootStructureIncidence r n := by
  classical
  rw [fullRootExteriorActionCoboundary_bracket_anticommute]
  let F : PositiveRoot r → PositiveRoot r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
    fun α β => ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        (fullRootExteriorUpperPolynomialAction r n β *
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            actualExteriorRootContraction (PolynomialSpace r n) α))
  have hzero : ∀ α β : PositiveRoot r,
      ¬ α < β → ¬ β < α → F α β = 0 := by
    intro α β hαβ hβα
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ _
    rw [rootStructureConstant_eq_zero_of_incomparable α β γ hαβ hβα]
    simp
  have hsplit := sum_root_pairs_eq_ordered_add_reverse F hzero
  have hincidence : fullRootExteriorUpperRootStructureIncidence r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β := by
    unfold fullRootExteriorUpperRootStructureIncidence
    dsimp [F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_comm]
  rw [hincidence, hsplit, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · dsimp [F]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [rootStructureConstant_swap β α γ]
    module
  · simp

theorem fullRootExteriorUpperRootStructureIncidence_zeroExtension_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    fullRootExteriorUpperRootStructureIncidence r n
        (rootPolynomialChainZeroExtension r n k
          (rootJointHarmonicPolynomialInclusion n lam k f)) S.val.val =
      (((rootJointHarmonicActionUpperRootStructureCross n lam k f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  classical
  rw [rootJointHarmonicActionUpperRootStructureCross_apply_coe]
  unfold fullRootExteriorUpperRootStructureIncidence
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val.val
  · rw [dif_pos hα]
    have hkpos : 0 < k := by
      have hcardpos : 0 < S.val.val.card := Finset.card_pos.mpr ⟨α, hα⟩
      simpa [S.val.property] using hcardpos
    apply Finset.sum_congr rfl
    intro β _
    by_cases hβ : β ∈ S.val.val
    · rw [dif_pos hβ]
      apply Finset.sum_eq_zero
      intro γ _
      by_cases heq : β = α
      · subst β
        simp [rootStructureConstant_output_eq_left_zero]
      · have herase : β ∈ S.val.val.erase α := by
          simp [hβ, heq]
        rw [fullRootExteriorUpperStructureAtom_apply]
        simp [hα, herase]
    · rw [dif_neg hβ]
      have herase : β ∉ S.val.val.erase α := by
        exact fun h => hβ (Finset.mem_of_mem_erase h)
      by_cases hadm : ∀ i,
          0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i
      · rw [dif_pos hadm]
        apply Finset.sum_congr rfl
        intro γ _
        by_cases hγ : rootStructureConstant β γ α = 0
        · rw [dif_pos hγ]
          simp [hγ]
        · rw [dif_neg hγ, fullRootExteriorUpperStructureAtom_apply]
          simp only [hα, herase, ↓reduceIte]
          have hcard : (insert β (S.val.val.erase α)).card = k := by
            rw [Finset.card_insert_of_notMem herase,
              Finset.card_erase_of_mem hα, S.val.property]
            omega
          let W : RootWedge r k :=
            ⟨insert β (S.val.val.erase α), hcard⟩
          let U : AdmissibleRootWedge lam k := ⟨W, hadm⟩
          have hswap :
              rootAdmissibleSwap lam S α β hα hβ hadm = U := by
            apply Subtype.ext
            apply Subtype.ext
            rfl
          have hinclusion :
              rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f)
                  (insert β (S.val.val.erase α)) =
                ((f U).val : PolynomialSpace r n) := by
            change
              rootPolynomialChainZeroExtension r n k
                (rootJointHarmonicPolynomialInclusion n lam k f) W.val = _
            rw [rootPolynomialChainZeroExtension_wedge]
            change rootJointHarmonicPolynomialInclusion n lam k f U.val = _
            exact rootJointHarmonicPolynomialInclusion_apply_admissible lam f U
          rw [hinclusion, hswap]
          change
            rootStructureConstant β γ α •
              ((realExteriorRootSign S.val.val α *
                realExteriorRootSign (insert β (S.val.val.erase α)) β) •
                positiveRootUpperOperator n γ
                  ((f U).val : PolynomialSpace r n)) =
            (rootSwapExteriorHodgeSign S α β *
              rootStructureConstant β γ α) •
              polarization r n (positiveRootFirst γ)
                (positiveRootSecond γ) ((f U).val : PolynomialSpace r n)
          unfold rootSwapExteriorHodgeSign positiveRootUpperOperator
          rw [smul_smul]
          congr 1
          ring
      · rw [dif_neg hadm]
        apply Finset.sum_eq_zero
        intro γ _
        rw [fullRootExteriorUpperStructureAtom_apply]
        simp only [hα, herase, ↓reduceIte]
        have hcard : (insert β (S.val.val.erase α)).card = k := by
          rw [Finset.card_insert_of_notMem herase,
            Finset.card_erase_of_mem hα, S.val.property]
          omega
        let W : RootWedge r k :=
          ⟨insert β (S.val.val.erase α), hcard⟩
        have hzero :
            rootJointHarmonicPolynomialInclusion n lam k f W = 0 := by
          simp [rootJointHarmonicPolynomialInclusion, W, hadm]
        change
          rootStructureConstant β γ α •
            ((realExteriorRootSign S.val.val α *
              realExteriorRootSign (insert β (S.val.val.erase α)) β) •
              positiveRootUpperOperator n γ
                (rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f) W.val)) = 0
        rw [rootPolynomialChainZeroExtension_wedge, hzero, map_zero]
        simp
  · rw [dif_neg hα]
    apply Finset.sum_eq_zero
    intro β _
    apply Finset.sum_eq_zero
    intro γ _
    rw [fullRootExteriorUpperStructureAtom_apply]
    simp [hα]

theorem rootJointHarmonicActionBracketMixed_add_upperStructure_eq_zero
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicActionBracketMixed n lam k +
      rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0 := by
  apply LinearMap.ext
  intro f
  funext S
  apply Subtype.ext
  apply Subtype.ext
  let g : RootPolynomialChain r n (k + 1) :=
    rootJointHarmonicPolynomialInclusion n lam (k + 1) f
  have hmixed := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_actionBracketMixed_intertwines lam) f
  have hmixedS := congrFun hmixed S.val
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 1) g) S.val.val)
    (fullRootExteriorActionCoboundary_bracket_eq_neg_upperStructure r n)
  simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply,
    LinearMap.neg_apply, Pi.neg_apply] at hfull
  rw [fullRootExteriorBracket_zeroExtension_eq_zeroExtension g,
    ← rootActionCoboundary_zeroExtension,
    ← rootActionCoboundary_zeroExtension g,
    fullRootExteriorBracket_zeroExtension_eq_zeroExtension,
    rootPolynomialChainZeroExtension_wedge,
    rootPolynomialChainZeroExtension_wedge] at hfull
  change
    (((rootJointHarmonicActionBracketMixed n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
      (((rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (rootJointHarmonicActionBracketMixed n lam k f) S.val =
      rootPolynomialActionBracketMixed r n k g S.val at hmixedS
  rw [rootJointHarmonicPolynomialInclusion_apply_admissible] at hmixedS
  rw [hmixedS]
  change
    rootActionCoboundary r n k (rootBracketBoundary r n k g) S.val +
        rootBracketBoundary r n (k + 1)
          (rootActionCoboundary r n (k + 1) g) S.val +
      (((rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  rw [hfull]
  rw [fullRootExteriorUpperRootStructureIncidence_zeroExtension_apply lam f S]
  exact neg_add_cancel _

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootChevalleyEilenbergBoundary_comp_self_of_actionBracket
    (r n k : ℕ)
    (ha :
      (rootActionBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
        (rootActionBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) +
        (rootBracketBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) = 0)
    (hb :
      (rootBracketBoundary r n k).comp
        (rootBracketBoundary r n (k + 1)) = 0) :
    (rootChevalleyEilenbergBoundary r n k).comp
      (rootChevalleyEilenbergBoundary r n (k + 1)) = 0 := by
  change
    (rootActionBoundary r n k + rootBracketBoundary r n k).comp
      (rootActionBoundary r n (k + 1) +
        rootBracketBoundary r n (k + 1)) = 0
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
  have hreassoc :
      (rootActionBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
        (rootActionBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) +
        ((rootBracketBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
          (rootBracketBoundary r n k).comp
            (rootBracketBoundary r n (k + 1))) =
      ((rootActionBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
        (rootActionBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) +
        (rootBracketBoundary r n k).comp
          (rootActionBoundary r n (k + 1))) +
        (rootBracketBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) := by
    abel
  rw [hreassoc, ha, hb, add_zero]

theorem weightedChevalleyEilenbergDifferential_comp_self_of_unweighted
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (h : (rootChevalleyEilenbergBoundary r n k).comp
      (rootChevalleyEilenbergBoundary r n (k + 1)) = 0) :
    (weightedChevalleyEilenbergDifferential n lam k).comp
      (weightedChevalleyEilenbergDifferential n lam (k + 1)) = 0 := by
  apply LinearMap.ext
  intro f
  apply (rootJointHarmonicPolynomialInclusion_injective lam)
  change
    rootJointHarmonicPolynomialInclusion n lam k
        (weightedChevalleyEilenbergDifferential n lam k
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f)) =
      rootJointHarmonicPolynomialInclusion n lam k 0
  rw [map_zero]
  have hfirst := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_chevalley_intertwines
      (n := n) (k := k) lam)
      (weightedChevalleyEilenbergDifferential n lam (k + 1) f)
  change
    rootJointHarmonicPolynomialInclusion n lam k
        (weightedChevalleyEilenbergDifferential n lam k
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f)) =
      rootChevalleyEilenbergBoundary r n k
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f))
    at hfirst
  have hsecond := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_chevalley_intertwines
      (n := n) (k := k + 1) lam) f
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (weightedChevalleyEilenbergDifferential n lam (k + 1) f) =
      rootChevalleyEilenbergBoundary r n (k + 1)
        (rootJointHarmonicPolynomialInclusion n lam (k + 2) f)
    at hsecond
  change
    rootJointHarmonicPolynomialInclusion n lam k
        (weightedChevalleyEilenbergDifferential n lam k
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f)) = 0
  rw [hfirst, hsecond]
  exact LinearMap.congr_fun h
    (rootJointHarmonicPolynomialInclusion n lam (k + 2) f)

end

end UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false

private theorem core_inner_comm_metriccodes2_16f8f8ca {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y : V) :
    c.inner x y = c.inner y x := by
  simpa using c.conj_inner_symm y x

private theorem core_inner_add_right_metriccodes2_16f8f8ca {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y z : V) :
    c.inner x (y + z) = c.inner x y + c.inner x z := by
  rw [core_inner_comm_metriccodes2_16f8f8ca c x (y + z), c.add_left,
    core_inner_comm_metriccodes2_16f8f8ca c y x, core_inner_comm_metriccodes2_16f8f8ca c z x]

theorem fischerCore_injective_of_coercive_add_adjoint_squares
    {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (cE : InnerProductSpace.Core ℝ E)
    (cF : InnerProductSpace.Core ℝ F)
    (cG : InnerProductSpace.Core ℝ G)
    (L : F →ₗ[ℝ] F)
    (B : F →ₗ[ℝ] E) (Bstar : E →ₗ[ℝ] F)
    (C : G →ₗ[ℝ] F) (Cstar : F →ₗ[ℝ] G)
    (hBstar : ∀ x : E, ∀ y : F,
      cF.inner (Bstar x) y = cE.inner x (B y))
    (hCstar : ∀ x : F, ∀ y : G,
      cG.inner (Cstar x) y = cF.inner x (C y))
    (hL : ∀ x : F, x ≠ 0 → 0 < cF.inner x (L x)) :
    Function.Injective
      (L + Bstar.comp B + C.comp Cstar) := by
  intro x y hxy
  apply sub_eq_zero.mp
  let z : F := x - y
  have hz : (L + Bstar.comp B + C.comp Cstar) z = 0 := by
    change (L + Bstar.comp B + C.comp Cstar) (x - y) = 0
    rw [map_sub, hxy, sub_self]
  by_contra hnonzero
  have henergy :
      cF.inner z (L z) +
        cE.inner (B z) (B z) +
        cG.inner (Cstar z) (Cstar z) = 0 := by
    have hzero :
        cF.inner z ((L + Bstar.comp B + C.comp Cstar) z) = 0 := by
      rw [hz]
      rw [core_inner_comm_metriccodes2_16f8f8ca]
      simpa using cF.smul_left z z (0 : ℝ)
    simp only [LinearMap.add_apply, LinearMap.comp_apply,
      core_inner_add_right_metriccodes2_16f8f8ca] at hzero
    have hB : cF.inner z (Bstar (B z)) =
        cE.inner (B z) (B z) := by
      rw [core_inner_comm_metriccodes2_16f8f8ca cF z (Bstar (B z))]
      exact hBstar (B z) z
    have hC : cF.inner z (C (Cstar z)) =
        cG.inner (Cstar z) (Cstar z) :=
      (hCstar z (Cstar z)).symm
    rwa [hB, hC] at hzero
  have hpositive : 0 < cF.inner z (L z) := hL z hnonzero
  have hBnonneg : 0 ≤ cE.inner (B z) (B z) := by
    simpa using cE.re_inner_nonneg (B z)
  have hCnonneg : 0 ≤ cG.inner (Cstar z) (Cstar z) := by
    simpa using cG.re_inner_nonneg (Cstar z)
  linarith

theorem bgg_range_eq_ker_of_coercive_add_adjoint_squares
    {E F G U V : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G]
    (cE : InnerProductSpace.Core ℝ E)
    (cF : InnerProductSpace.Core ℝ F)
    (cG : InnerProductSpace.Core ℝ G)
    (cU : InnerProductSpace.Core ℝ U)
    (cV : InnerProductSpace.Core ℝ V)
    (d : F →ₗ[ℝ] E) (dStar : E →ₗ[ℝ] F)
    (e : G →ₗ[ℝ] F) (eStar : F →ₗ[ℝ] G)
    (L : F →ₗ[ℝ] F)
    (B : F →ₗ[ℝ] U) (Bstar : U →ₗ[ℝ] F)
    (C : V →ₗ[ℝ] F) (Cstar : F →ₗ[ℝ] V)
    (hdStar : ∀ x : E, ∀ y : F,
      cF.inner (dStar x) y = cE.inner x (d y))
    (heStar : ∀ x : F, ∀ y : G,
      cG.inner (eStar x) y = cF.inner x (e y))
    (hBstar : ∀ x : U, ∀ y : F,
      cF.inner (Bstar x) y = cU.inner x (B y))
    (hCstar : ∀ x : F, ∀ y : V,
      cV.inner (Cstar x) y = cF.inner x (C y))
    (hchain : d.comp e = 0)
    (hdecomposition :
      dStar.comp d + e.comp eStar =
        L + Bstar.comp B + C.comp Cstar)
    (hL : ∀ x : F, x ≠ 0 → 0 < cF.inner x (L x)) :
    LinearMap.range e = LinearMap.ker d := by
  apply bgg_range_eq_ker_of_fischerCore_hodgeLaplacian_injective
    cE cF cG d dStar e eStar hdStar heStar hchain
  rw [hdecomposition]
  exact fischerCore_injective_of_coercive_add_adjoint_squares
    cU cF cV L B Bstar C Cstar hBstar hCstar hL

end

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 500000

open MetricCodes.Spherical.HigherHarmonicYoung

def weightedChevalleyEilenbergCoboundary {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  weightedExteriorActionCoboundary n lam k +
    weightedRootBracketCoboundary n lam k

private theorem ceFischerCore_inner_comm_metriccodes2_1a8ab4cc
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y : V) :
    c.inner x y = c.inner y x := by
  simpa using c.conj_inner_symm y x

private theorem ceFischerCore_add_right_metriccodes2_1a8ab4cc
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y z : V) :
    c.inner x (y + z) = c.inner x y + c.inner x z := by
  rw [ceFischerCore_inner_comm_metriccodes2_1a8ab4cc c x (y + z), c.add_left,
    ceFischerCore_inner_comm_metriccodes2_1a8ab4cc c y x,
    ceFischerCore_inner_comm_metriccodes2_1a8ab4cc c z x]

theorem weightedChevalleyEilenberg_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner
        (weightedChevalleyEilenbergDifferential n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        p (weightedChevalleyEilenbergCoboundary n lam k q) := by
  change
    (rootJointHarmonicChainFischerCore n lam k).inner
      (weightedExteriorActionDifferential n lam k p +
        weightedRootBracketBoundary n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner p
        (weightedExteriorActionCoboundary n lam k q +
          weightedRootBracketCoboundary n lam k q)
  calc
    _ = (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedExteriorActionDifferential n lam k p) q +
        (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedRootBracketBoundary n lam k p) q :=
      (rootJointHarmonicChainFischerCore n lam k).add_left _ _ _
    _ = (rootJointHarmonicChainFischerCore n lam (k + 1)).inner p
          (weightedExteriorActionCoboundary n lam k q) +
        (rootJointHarmonicChainFischerCore n lam (k + 1)).inner p
          (weightedRootBracketCoboundary n lam k q) := by
      rw [weightedExteriorActionDifferential_fischer_adjoint,
        weightedRootBracketBoundary_fischer_adjoint]
    _ = _ :=
      (ceFischerCore_add_right_metriccodes2_1a8ab4cc
        (rootJointHarmonicChainFischerCore n lam (k + 1)) p _ _).symm

theorem weightedChevalleyEilenberg_fischer_adjoint_reverse
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (p : RootJointHarmonicChain n lam (k + 1)) :
    (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        (weightedChevalleyEilenbergCoboundary n lam k q) p =
      (rootJointHarmonicChainFischerCore n lam k).inner
        q (weightedChevalleyEilenbergDifferential n lam k p) := by
  calc
    _ = (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
          p (weightedChevalleyEilenbergCoboundary n lam k q) :=
      ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _
    _ = (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedChevalleyEilenbergDifferential n lam k p) q :=
      (weightedChevalleyEilenberg_fischer_adjoint lam p q).symm
    _ = _ := ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _

theorem weightedRootBracketBoundary_fischer_adjoint_reverse
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (p : RootJointHarmonicChain n lam (k + 1)) :
    (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        (weightedRootBracketCoboundary n lam k q) p =
      (rootJointHarmonicChainFischerCore n lam k).inner
        q (weightedRootBracketBoundary n lam k p) := by
  calc
    _ = (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
          p (weightedRootBracketCoboundary n lam k q) :=
      ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _
    _ = (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedRootBracketBoundary n lam k p) q :=
      (weightedRootBracketBoundary_fischer_adjoint lam p q).symm
    _ = _ := ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _

theorem weightedChevalleyEilenberg_exact_of_hodge_diagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam)
    (L : RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1))
    (hchain :
      (weightedChevalleyEilenbergDifferential n lam k).comp
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) = 0)
    (hmixed :
      ((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) +
      ((weightedExteriorActionCoboundary n lam k).comp
          (weightedRootBracketBoundary n lam k) +
        (weightedRootBracketCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedRootBracketCoboundary n lam (k + 1)) +
        (weightedRootBracketBoundary n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) = L)
    (hLge : ∀ f : RootJointHarmonicChain n lam (k + 1),
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner f
        (rootJointHarmonicIncludedDescendingFischerLaplacian
          n lam (k + 1) f) ≤
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner f (L f)) :
    LinearMap.range
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
      LinearMap.ker
        (weightedChevalleyEilenbergDifferential n lam k) := by
  apply bgg_range_eq_ker_of_coercive_add_adjoint_squares
    (rootJointHarmonicChainFischerCore n lam k)
    (rootJointHarmonicChainFischerCore n lam (k + 1))
    (rootJointHarmonicChainFischerCore n lam (k + 2))
    (rootJointHarmonicChainFischerCore n lam k)
    (rootJointHarmonicChainFischerCore n lam (k + 2))
    (weightedChevalleyEilenbergDifferential n lam k)
    (weightedChevalleyEilenbergCoboundary n lam k)
    (weightedChevalleyEilenbergDifferential n lam (k + 1))
    (weightedChevalleyEilenbergCoboundary n lam (k + 1))
    L
    (weightedRootBracketBoundary n lam k)
    (weightedRootBracketCoboundary n lam k)
    (weightedRootBracketBoundary n lam (k + 1))
    (weightedRootBracketCoboundary n lam (k + 1))
  · intro x y
    exact weightedChevalleyEilenberg_fischer_adjoint_reverse lam x y
  · intro x y
    exact weightedChevalleyEilenberg_fischer_adjoint_reverse lam x y
  · intro x y
    exact weightedRootBracketBoundary_fischer_adjoint_reverse lam x y
  · intro x y
    exact weightedRootBracketBoundary_fischer_adjoint_reverse lam x y
  · exact hchain
  · apply LinearMap.ext
    intro f
    have h := LinearMap.congr_fun hmixed f
    simp only [LinearMap.add_apply, LinearMap.comp_apply,
      weightedChevalleyEilenbergCoboundary,
      weightedChevalleyEilenbergDifferential, map_add] at h ⊢
    rw [← h]
    abel
  · intro f hf
    exact lt_of_lt_of_le
      (rootJointHarmonicIncludedDescendingFischerLaplacian_energy_pos
        lam hdom (by omega) f hf)
      (hLge f)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonic_action_plus_mixed_hodge_eq_diagonal_of_cross_cancellation
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (haction :
      (weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1)) =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1))
    (hmixed :
      rootJointHarmonicFullMixedHodge n lam k +
        rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) = 0) :
    ((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) +
      rootJointHarmonicFullMixedHodge n lam k =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) := by
  rw [haction]
  calc
    (rootJointHarmonicHodgeDiagonal n lam (k + 1) +
        rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1)) +
        rootJointHarmonicFullMixedHodge n lam k =
      rootJointHarmonicHodgeDiagonal n lam (k + 1) +
        (rootJointHarmonicFullMixedHodge n lam k +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1)) := by
            abel
    _ = rootJointHarmonicHodgeDiagonal n lam (k + 1) := by
      rw [hmixed, add_zero]

theorem weightedChevalleyEilenberg_mixed_hodge_eq_diagonal_of_root_cross_halves
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (haction :
      (weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1)) =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1))
    (hupper :
      rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0)
    (hlower :
      rootJointHarmonicBracketActionMixed n lam k +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0) :
    ((weightedExteriorActionCoboundary n lam k).comp
        (weightedExteriorActionDifferential n lam k) +
      (weightedExteriorActionDifferential n lam (k + 1)).comp
        (weightedExteriorActionCoboundary n lam (k + 1))) +
      ((weightedExteriorActionCoboundary n lam k).comp
          (weightedRootBracketBoundary n lam k) +
        (weightedRootBracketCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedRootBracketCoboundary n lam (k + 1)) +
        (weightedRootBracketBoundary n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) =
      rootJointHarmonicHodgeDiagonal n lam (k + 1) := by
  exact rootJointHarmonic_action_plus_mixed_hodge_eq_diagonal_of_cross_cancellation
    lam haction
      (rootJointHarmonicFullMixedHodge_add_offDiagonal_eq_zero_of_halves
        lam hupper hlower)

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootActionBracketBoundary_mixed_comp_self_zero
    (r n k : ℕ) :
    (rootActionBoundary r n k).comp
        (rootActionBoundary r n (k + 1)) +
      (rootActionBoundary r n k).comp
        (rootBracketBoundary r n (k + 1)) +
      (rootBracketBoundary r n k).comp
        (rootActionBoundary r n (k + 1)) = 0 := by
  apply LinearMap.ext
  intro f
  funext T
  exact rootActionBracketBoundary_mixed_square_eq_zero f T

theorem rootBracketBoundary_comp_self_zero (r n k : ℕ) :
    (rootBracketBoundary r n k).comp
      (rootBracketBoundary r n (k + 1)) = 0 := by
  apply LinearMap.ext
  intro f
  funext T
  exact rootBracketBoundary_comp_self_apply_eq_zero f T

theorem rootChevalleyEilenbergBoundary_comp_self_zero (r n k : ℕ) :
    (rootChevalleyEilenbergBoundary r n k).comp
      (rootChevalleyEilenbergBoundary r n (k + 1)) = 0 :=
  rootChevalleyEilenbergBoundary_comp_self_of_actionBracket r n k
    (rootActionBracketBoundary_mixed_comp_self_zero r n k)
    (rootBracketBoundary_comp_self_zero r n k)

theorem weightedChevalleyEilenbergDifferential_comp_self_zero
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (weightedChevalleyEilenbergDifferential n lam k).comp
      (weightedChevalleyEilenbergDifferential n lam (k + 1)) = 0 :=
  weightedChevalleyEilenbergDifferential_comp_self_of_unweighted lam
    (rootChevalleyEilenbergBoundary_comp_self_zero r n k)

theorem weightedChevalleyEilenberg_exact_of_hodge_root_identities
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam)
    (haction :
      (weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1)) =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1))
    (hupper :
      rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0)
    (hlower :
      rootJointHarmonicBracketActionMixed n lam k +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0) :
    LinearMap.range
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
      LinearMap.ker
        (weightedChevalleyEilenbergDifferential n lam k) := by
  apply weightedChevalleyEilenberg_exact_of_hodge_diagonal
    lam hdom (rootJointHarmonicHodgeDiagonal n lam (k + 1))
  · exact weightedChevalleyEilenbergDifferential_comp_self_zero lam
  · exact weightedChevalleyEilenberg_mixed_hodge_eq_diagonal_of_root_cross_halves
      lam haction hupper hlower
  · exact rootJointHarmonicHodgeDiagonal_energy_ge_included lam

#print axioms weightedChevalleyEilenberg_exact_of_hodge_root_identities

end

end UniversalBGGRootComplex

end HigherHarmonicYoung

end Spherical

end MetricCodes

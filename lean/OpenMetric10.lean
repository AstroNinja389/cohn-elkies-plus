/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 66196–68871.
-/
import OpenMetric09

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace HigherYoungArbitraryRowDownstreamPathPairing

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowProjectedLowerOperator
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection
open MetricCodes.Spherical.HigherYoungInternalRowPolarizationDescent

theorem internalDerivative_downstreamPolarization_fischer_inner
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i < j)
    (p : HarmonicYoungSpace (n := n) lam)
    (v : PolynomialSpace r n) (k : Fin n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n))
        (polarization r n j i v) =
      -SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex j k)
          (p : PolynomialSpace r n)) v := by
  rw [SpherePacking.Fischer.polynomialInner_comm ((r + 1) * n),
    polynomialInner_polarization_harmonicLift,
    upperPolarization_internalRowDerivative lam i j hij p k,
    ← neg_one_smul ℝ,
    SpherePacking.Fischer.polynomialInner_smul_right,
    SpherePacking.Fischer.polynomialInner_comm ((r + 1) * n)]
  ring

theorem downstreamCorrectedDerivative_fischer_cross_recurrence
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a i : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) lam) (k : Fin n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n))
        (downstreamCorrectedDerivative lam a q k i) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n))
        (MvPolynomial.pderiv (variableIndex i k)
          (q : PolynomialSpace r n)) -
        ∑ j : Fin (r + 1),
          if _h : i < j then
            (downstreamShift lam a j)⁻¹ *
              SpherePacking.Fischer.polynomialInner ((r + 1) * n)
                (MvPolynomial.pderiv (variableIndex j k)
                  (p : PolynomialSpace r n))
                (downstreamCorrectedDerivative lam a q k j)
          else 0 := by
  rw [downstreamCorrectedDerivative_eq,
    SpherePacking.Fischer.polynomialInner_add_right,
    SpherePacking.Fischer.polynomialInner_sum_right,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hij
  · rw [SpherePacking.Fischer.polynomialInner_smul_right,
      internalDerivative_downstreamPolarization_fischer_inner
        lam i j hij p _ k]
    ring
  · simp [SpherePacking.Fischer.polynomialInner]

theorem downstreamCorrectedDerivative_fischer_cross_sum_recurrence
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a i : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) lam) :
    (∑ k : Fin n,
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n))
        (downstreamCorrectedDerivative lam a q k i)) =
      (lam i : ℝ) * ⟪p, q⟫_ℝ -
        ∑ j : Fin (r + 1),
          if _h : i < j then
            (downstreamShift lam a j)⁻¹ *
              ∑ k : Fin n,
                SpherePacking.Fischer.polynomialInner ((r + 1) * n)
                  (MvPolynomial.pderiv (variableIndex j k)
                    (p : PolynomialSpace r n))
                  (downstreamCorrectedDerivative lam a q k j)
          else 0 := by
  simp_rw [downstreamCorrectedDerivative_fischer_cross_recurrence
    lam a i p q]
  rw [Finset.sum_sub_distrib,
    rowDerivative_fischer_inner_sum lam i p q]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hij
  · rw [Finset.mul_sum]
  · simp

end HigherYoungArbitraryRowDownstreamPathPairing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators

namespace HigherYoungArbitraryRowDownstreamMembership

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection

def loweredRowEigenvalue {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i c : Fin (r + 1)) : ℝ :=
  (lam c : ℝ) - if c = i then 1 else 0

theorem downstreamCorrectedDerivative_mem_traceFree
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (i : Fin (r + 1)) :
    downstreamCorrectedDerivative lam a p k i ∈
      traceFreeSubmodule r n := by
  induction i using
      (measure (fun j : Fin (r + 1) => r + 1 - j.val)).wf.induction with
  | h i ih =>
    rw [downstreamCorrectedDerivative_eq]
    apply (traceFreeSubmodule r n).add_mem
      (internalRowDerivative_mem_traceFree lam i p k)
    apply Submodule.sum_mem
    intro j _
    split_ifs with hij
    · apply (traceFreeSubmodule r n).smul_mem
      apply polarization_mem_traceFreeSubmodule j i
      apply ih j
      change r + 1 - j.val < r + 1 - i.val
      have hji : i.val < j.val := hij
      have hjbound : j.val < r + 1 := j.isLt
      omega
    · exact (traceFreeSubmodule r n).zero_mem

theorem internalDerivative_rowEuler_shifted
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (i c : Fin (r + 1)) :
    rowEuler r n c
        (MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n)) =
      loweredRowEigenvalue lam i c •
        MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n) := by
  have hp := ((mem_harmonicYoungSubmodule lam
    (p : PolynomialSpace r n)).mp p.property).2.1
  by_cases hci : c = i
  · subst c
    rw [rowEuler_pderiv_self, hp i,
      (MvPolynomial.pderiv _).map_smul]
    simp [loweredRowEigenvalue, sub_smul]
  · rw [rowEuler_pderiv_of_ne c i k hci,
      hp c, (MvPolynomial.pderiv _).map_smul]
    simp [loweredRowEigenvalue, hci]

theorem downstreamPolarization_rowEuler_shifted
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j c : Fin (r + 1)) (hij : i < j)
    (q : PolynomialSpace r n)
    (hq : rowEuler r n c q = loweredRowEigenvalue lam j c • q) :
    rowEuler r n c (polarization r n j i q) =
      loweredRowEigenvalue lam i c • polarization r n j i q := by
  rw [rowEuler_polarization_commutator, hq, map_smul]
  by_cases hci : c = i
  · subst c
    have hijne : i ≠ j := hij.ne
    simp [loweredRowEigenvalue, hijne, sub_smul]
  · by_cases hcj : c = j
    · subst c
      have hji : j ≠ i := hij.ne.symm
      simp [loweredRowEigenvalue, hji, sub_smul]
    · simp [loweredRowEigenvalue, hci, hcj]

theorem downstreamCorrectedDerivative_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (i c : Fin (r + 1)) :
    rowEuler r n c (downstreamCorrectedDerivative lam a p k i) =
      loweredRowEigenvalue lam i c •
        downstreamCorrectedDerivative lam a p k i := by
  induction i using
      (measure (fun j : Fin (r + 1) => r + 1 - j.val)).wf.induction with
  | h i ih =>
    rw [downstreamCorrectedDerivative_eq, map_add, map_sum,
      internalDerivative_rowEuler_shifted lam p k i c,
      smul_add, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · rw [map_smul,
        downstreamPolarization_rowEuler_shifted lam i j c hij _
          (ih j (by
            change r + 1 - j.val < r + 1 - i.val
            have hji : i.val < j.val := hij
            have hjbound : j.val < r + 1 := j.isLt
            omega)),
        smul_smul, smul_smul]
      simp only [mul_comm]
    · simp

theorem downstreamCorrectedDerivative_source_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (ha : 0 < lam a)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (c : Fin (r + 1)) :
    rowEuler r n c (downstreamCorrectedDerivative lam a p k a) =
      (loweredInternalYoungWeight lam a c : ℝ) •
        downstreamCorrectedDerivative lam a p k a := by
  rw [downstreamCorrectedDerivative_rowEuler]
  congr 1
  by_cases hca : c = a
  · subst c
    simp [loweredRowEigenvalue,
      Nat.cast_sub (show 1 ≤ lam a by omega)]
  · simp [loweredRowEigenvalue, hca,
      loweredInternalYoungWeight_of_ne lam a c hca]

end HigherYoungArbitraryRowDownstreamMembership

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRowDownstreamHarmonicMembership

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamMembership

theorem downstreamCorrectedDerivative_source_mem_multihomogeneous
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (ha : 0 < lam a)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n) :
    downstreamCorrectedDerivative lam a p k a ∈
      youngMultihomogeneousSubmodule n
        (loweredInternalYoungWeight lam a) := by
  apply (mem_youngMultihomogeneousSubmodule_iff_rowEuler
    (loweredInternalYoungWeight lam a) _).mpr
  exact downstreamCorrectedDerivative_source_rowEuler lam a ha p k

theorem downstreamCorrectedDerivative_source_mem_harmonicYoung_of_simpleRoots
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (ha : 0 < lam a)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (hsimple : ∀ j : Fin r,
      polarization r n j.castSucc j.succ
        (downstreamCorrectedDerivative lam a p k a) = 0) :
    downstreamCorrectedDerivative lam a p k a ∈
      harmonicYoungSubmodule (loweredInternalYoungWeight lam a) := by
  apply
    (mem_harmonicYoungSubmodule_iff_multihomogeneous_firstTrace_highestWeight
      (loweredInternalYoungWeight lam a) _).mpr
  refine ⟨downstreamCorrectedDerivative_source_mem_multihomogeneous
    lam a ha p k, ?_, ?_⟩
  · exact (mem_traceFreeSubmodule _).mp
      (downstreamCorrectedDerivative_mem_traceFree lam a p k a) 0 0
  · exact polarization_eq_zero_of_simpleRoots _ hsimple

end HigherYoungArbitraryRowDownstreamHarmonicMembership

namespace HigherHarmonicYoung.ArbitraryRowDownstreamScalarTelescoping

def downstreamScalarFactor (A B : ℝ) (i : ℕ) : ℝ :=
  (A - B + (i : ℝ)) / (A - B + ((i + 1 : ℕ) : ℝ))

theorem downstreamScalar_backward_step
    (A current next leading tail : ℝ) (i : ℕ)
    (hden : A - next + ((i + 1 : ℕ) : ℝ) ≠ 0) :
    (current - next) +
        (1 - (A - next + ((i + 1 : ℕ) : ℝ))⁻¹) *
          (leading * tail -
            (A - next + ((i + 1 : ℕ) : ℝ))) =
      leading * (tail * downstreamScalarFactor A next i) -
        (A - current + (i : ℝ)) := by
  unfold downstreamScalarFactor
  norm_num [Nat.cast_add, Nat.cast_one] at hden ⊢
  field_simp [hden]
  ring

end HigherHarmonicYoung.ArbitraryRowDownstreamScalarTelescoping

end

section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungDownstreamFiniteIntervalSums

def strictDownstreamRows {m : ℕ} (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => i < j)

def strictBetweenRows {m : ℕ} (i d : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => i < j ∧ j < d)

@[simp] theorem mem_strictDownstreamRows {m : ℕ} (i j : Fin m) :
    j ∈ strictDownstreamRows i ↔ i < j := by
  simp [strictDownstreamRows]

@[simp] theorem mem_strictBetweenRows {m : ℕ} (i d j : Fin m) :
    j ∈ strictBetweenRows i d ↔ i < j ∧ j < d := by
  simp [strictBetweenRows]

theorem strictBetweenRows_eq_Ioo {m : ℕ} (i d : Fin m) :
    strictBetweenRows i d = Finset.Ioo i d := by
  ext j
  simp

theorem card_strictBetweenRows {m : ℕ} (i d : Fin m) :
    (strictBetweenRows i d).card = d.val - i.val - 1 := by
  rw [strictBetweenRows_eq_Ioo, Fin.card_Ioo]

theorem strictBetweenRows_eq_empty_of_succ {m : ℕ} (i d : Fin m)
    (hid : d.val = i.val + 1) :
    strictBetweenRows i d = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [card_strictBetweenRows]
  omega

theorem disjoint_strictBetween_singleton {m : ℕ} (i d : Fin m) :
    Disjoint (strictBetweenRows i d) {d} := by
  rw [Finset.disjoint_left]
  intro j hj hjd
  have hlt := (mem_strictBetweenRows i d j).mp hj
  have heq := Finset.mem_singleton.mp hjd
  subst j
  exact (lt_irrefl d) hlt.2

theorem disjoint_strictBetween_downstream {m : ℕ} (i d : Fin m) :
    Disjoint (strictBetweenRows i d) (strictDownstreamRows d) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact (not_lt_of_gt ((mem_strictBetweenRows i d j).mp hj).2)
    ((mem_strictDownstreamRows d j).mp hj')

theorem disjoint_singleton_downstream {m : ℕ} (d : Fin m) :
    Disjoint ({d} : Finset (Fin m)) (strictDownstreamRows d) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  have heq := Finset.mem_singleton.mp hj
  subst j
  exact (lt_irrefl d) ((mem_strictDownstreamRows d d).mp hj')

theorem disjoint_between_union_singleton_downstream
    {m : ℕ} (i d : Fin m) :
    Disjoint (strictBetweenRows i d ∪ {d}) (strictDownstreamRows d) := by
  exact Finset.disjoint_union_left.mpr
    ⟨disjoint_strictBetween_downstream i d,
      disjoint_singleton_downstream d⟩

theorem strictDownstreamRows_eq_between_union_singleton_union_downstream
    {m : ℕ} (i d : Fin m) (hid : i < d) :
    strictDownstreamRows i =
      (strictBetweenRows i d ∪ {d}) ∪ strictDownstreamRows d := by
  ext j
  simp only [mem_strictDownstreamRows, Finset.mem_union,
    mem_strictBetweenRows, Finset.mem_singleton]
  constructor
  · intro hij
    rcases lt_trichotomy j d with hjd | rfl | hdj
    · exact Or.inl (Or.inl ⟨hij, hjd⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hdj
  · rintro ((⟨hij, _⟩ | rfl) | hdj)
    · exact hij
    · exact hid
    · exact lt_trans hid hdj

theorem sum_strictDownstreamRows_eq_sum_between_add_add_downstream
    {m : ℕ} {A : Type*} [AddCommMonoid A]
    (i d : Fin m) (hid : i < d) (f : Fin m → A) :
    (∑ j ∈ strictDownstreamRows i, f j) =
      (∑ j ∈ strictBetweenRows i d, f j) + f d +
        ∑ j ∈ strictDownstreamRows d, f j := by
  rw [strictDownstreamRows_eq_between_union_singleton_union_downstream
      i d hid,
    Finset.sum_union (disjoint_between_union_singleton_downstream i d),
    Finset.sum_union (disjoint_strictBetween_singleton i d)]
  simp

theorem sum_ite_downstream_eq_sum_ite_between_add_add_downstream
    {m : ℕ} {A : Type*} [AddCommMonoid A]
    (i d : Fin m) (hid : i < d) (f : Fin m → A) :
    (∑ j : Fin m, if i < j then f j else 0) =
      (∑ j : Fin m, if i < j ∧ j < d then f j else 0) +
        f d +
        ∑ j : Fin m, if d < j then f j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  exact sum_strictDownstreamRows_eq_sum_between_add_add_downstream
    i d hid f

theorem sum_ite_between_eq_zero_of_succ
    {m : ℕ} {A : Type*} [AddCommMonoid A]
    (i d : Fin m) (hid : d.val = i.val + 1) (f : Fin m → A) :
    (∑ j : Fin m, if i < j ∧ j < d then f j else 0) = 0 := by
  rw [← Finset.sum_filter]
  change (∑ j ∈ strictBetweenRows i d, f j) = 0
  rw [strictBetweenRows_eq_empty_of_succ i d hid]
  simp

end HigherYoungDownstreamFiniteIntervalSums

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherHarmonicYoung.ArbitraryRowDownstreamRecurrenceClosedForm

open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamScalarTelescoping
open MetricCodes.Spherical.HigherYoungDownstreamFiniteIntervalSums

theorem downstreamRows_castSucc_eq_insert_succ
    {r : ℕ} (i : Fin r) :
    downstreamRows (i.castSucc : Fin (r + 1)) =
      insert i.succ (downstreamRows i.succ) := by
  ext q
  simp only [mem_downstreamRows, Finset.mem_insert]
  constructor
  · intro h
    by_cases hq : q = i.succ
    · exact Or.inl hq
    · right
      have hv : i.val < q.val := h
      have hne : q.val ≠ i.val + 1 := by
        intro heq
        apply hq
        apply Fin.ext
        simpa using heq
      change i.val + 1 < q.val
      omega
  · rintro (rfl | h)
    · exact Fin.castSucc_lt_succ
    · exact lt_trans Fin.castSucc_lt_succ h

theorem downstreamDenominator_eq_downstreamShift
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (a q : Fin (r + 1)) (haq : a < q)
    (hdom : Antitone lam) :
    downstreamDenominator lam a q = downstreamShift lam a q := by
  have hw : lam q ≤ lam a := hdom haq.le
  have hi : a.val ≤ q.val := Nat.le_of_lt haq
  unfold downstreamDenominator downstreamShift
  rw [Nat.cast_sub hw, Nat.cast_sub hi]
  ring

theorem downstreamNumerator_eq_downstreamShift_sub_one
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (a q : Fin (r + 1)) (haq : a < q)
    (hdom : Antitone lam) :
    downstreamNumerator lam a q = downstreamShift lam a q - 1 := by
  have hw : lam q ≤ lam a := hdom haq.le
  have hi : a.val ≤ q.val := Nat.le_of_lt haq
  have hstep : 1 ≤ q.val - a.val := by omega
  unfold downstreamNumerator downstreamShift
  rw [Nat.cast_sub hw, Nat.cast_sub hstep, Nat.cast_sub hi]
  norm_num
  ring

theorem downstreamRecurrence_eq_internalRowLowerGramScalar_mul
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (hdom : Antitone lam)
    (F : Fin (r + 1) → ℝ) (I : ℝ)
    (hrec : ∀ i : Fin (r + 1),
      F i = (lam i : ℝ) * I -
        ∑ j : Fin (r + 1),
          if i < j then
            (downstreamShift lam a j)⁻¹ * F j
          else 0) :
    F a = internalRowLowerGramScalar lam a * I := by
  let K : ℝ := (lam a : ℝ) + ((r - a.val : ℕ) : ℝ)
  let factor : Fin (r + 1) → ℝ := fun q =>
    (downstreamShift lam a q - 1) / downstreamShift lam a q
  have hclosed : ∀ i : Fin (r + 1), a ≤ i →
      F i =
        (K * (∏ q ∈ downstreamRows i, factor q) -
          downstreamShift lam a i) * I := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
        intro hai
        rw [downstreamRows_last]
        simp only [Finset.prod_empty, mul_one]
        have hzero :
            (∑ j : Fin (r + 1),
              if Fin.last r < j then
                (downstreamShift lam a j)⁻¹ * F j
              else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp [not_lt_of_ge (Fin.le_last j)]
        rw [hrec (Fin.last r), hzero, sub_zero]
        dsimp [K, downstreamShift]
        rw [Nat.cast_sub (show a.val ≤ r by omega)]
        push_cast
        ring
    | cast i ih =>
        intro hai
        have hnext : a ≤ i.succ :=
          le_trans hai (Fin.castSucc_le_succ i)
        have hne : downstreamShift lam a i.succ ≠ 0 :=
          downstreamShift_ne_zero lam a i.succ
            (lt_of_le_of_lt hai Fin.castSucc_lt_succ)
            (hdom (le_trans hai (Fin.castSucc_le_succ i)))
        have hsplit :=
          sum_ite_downstream_eq_sum_ite_between_add_add_downstream
            i.castSucc i.succ Fin.castSucc_lt_succ
            (fun j : Fin (r + 1) =>
              (downstreamShift lam a j)⁻¹ * F j)
        rw [sum_ite_between_eq_zero_of_succ
          i.castSucc i.succ (by simp) _] at hsplit
        simp only [zero_add] at hsplit
        have hadj :
            F i.castSucc =
              ((lam i.castSucc : ℝ) - (lam i.succ : ℝ)) * I +
                (1 - (downstreamShift lam a i.succ)⁻¹) * F i.succ := by
          rw [hrec i.castSucc, hsplit, hrec i.succ]
          ring
        rw [hadj, ih hnext,
          downstreamRows_castSucc_eq_insert_succ]
        have hnot : i.succ ∉ downstreamRows i.succ := by simp
        rw [Finset.prod_insert hnot]
        have hshift :
            downstreamShift lam a i.succ =
              ((lam a : ℝ) - (a.val : ℝ)) -
                (lam i.succ : ℝ) + ((i.val + 1 : ℕ) : ℝ) := by
          unfold downstreamShift
          simp only [Fin.val_succ]
          push_cast
          ring
        have hshiftCurrent :
            downstreamShift lam a i.castSucc =
              ((lam a : ℝ) - (a.val : ℝ)) -
                (lam i.castSucc : ℝ) + (i.val : ℝ) := by
          unfold downstreamShift
          simp only [Fin.val_castSucc]
          ring
        have hfactor :
            factor i.succ =
              downstreamScalarFactor
                ((lam a : ℝ) - (a.val : ℝ))
                (lam i.succ : ℝ) i.val := by
          dsimp [factor, downstreamScalarFactor]
          rw [hshift]
          push_cast
          field_simp [hne]
          ring
        rw [hshiftCurrent, hfactor]
        have hstep := downstreamScalar_backward_step
          ((lam a : ℝ) - (a.val : ℝ))
          (lam i.castSucc : ℝ) (lam i.succ : ℝ)
          K (∏ q ∈ downstreamRows i.succ, factor q)
          i.val (by rw [← hshift]; exact hne)
        rw [← hshift] at hstep
        linear_combination I * hstep
  rw [hclosed a le_rfl, downstreamShift_self, sub_zero]
  unfold internalRowLowerGramScalar
  change (K * (∏ q ∈ downstreamRows a, factor q)) * I =
    (((lam a : ℝ) + ((r - a.val : ℕ) : ℝ)) *
      ∏ q ∈ downstreamRows a,
        downstreamNumerator lam a q / downstreamDenominator lam a q) * I
  dsimp [K]
  congr 2
  apply Finset.prod_congr rfl
  intro q hq
  have haq := (mem_downstreamRows a q).mp hq
  dsimp [factor]
  rw [downstreamNumerator_eq_downstreamShift_sub_one
      lam a q haq hdom,
    downstreamDenominator_eq_downstreamShift lam a q haq hdom]

end HigherHarmonicYoung.ArbitraryRowDownstreamRecurrenceClosedForm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungArbitraryRowDownstreamGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamPathPairing
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamHarmonicMembership
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamRecurrenceClosedForm
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram

theorem projectedCoordinateLower_basis_eq_downstreamCorrectedDerivative
    {r n : ℕ} (lam mu : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (hmem : downstreamCorrectedDerivative lam a p k a ∈
      harmonicYoungSubmodule mu) :
    projectedCoordinateLower mu lam hdeg a
        (EuclideanSpace.basisFun (Fin n) ℝ k) p =
      ⟨downstreamCorrectedDerivative lam a p k a, hmem⟩ := by
  apply ext_inner_right ℝ
  intro q
  change
    ⟪youngHomogeneousProjection mu
        (rowDirectionalHomogeneous mu lam hdeg a
          (EuclideanSpace.basisFun (Fin n) ℝ k) p), q⟫_ℝ =
      ⟪(⟨downstreamCorrectedDerivative lam a p k a, hmem⟩ :
        HarmonicYoungSpace (n := n) mu), q⟫_ℝ
  rw [youngHomogeneousProjection_inner,
    young_inner_eq_polynomialInner]
  have hsource :
      ((rowDirectionalHomogeneous mu lam hdeg a
          (EuclideanSpace.basisFun (Fin n) ℝ k) p :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n)
              (∑ i, mu i)) : PolynomialSpace r n) =
        MvPolynomial.pderiv (variableIndex a k)
          (p : PolynomialSpace r n) := by
    change
      rowDirectionalDerivative r n a
          (EuclideanSpace.basisFun (Fin n) ℝ k)
          (p : PolynomialSpace r n) = _
    rw [EuclideanSpace.basisFun_apply, rowDirectionalDerivative_single]
  rw [hsource]
  change
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex a k)
          (p : PolynomialSpace r n))
        (q : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (downstreamCorrectedDerivative lam a p k a)
        (q : PolynomialSpace r n)
  rw [downstreamCorrectedDerivative_eq,
    SpherePacking.Fischer.polynomialInner_add_left,
    SpherePacking.Fischer.polynomialInner_sum_left]
  symm
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with haj
  · rw [SpherePacking.Fischer.polynomialInner_smul_left,
      polynomialInner_polarization_harmonicLift]
    have hhighest :=
      ((mem_harmonicYoungSubmodule mu
        (q : PolynomialSpace r n)).mp q.property).2.2.2 a j haj
    rw [hhighest]
    simp [SpherePacking.Fischer.polynomialInner]
  · simp [SpherePacking.Fischer.polynomialInner]

theorem youngClebschLower_downstream_inner_eq_cross_sum
    {r n : ℕ} (lam mu : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (hmem : ∀ (p : HarmonicYoungSpace (n := n) lam) (k : Fin n),
      downstreamCorrectedDerivative lam a p k a ∈
        harmonicYoungSubmodule mu)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngClebschLower mu lam hdeg a p,
      youngClebschLower mu lam hdeg a q⟫_ℝ =
      ∑ k : Fin n,
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (MvPolynomial.pderiv (variableIndex a k)
            (p : PolynomialSpace r n))
          (downstreamCorrectedDerivative lam a q k a) := by
  rw [youngClebschLower_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [projectedCoordinateLower_basis_eq_downstreamCorrectedDerivative
    lam mu a hdeg q k (hmem q k)]
  change
    ⟪youngHomogeneousProjection mu
        (rowDirectionalHomogeneous mu lam hdeg a
          (EuclideanSpace.basisFun (Fin n) ℝ k) p),
      (⟨downstreamCorrectedDerivative lam a q k a,
        hmem q k⟩ : HarmonicYoungSpace (n := n) mu)⟫_ℝ = _
  rw [youngHomogeneousProjection_inner]
  congr 1
  change
    rowDirectionalDerivative r n a
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        (p : PolynomialSpace r n) =
      MvPolynomial.pderiv (variableIndex a k)
        (p : PolynomialSpace r n)
  rw [EuclideanSpace.basisFun_apply, rowDirectionalDerivative_single]

theorem youngClebschLower_arbitrary_inner_eq_cross_sum_of_simpleRoots
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (ha : 0 < lam a)
    (hsimple : ∀ (p : HarmonicYoungSpace (n := n) lam)
      (k : Fin n) (j : Fin r),
      polarization r n j.castSucc j.succ
        (downstreamCorrectedDerivative lam a p k a) = 0)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngClebschLower (loweredInternalYoungWeight lam a) lam
        (loweredInternalYoungWeight_sum_add_one lam a ha) a p,
      youngClebschLower (loweredInternalYoungWeight lam a) lam
        (loweredInternalYoungWeight_sum_add_one lam a ha) a q⟫_ℝ =
      ∑ k : Fin n,
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (MvPolynomial.pderiv (variableIndex a k)
            (p : PolynomialSpace r n))
          (downstreamCorrectedDerivative lam a q k a) := by
  exact youngClebschLower_downstream_inner_eq_cross_sum
    lam (loweredInternalYoungWeight lam a) a
    (loweredInternalYoungWeight_sum_add_one lam a ha)
    (fun p k =>
      downstreamCorrectedDerivative_source_mem_harmonicYoung_of_simpleRoots
        lam a ha p k (hsimple p k)) p q

def downstreamFischerCrossSum
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) lam)
    (i : Fin (r + 1)) : ℝ :=
  ∑ k : Fin n,
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (MvPolynomial.pderiv (variableIndex i k)
        (p : PolynomialSpace r n))
      (downstreamCorrectedDerivative lam a q k i)

theorem downstreamFischerCrossSum_eq_internalRowLowerGramScalar
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (hdom : Antitone lam)
    (p q : HarmonicYoungSpace (n := n) lam) :
    downstreamFischerCrossSum lam a p q a =
      internalRowLowerGramScalar lam a * ⟪p, q⟫_ℝ := by
  apply downstreamRecurrence_eq_internalRowLowerGramScalar_mul
    lam a hdom (downstreamFischerCrossSum lam a p q) ⟪p, q⟫_ℝ
  intro i
  exact downstreamCorrectedDerivative_fischer_cross_sum_recurrence
    lam a i p q

theorem youngClebschLower_arbitrary_inner_of_simpleRoots
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (ha : 0 < lam a)
    (hdom : Antitone lam)
    (hsimple : ∀ (p : HarmonicYoungSpace (n := n) lam)
      (k : Fin n) (j : Fin r),
      polarization r n j.castSucc j.succ
        (downstreamCorrectedDerivative lam a p k a) = 0)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngClebschLower (loweredInternalYoungWeight lam a) lam
        (loweredInternalYoungWeight_sum_add_one lam a ha) a p,
      youngClebschLower (loweredInternalYoungWeight lam a) lam
        (loweredInternalYoungWeight_sum_add_one lam a ha) a q⟫_ℝ =
      internalRowLowerGramScalar lam a * ⟪p, q⟫_ℝ := by
  rw [youngClebschLower_arbitrary_inner_eq_cross_sum_of_simpleRoots
    lam a ha hsimple p q]
  exact downstreamFischerCrossSum_eq_internalRowLowerGramScalar
    lam a hdom p q

end HigherYoungArbitraryRowDownstreamGram

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace HigherYoungDownstreamSimpleRootInvariant

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamMembership
open MetricCodes.Spherical.HigherYoungDownstreamFiniteIntervalSums

theorem downstreamShift_succ_sub_castSucc {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1)) (c : Fin r) :
    downstreamShift lam a c.succ -
        downstreamShift lam a c.castSucc =
      (lam c.castSucc : ℝ) - (lam c.succ : ℝ) + 1 := by
  simp only [downstreamShift, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  ring

theorem adjacentRowEuler_sub_on_downstream
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (c : Fin r)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n) :
    rowEuler r n c.castSucc
          (downstreamCorrectedDerivative lam a p k c.succ) -
        rowEuler r n c.succ
          (downstreamCorrectedDerivative lam a p k c.succ) =
      ((lam c.castSucc : ℝ) - (lam c.succ : ℝ) + 1) •
        downstreamCorrectedDerivative lam a p k c.succ := by
  rw [downstreamCorrectedDerivative_rowEuler,
    downstreamCorrectedDerivative_rowEuler]
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  simp only [loweredRowEigenvalue, hne, ite_false, ite_true]
  module

theorem simpleRoot_internalDerivative
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (c : Fin r) (i : Fin (r + 1)) :
    polarization r n c.castSucc c.succ
        (MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n)) =
      if c.castSucc = i then
        -MvPolynomial.pderiv (variableIndex c.succ k)
          (p : PolynomialSpace r n)
      else 0 := by
  have hp := ((mem_harmonicYoungSubmodule lam
    (p : PolynomialSpace r n)).mp p.property).2.2.2
  have hhighest :
      polarization r n c.castSucc c.succ
        (p : PolynomialSpace r n) = 0 :=
    hp c.castSucc c.succ Fin.castSucc_lt_succ
  have hcomm := pderiv_polarization_harmonicLift
    i c.castSucc c.succ k (p : PolynomialSpace r n)
  rw [hhighest, map_zero] at hcomm
  by_cases hci : c.castSucc = i
  · subst i
    simp only [ite_true] at hcomm ⊢
    exact eq_neg_of_add_eq_zero_right hcomm.symm
  · have hic : i ≠ c.castSucc := Ne.symm hci
    simp only [if_neg hic, zero_add] at hcomm
    simp only [if_neg hci]
    exact hcomm.symm

theorem simpleRoot_downstreamPolarization_of_left
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a i : Fin (r + 1)) (c : Fin r)
    (hic : i < c.castSucc)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (j : Fin (r + 1))
    (hjroot :
      polarization r n c.castSucc c.succ
          (downstreamCorrectedDerivative lam a p k j) =
        if c.castSucc = j then
          -(downstreamShift lam a j /
              downstreamShift lam a c.succ) •
            downstreamCorrectedDerivative lam a p k c.succ
        else 0) :
    polarization r n c.castSucc c.succ
        (polarization r n j i
          (downstreamCorrectedDerivative lam a p k j)) =
      if j = c.castSucc then
        -(downstreamShift lam a c.castSucc /
          downstreamShift lam a c.succ) •
          polarization r n c.castSucc i
            (downstreamCorrectedDerivative lam a p k c.succ)
      else if j = c.succ then
        polarization r n c.castSucc i
          (downstreamCorrectedDerivative lam a p k c.succ)
      else 0 := by
  rw [polarization_polarization_commutator, hjroot]
  have hic' : i ≠ c.castSucc := ne_of_lt hic
  simp only [if_neg hic', sub_zero]
  by_cases hjc : j = c.castSucc
  · subst j
    have hdc : c.succ ≠ c.castSucc :=
      (ne_of_lt Fin.castSucc_lt_succ).symm
    simp only [ite_true, if_neg hdc, add_zero, map_smul]
  · by_cases hjd : j = c.succ
    · subst j
      have hcd : c.castSucc ≠ c.succ :=
        ne_of_lt Fin.castSucc_lt_succ
      have hdc : c.succ ≠ c.castSucc := hcd.symm
      simp only [if_neg hcd, if_neg hdc, ite_true, map_zero, zero_add]
    · have hcj : c.castSucc ≠ j := Ne.symm hjc
      have hdj : c.succ ≠ j := Ne.symm hjd
      simp only [if_neg hjc, if_neg hjd, if_neg hcj, if_neg hdj,
        map_zero, zero_add]

theorem simpleRoot_downstreamPolarization_of_right
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a i : Fin (r + 1)) (c : Fin r)
    (hci : c.castSucc < i)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (j : Fin (r + 1)) (hij : i < j)
    (hjroot :
      polarization r n c.castSucc c.succ
          (downstreamCorrectedDerivative lam a p k j) = 0) :
    polarization r n c.castSucc c.succ
        (polarization r n j i
          (downstreamCorrectedDerivative lam a p k j)) = 0 := by
  rw [polarization_polarization_commutator, hjroot, map_zero]
  have hid : i ≠ c.castSucc := ne_of_gt hci
  have hdj : c.succ ≠ j := by
    intro heq
    subst j
    have hval : c.castSucc.val < i.val := hci
    have hival : i.val < c.succ.val := hij
    simp only [Fin.val_castSucc, Fin.val_succ] at hval hival
    omega
  simp [hdj, hid]

end HigherYoungDownstreamSimpleRootInvariant

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungDownstreamAdjacentCancellationAlgebra

theorem neg_add_inv_sub_smul_eq_neg_div_smul
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : ℝ) (hy : y ≠ 0) (v : V) :
    -v + y⁻¹ • ((y - x) • v) = -(x / y) • v := by
  rw [smul_smul, ← neg_one_smul ℝ v, ← add_smul]
  congr 1
  field_simp [hy]
  ring

end HigherYoungDownstreamAdjacentCancellationAlgebra

namespace HigherYoungDownstreamAdjacentSumHelpers

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungInternalRowPolarizationDescent
open MetricCodes.Spherical.HigherYoungDownstreamFiniteIntervalSums

theorem sum_downstream_two_root_terms_eq_zero
    {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (δ : Fin m → ℝ) (i c d : Fin m)
    (hic : i < c) (hcd : c < d) (hc : δ c ≠ 0)
    (U : V) :
    (∑ j : Fin m,
      if i < j then
        (δ j)⁻¹ •
          (if j = c then -(δ c / δ d) • U
           else if j = d then U else 0)
      else 0) = 0 := by
  classical
  have hid : i < d := lt_trans hic hcd
  have hpoint : ∀ j : Fin m,
      (if i < j then
        (δ j)⁻¹ •
          (if j = c then -(δ c / δ d) • U
           else if j = d then U else 0)
      else 0) =
        if j = c then (δ c)⁻¹ • (-(δ c / δ d) • U)
        else if j = d then (δ d)⁻¹ • U else 0 := by
    intro j
    by_cases hjc : j = c
    · subst j
      simp [hic]
    · by_cases hjd : j = d
      · subst j
        simp [hid, hcd.ne.symm]
      · simp [hjc, hjd]
  simp_rw [hpoint]
  rw [smul_smul]
  have hscalar : (δ c)⁻¹ * (-(δ c / δ d)) = -(δ d)⁻¹ := by
    rw [div_eq_mul_inv]
    field_simp [hc]
  rw [hscalar, neg_smul]
  calc
    (∑ x : Fin m,
      if x = c then -((δ d)⁻¹ • U)
      else if x = d then (δ d)⁻¹ • U else 0) =
        (∑ x : Fin m,
          if x = c then -((δ d)⁻¹ • U) else 0) +
        (∑ x : Fin m,
          if x = d then (δ d)⁻¹ • U else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hxc : x = c
          · subst x
            simp [hcd.ne]
          · by_cases hxd : x = d
            · subst x
              simp [hcd.ne.symm]
            · simp [hxc, hxd]
    _ = 0 := by
      rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
      exact neg_add_cancel _

theorem sum_downstream_adjacent_root_eq_selected_sub_tail
    {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (δ : Fin m → ℝ) (c d : Fin m)
    (hcd : c < d) (hsucc : d.val = c.val + 1)
    (g : ℝ) (T : V) (P : Fin m → V) :
    (∑ j : Fin m,
      if c < j then
        (δ j)⁻¹ •
          (if j = d then g • T else -P j)
      else 0) =
      (δ d)⁻¹ • (g • T) -
        ∑ j : Fin m,
          if d < j then (δ j)⁻¹ • P j else 0 := by
  rw [sum_ite_downstream_eq_sum_ite_between_add_add_downstream
    c d hcd (fun j => (δ j)⁻¹ •
      (if j = d then g • T else -P j)),
    sum_ite_between_eq_zero_of_succ c d hsucc
      (fun j => (δ j)⁻¹ •
        (if j = d then g • T else -P j))]
  simp only [zero_add, ite_true]
  have htail :
      (∑ j : Fin m,
        if d < j then
          (δ j)⁻¹ • (if j = d then g • T else -P j)
        else 0) =
        -(∑ j : Fin m,
          if d < j then (δ j)⁻¹ • P j else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hdj : d < j
    · have hjd : j ≠ d := ne_of_gt hdj
      simp [hdj, hjd, smul_neg]
    · simp [hdj]
  rw [htail, sub_eq_add_neg]

end HigherYoungDownstreamAdjacentSumHelpers

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace HigherYoungDownstreamSimpleRootInvariant

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamMembership
open MetricCodes.Spherical.HigherYoungDownstreamAdjacentCancellationAlgebra
open MetricCodes.Spherical.HigherYoungDownstreamAdjacentSumHelpers
open MetricCodes.Spherical.HigherYoungDownstreamFiniteIntervalSums

theorem simpleRoot_downstreamPolarization_of_self
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (c : Fin r)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (j : Fin (r + 1)) (hcj : c.castSucc < j)
    (hjroot :
      polarization r n c.castSucc c.succ
          (downstreamCorrectedDerivative lam a p k j) = 0) :
    polarization r n c.castSucc c.succ
        (polarization r n j c.castSucc
          (downstreamCorrectedDerivative lam a p k j)) =
      if j = c.succ then
        ((lam c.castSucc : ℝ) - (lam c.succ : ℝ) + 1) •
          downstreamCorrectedDerivative lam a p k c.succ
      else
        -polarization r n j c.succ
          (downstreamCorrectedDerivative lam a p k j) := by
  rw [polarization_polarization_commutator, hjroot, map_zero]
  simp only [zero_add, ite_true]
  by_cases hjd : j = c.succ
  · subst j
    simp only [ite_true, polarization_self]
    exact adjacentRowEuler_sub_on_downstream lam a c p k
  · have hdj : c.succ ≠ j := Ne.symm hjd
    simp [hjd, hdj]

theorem downstreamCorrectedDerivative_simpleRoot
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (hdom : Antitone lam)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (i : Fin (r + 1)) (hai : a ≤ i) (c : Fin r) :
    polarization r n c.castSucc c.succ
        (downstreamCorrectedDerivative lam a p k i) =
      if c.castSucc = i then
        -(downstreamShift lam a i /
            downstreamShift lam a c.succ) •
          downstreamCorrectedDerivative lam a p k c.succ
      else 0 := by
  classical
  induction i using
      (measure (fun j : Fin (r + 1) => r + 1 - j.val)).wf.induction with
  | h i ih =>
    have hrec (j : Fin (r + 1)) (hij : i < j) :
        polarization r n c.castSucc c.succ
            (downstreamCorrectedDerivative lam a p k j) =
          if c.castSucc = j then
            -(downstreamShift lam a j /
                downstreamShift lam a c.succ) •
              downstreamCorrectedDerivative lam a p k c.succ
          else 0 := by
      apply ih j
      · change r + 1 - j.val < r + 1 - i.val
        have hij' : i.val < j.val := hij
        have hjbound : j.val < r + 1 := j.isLt
        omega
      · exact hai.trans hij.le
    rw [downstreamCorrectedDerivative_eq, map_add, map_sum,
      simpleRoot_internalDerivative lam p k c i]
    rcases lt_trichotomy i c.castSucc with hic | hic | hci
    · have hci' : c.castSucc ≠ i := ne_of_gt hic
      simp only [if_neg hci', zero_add]
      have hdc : downstreamShift lam a c.castSucc ≠ 0 :=
        downstreamShift_ne_zero lam a c.castSucc
          (lt_of_le_of_lt hai hic) (hdom (le_trans hai hic.le))
      calc
        (∑ j : Fin (r + 1),
          polarization r n c.castSucc c.succ
            (if i < j then
              (downstreamShift lam a j)⁻¹ •
                polarization r n j i
                  (downstreamCorrectedDerivative lam a p k j)
            else 0)) =
            ∑ j : Fin (r + 1),
              if i < j then
                (downstreamShift lam a j)⁻¹ •
                  (if j = c.castSucc then
                    -(downstreamShift lam a c.castSucc /
                        downstreamShift lam a c.succ) •
                      polarization r n c.castSucc i
                        (downstreamCorrectedDerivative lam a p k c.succ)
                   else if j = c.succ then
                    polarization r n c.castSucc i
                      (downstreamCorrectedDerivative lam a p k c.succ)
                   else 0)
              else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hij : i < j
              · simp only [if_pos hij, map_smul]
                rw [simpleRoot_downstreamPolarization_of_left
                  lam a i c hic p k j (hrec j hij)]
              · simp [hij]
        _ = 0 :=
          sum_downstream_two_root_terms_eq_zero
            (downstreamShift lam a) i c.castSucc c.succ
            hic Fin.castSucc_lt_succ hdc
            (polarization r n c.castSucc i
              (downstreamCorrectedDerivative lam a p k c.succ))
    · subst i
      simp only [ite_true]
      have had : a < c.succ := lt_of_le_of_lt hai Fin.castSucc_lt_succ
      have hd : downstreamShift lam a c.succ ≠ 0 :=
        downstreamShift_ne_zero lam a c.succ had (hdom had.le)
      have hdiag :
          ((lam c.castSucc : ℝ) - (lam c.succ : ℝ) + 1) =
            downstreamShift lam a c.succ -
              downstreamShift lam a c.castSucc :=
        (downstreamShift_succ_sub_castSucc lam a c).symm
      have hsum :
          (∑ j : Fin (r + 1),
            polarization r n c.castSucc c.succ
              (if c.castSucc < j then
                (downstreamShift lam a j)⁻¹ •
                  polarization r n j c.castSucc
                    (downstreamCorrectedDerivative lam a p k j)
              else 0)) =
            (downstreamShift lam a c.succ)⁻¹ •
              (((lam c.castSucc : ℝ) - (lam c.succ : ℝ) + 1) •
                downstreamCorrectedDerivative lam a p k c.succ) -
              ∑ j : Fin (r + 1),
                if c.succ < j then
                  (downstreamShift lam a j)⁻¹ •
                    polarization r n j c.succ
                      (downstreamCorrectedDerivative lam a p k j)
                else 0 := by
        calc
          (∑ j : Fin (r + 1),
            polarization r n c.castSucc c.succ
              (if c.castSucc < j then
                (downstreamShift lam a j)⁻¹ •
                  polarization r n j c.castSucc
                    (downstreamCorrectedDerivative lam a p k j)
              else 0)) =
            ∑ j : Fin (r + 1),
              if c.castSucc < j then
                (downstreamShift lam a j)⁻¹ •
                  (if j = c.succ then
                    ((lam c.castSucc : ℝ) - (lam c.succ : ℝ) + 1) •
                      downstreamCorrectedDerivative lam a p k c.succ
                   else
                    -polarization r n j c.succ
                      (downstreamCorrectedDerivative lam a p k j))
              else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hij : c.castSucc < j
              · simp only [if_pos hij, map_smul]
                have hroot := hrec j hij
                have hcj : c.castSucc ≠ j := ne_of_lt hij
                rw [if_neg hcj] at hroot
                rw [simpleRoot_downstreamPolarization_of_self
                  lam a c p k j hij hroot]
              · simp [hij]
          _ = _ :=
            sum_downstream_adjacent_root_eq_selected_sub_tail
              (downstreamShift lam a) c.castSucc c.succ
              Fin.castSucc_lt_succ (by simp)
              ((lam c.castSucc : ℝ) - (lam c.succ : ℝ) + 1)
              (downstreamCorrectedDerivative lam a p k c.succ)
              (fun j => polarization r n j c.succ
                (downstreamCorrectedDerivative lam a p k j))
      simp only [dite_eq_ite] at hsum ⊢
      rw [hsum, hdiag]
      have htail := downstreamCorrectedDerivative_eq lam a p k c.succ
      have hreshape :
          -(MvPolynomial.pderiv (variableIndex c.succ k)
              (p : PolynomialSpace r n)) -
            (∑ j : Fin (r + 1),
              if c.succ < j then
                (downstreamShift lam a j)⁻¹ •
                  polarization r n j c.succ
                    (downstreamCorrectedDerivative lam a p k j)
              else 0) =
            -downstreamCorrectedDerivative lam a p k c.succ := by
        rw [htail]
        abel
      have hreorder :
          -MvPolynomial.pderiv (variableIndex c.succ k)
                (p : PolynomialSpace r n) +
              ((downstreamShift lam a c.succ)⁻¹ •
                  ((downstreamShift lam a c.succ -
                    downstreamShift lam a c.castSucc) •
                    downstreamCorrectedDerivative lam a p k c.succ) -
                ∑ j : Fin (r + 1),
                  if c.succ < j then
                    (downstreamShift lam a j)⁻¹ •
                      polarization r n j c.succ
                        (downstreamCorrectedDerivative lam a p k j)
                  else 0) =
            -downstreamCorrectedDerivative lam a p k c.succ +
              (downstreamShift lam a c.succ)⁻¹ •
                ((downstreamShift lam a c.succ -
                    downstreamShift lam a c.castSucc) •
                  downstreamCorrectedDerivative lam a p k c.succ) := by
        rw [← hreshape]
        abel
      rw [hreorder]
      exact neg_add_inv_sub_smul_eq_neg_div_smul
        (downstreamShift lam a c.castSucc)
        (downstreamShift lam a c.succ) hd
        (downstreamCorrectedDerivative lam a p k c.succ)
    · have hci' : c.castSucc ≠ i := ne_of_lt hci
      simp only [if_neg hci', zero_add]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i < j
      · have hroot := hrec j hij
        have hcj : c.castSucc ≠ j := ne_of_lt (lt_trans hci hij)
        rw [if_neg hcj] at hroot
        rw [dif_pos hij, map_smul,
          simpleRoot_downstreamPolarization_of_right
            lam a i c hci p k j hij hroot, smul_zero]
      · simp [hij]

theorem downstreamCorrectedDerivative_source_simpleRoot_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (hdom : Antitone lam)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n) (c : Fin r) :
    polarization r n c.castSucc c.succ
      (downstreamCorrectedDerivative lam a p k a) = 0 := by
  rw [downstreamCorrectedDerivative_simpleRoot lam a hdom p k a (le_refl a) c]
  by_cases hca : c.castSucc = a
  · rw [if_pos hca]
    simp [downstreamShift_self]
  · simp [hca]

end HigherYoungDownstreamSimpleRootInvariant

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamCorrection
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamHarmonicMembership
open MetricCodes.Spherical.HigherYoungArbitraryRowDownstreamGram
open MetricCodes.Spherical.HigherYoungDownstreamSimpleRootInvariant
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram

theorem youngClebschLower_arbitrary_inner
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (ha : 0 < lam a)
    (hdom : Antitone lam)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngClebschLower (loweredInternalYoungWeight lam a) lam
        (loweredInternalYoungWeight_sum_add_one lam a ha) a p,
      youngClebschLower (loweredInternalYoungWeight lam a) lam
        (loweredInternalYoungWeight_sum_add_one lam a ha) a q⟫_ℝ =
      internalRowLowerGramScalar lam a * ⟪p, q⟫_ℝ := by
  apply youngClebschLower_arbitrary_inner_of_simpleRoots
    lam a ha hdom
  intro v k j
  exact downstreamCorrectedDerivative_source_simpleRoot_eq_zero
    lam a hdom v k j

theorem youngClebschLower_arbitrary_adjoint_comp_self
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1)) (ha : 0 < lam a)
    (hdom : Antitone lam) :
    (youngClebschLower (n := n)
      (loweredInternalYoungWeight lam a) lam
      (loweredInternalYoungWeight_sum_add_one lam a ha) a).adjoint.comp
      (youngClebschLower (n := n)
        (loweredInternalYoungWeight lam a) lam
        (loweredInternalYoungWeight_sum_add_one lam a ha) a) =
      internalRowLowerGramScalar lam a • LinearMap.id := by
  exact SpherePacking.HarmonicCoordinateOperators.adjoint_comp_self_of_inner
    (youngClebschLower (n := n)
      (loweredInternalYoungWeight lam a) lam
      (loweredInternalYoungWeight_sum_add_one lam a ha) a)
    (internalRowLowerGramScalar lam a)
    (youngClebschLower_arbitrary_inner lam a ha hdom)

end HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungArbitraryRowLoweringProjectedAxisWitness

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

@[simp] theorem loweredInternalYoungWeight_raiseWeight
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    loweredInternalYoungWeight (raiseWeight lam row) row = lam := by
  funext j
  by_cases hj : j = row
  · subst j
    simp [loweredInternalYoungWeight, raiseWeight]
  · simp [loweredInternalYoungWeight, raiseWeight, hj]

theorem youngClebschLower_inner_of_raisedSignature
    {r n : ℕ} (source target : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hrow : target = loweredInternalYoungWeight source row)
    (hpositive : 0 < source row)
    (hdom : Antitone source)
    (hdeg : (∑ i, source i) = (∑ i, target i) + 1)
    (p q : HarmonicYoungSpace (n := n) source) :
    ⟪youngClebschLower target source hdeg row p,
      youngClebschLower target source hdeg row q⟫_ℝ =
      internalRowLowerGramScalar source row * ⟪p, q⟫_ℝ := by
  subst target
  exact youngClebschLower_arbitrary_inner source row hpositive hdom p q

theorem raiseWeight_strictly_removable
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (row : Fin (r + 1))
    (j : Fin (r + 1)) (hj : j.val = row.val + 1) :
    raiseWeight lam row j < raiseWeight lam row row := by
  have hne : j ≠ row := by
    intro heq
    subst j
    omega
  have hle : lam j ≤ lam row := by
    apply hdom
    change row.val ≤ j.val
    omega
  simpa [raiseWeight, hne] using Nat.lt_succ_of_le hle

structure GenuineLoweringFibreAxisData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (row : Fin (r + 2))
    (hdeg : (∑ i, boxSignature (m := m) a n source i) =
      (∑ i, boxSignature (m := m) a n target i) + 1) where
  coefficient : ℝ
  coefficient_sq : coefficient ^ 2 =
    internalRowLowerGramScalar (boxSignature (m := m) a n source) row *
      plusProbability n (boxSignature (m := m) a n target)
        (Weyl.flooredWeight b n) row
  projected_axis : ∀ v : BoxStabilizer n b,
    projectedCoordinateRaise (boxSignature (m := m) a n source)
        (boxSignature (m := m) a n target) hdeg row o.val
        (fibre target v) =
      coefficient • fibre source v

def boxLoweringProjectedAxisWitness_of_actualGT
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a n source =
      raiseWeight (boxSignature (m := m) a n target) row)
    (D : GenuineLoweringFibreAxisData a b o fibre target source row
      (by
        rw [hrow]
        exact sum_raiseWeight _ row)) :
    BoxLoweringProjectedAxisWitness a b o fibre target source h row
      (by
        rw [hrow]
        exact sum_raiseWeight _ row) := by
  let low := boxSignature (m := m) a n target
  let high := boxSignature (m := m) a n source
  have hhighdom : Antitone high :=
    (boxSignature_interlaces a b hstable source).antitone_ambient
  have hlowdom : Antitone low :=
    (boxSignature_interlaces a b hstable target).antitone_ambient
  have hpositive : 0 < high row := by
    dsimp [high]
    rw [hrow]
    simp [raiseWeight]
  have hstrict : ∀ j : Fin (r + 2),
      j.val = row.val + 1 → high j < high row := by
    intro j hj
    dsimp [high]
    rw [hrow]
    exact raiseWeight_strictly_removable low hlowdom row j hj
  have hlowered : low = loweredInternalYoungWeight high row := by
    dsimp [low, high]
    rw [hrow, loweredInternalYoungWeight_raiseWeight]
  refine {
    gram := internalRowLowerGramScalar high row
    gram_pos := internalRowLowerGramScalar_pos high row hpositive hstrict
    gram_inner := ?_
    coefficient := D.coefficient
    coefficient_sq := ?_
    projected_axis := D.projected_axis
  }
  · intro p q
    exact youngClebschLower_inner_of_raisedSignature high low row
      hlowered hpositive hhighdom _ p q
  · rw [boxProbability_eq_plus_of_signature_raise a b target source row hrow]
    exact D.coefficient_sq

end HigherYoungArbitraryRowLoweringProjectedAxisWitness

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungArbitraryRowRaisingProjectedAxisWitness

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres

def arbitraryRowBoxRaisingProjectedAxisWitness_of_minusProbability
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a n target =
      raiseWeight (boxSignature (m := m) a n source) row)
    (hdeg : (∑ i, boxSignature (m := m) a n target i) =
      (∑ i, boxSignature (m := m) a n source i) + 1)
    (gram : ℝ) (hgram_pos : 0 < gram)
    (hgram : ∀ p q :
      YoungVertex (n := n) (boxSignature (m := m) a n) source,
      ⟪youngClebschRaise (boxSignature (m := m) a n target)
          (boxSignature (m := m) a n source) hdeg row p,
        youngClebschRaise (boxSignature (m := m) a n target)
          (boxSignature (m := m) a n source) hdeg row q⟫_ℝ =
        gram * ⟪p, q⟫_ℝ)
    (coefficient : ℝ)
    (hcoefficient : coefficient ^ 2 =
      gram * minusProbability n
        (boxSignature (m := m) a n target)
        (flooredCoordinates b n) row)
    (haxis : ∀ v : BoxStabilizer n b,
      projectedCoordinateLower
          (boxSignature (m := m) a n source)
          (boxSignature (m := m) a n target)
          hdeg row o.val (fibre target v) =
        coefficient • fibre source v) :
    BoxRaisingProjectedAxisWitness a b o fibre
      target source h row hdeg where
  gram := gram
  gram_pos := hgram_pos
  gram_inner := hgram
  coefficient := coefficient
  coefficient_sq := by
    rw [boxProbability_eq_minus_of_signature_raise
      a b target source row hrow]
    exact hcoefficient
  projected_axis := haxis

end HigherYoungArbitraryRowRaisingProjectedAxisWitness

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankGTFibreReverseProbability

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres
open MetricCodes.Spherical.HigherYoungArbitraryRowRaisingProjectedAxisWitness

theorem reverseCoefficient_sq_of_forward_sq_and_weylRatio
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (h : FiniteInterlacing n low mu)
    (hraise : FiniteInterlacing n (raiseWeight low row) mu)
    (lowerGram raisingGram coefficient : ℝ)
    (hforward : coefficient ^ 2 =
      lowerGram * plusProbability n low mu row)
    (hgramRatio : raisingGram =
      lowerGram * weylEdgeRatio n low row) :
    coefficient ^ 2 = raisingGram *
      minusProbability n (raiseWeight low row) mu row := by
  rw [hforward, hgramRatio,
    plusProbability_eq_weylEdgeRatio_mul_minus row h hraise]
  ring

def boxRaisingProjectedAxisWitness_of_forwardGT_and_reverseRange
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a n target =
      raiseWeight (boxSignature (m := m) a n source) row)
    (hdeg : (∑ i, boxSignature (m := m) a n target i) =
      (∑ i, boxSignature (m := m) a n source i) + 1)
    (coefficient : ℝ)
    (hforward : coefficient ^ 2 =
      internalRowLowerGramScalar (boxSignature (m := m) a n target) row *
        plusProbability n (boxSignature (m := m) a n source)
          (flooredCoordinates b n) row)
    (hforwardAxis : ∀ v : BoxStabilizer n b,
      projectedCoordinateRaise
          (boxSignature (m := m) a n target)
          (boxSignature (m := m) a n source)
          hdeg row o.val (fibre source v) =
        coefficient • fibre target v)
    (raisingGram : ℝ) (hraisingGram : 0 < raisingGram)
    (hraisingInner : ∀ p q :
      YoungVertex (n := n) (boxSignature (m := m) a n) source,
      ⟪youngClebschRaise (boxSignature (m := m) a n target)
          (boxSignature (m := m) a n source) hdeg row p,
        youngClebschRaise (boxSignature (m := m) a n target)
          (boxSignature (m := m) a n source) hdeg row q⟫_ℝ =
        raisingGram * ⟪p, q⟫_ℝ)
    (hgramRatio : raisingGram =
      internalRowLowerGramScalar (boxSignature (m := m) a n target) row *
        weylEdgeRatio n (boxSignature (m := m) a n source) row)
    (hreverse : ∀ v : BoxStabilizer n b,
      projectedCoordinateLower
          (boxSignature (m := m) a n source)
          (boxSignature (m := m) a n target)
          hdeg row o.val (fibre target v) =
        coefficient • fibre source v) :
    BoxRaisingProjectedAxisWitness a b o fibre target source h row hdeg := by
  let low := boxSignature (m := m) a n source
  let high := boxSignature (m := m) a n target
  let mu := flooredCoordinates b n
  have hlow : FiniteInterlacing n low mu :=
    hstable ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm source)
  have hhigh : FiniteInterlacing n high mu :=
    hstable ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm target)
  have hforward' : coefficient ^ 2 =
      internalRowLowerGramScalar high row * plusProbability n low mu row := by
    exact hforward
  have hreverseSquare : coefficient ^ 2 =
      raisingGram * minusProbability n high mu row := by
    have hsig : high = raiseWeight low row := hrow
    rw [hsig] at hhigh ⊢
    apply reverseCoefficient_sq_of_forward_sq_and_weylRatio
      low mu row hlow hhigh
      (internalRowLowerGramScalar (raiseWeight low row) row)
      raisingGram coefficient
    · simpa [hsig] using hforward'
    · simpa [low, high, hrow] using hgramRatio
  exact arbitraryRowBoxRaisingProjectedAxisWitness_of_minusProbability
    a b o fibre target source h row hrow hdeg raisingGram
    hraisingGram hraisingInner coefficient hreverseSquare hreverse

end HigherYoungAllRankGTFibreReverseProbability

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankCanonicalBoxProjectedAxisWitness

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankReverseProjectedFibreCoefficient
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankBoxSignatureNeighbors
open MetricCodes.Spherical.HigherYoungAllRankGTFibreReverseProbability
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungMovingFibres

structure CanonicalBoxEdgeAxisData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a n high =
      raiseWeight (boxSignature (m := m) a n low) row) where
  forward : GenuineLoweringFibreAxisData a b o fibre low high row
    (by rw [hrow]; exact sum_raiseWeight _ row)
  raisingGram : ℝ
  raisingGram_pos : 0 < raisingGram
  raisingGram_inner : ∀ p q :
      YoungVertex (n := n) (boxSignature (m := m) a n) low,
    ⟪youngClebschRaise (boxSignature (m := m) a n high)
        (boxSignature (m := m) a n low)
        (by rw [hrow]; exact sum_raiseWeight _ row) row p,
      youngClebschRaise (boxSignature (m := m) a n high)
        (boxSignature (m := m) a n low)
        (by rw [hrow]; exact sum_raiseWeight _ row) row q⟫_ℝ =
      raisingGram * ⟪p, q⟫_ℝ
  raisingGram_ratio : raisingGram =
    internalRowLowerGramScalar (boxSignature (m := m) a n high) row *
      weylEdgeRatio n (boxSignature (m := m) a n low) row
  reverse_range : ∀ v : BoxStabilizer n b,
    projectedCoordinateLower
        (boxSignature (m := m) a n low)
        (boxSignature (m := m) a n high)
        (by rw [hrow]; exact sum_raiseWeight _ row)
        row o.val (fibre high v) ∈
      LinearMap.range (fibre low).toLinearMap

theorem canonicalBoxReverseProjectedAxis_of_edgeData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a n high =
      raiseWeight (boxSignature (m := m) a n low) row)
    (D : CanonicalBoxEdgeAxisData a b o fibre low high row hrow)
    (v : BoxStabilizer n b) :
    projectedCoordinateLower
        (boxSignature (m := m) a n low)
        (boxSignature (m := m) a n high)
        (by rw [hrow]; exact sum_raiseWeight _ row)
        row o.val (fibre high v) =
      D.forward.coefficient • fibre low v := by
  exact projectedCoordinateLower_fibre_eq_of_forward_of_mem_range
    (boxSignature (m := m) a n high)
    (boxSignature (m := m) a n low)
    (by rw [hrow]; exact sum_raiseWeight _ row)
    row o.val (fibre low) (fibre high)
    D.forward.coefficient D.forward.projected_axis D.reverse_range v

def canonicalBoxProjectedAxisWitness {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n - 1)
        (boxSignature (m := m) a n i)
        (Weyl.flooredWeight b n)
        (boxSignature_interlaces a b hstable i))
    (o : SpherePoint n)
    (haxis : ∀ (low high : BoxIndex (r + 1) m)
      (row : Fin (r + 2))
      (hrow : boxSignature (m := m) a n high =
        raiseWeight (boxSignature (m := m) a n low) row),
      CanonicalBoxEdgeAxisData a b o
        (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
        low high row hrow)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source) :
    BoxProjectedAxisWitness a b o
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      target source h := by
  classical
  let row := Classical.choose
    (boxProbability_positive_signature_oneBox a b target source h)
  have hcases := Classical.choose_spec
    (boxProbability_positive_signature_oneBox a b target source h)
  by_cases hrow : boxSignature (m := m) a n source =
      raiseWeight (boxSignature (m := m) a n target) row
  · let D := haxis target source row hrow
    exact BoxProjectedAxisWitness.lower row
      (by rw [hrow]; exact sum_raiseWeight _ row)
      (boxLoweringProjectedAxisWitness_of_actualGT
        a b hstable o
        (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
        target source h row hrow D.forward)
  · have hrow' : boxSignature (m := m) a n target =
        raiseWeight (boxSignature (m := m) a n source) row :=
      hcases.resolve_left hrow
    let D := haxis source target row hrow'
    refine BoxProjectedAxisWitness.raise row
      (by rw [hrow']; exact sum_raiseWeight _ row) ?_
    refine boxRaisingProjectedAxisWitness_of_forwardGT_and_reverseRange
      a b hstable o
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      target source h row hrow'
      (by rw [hrow']; exact sum_raiseWeight _ row)
      D.forward.coefficient ?_ ?_ D.raisingGram ?_ ?_ ?_ ?_
    · change D.forward.coefficient ^ 2 =
        internalRowLowerGramScalar
          (boxSignature (m := m) a n target) row *
          plusProbability n (boxSignature (m := m) a n source)
            (Weyl.flooredWeight b n) row
      exact D.forward.coefficient_sq
    · exact D.forward.projected_axis
    · exact D.raisingGram_pos
    · exact D.raisingGram_inner
    · exact D.raisingGram_ratio
    · exact canonicalBoxReverseProjectedAxis_of_edgeData
        a b o
        (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
        source target row hrow' D

end AllRankCanonicalBoxProjectedAxisWitness

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowTransverseYoungBranch

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonHighest
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

def FixedAxisInitialSimpleRootCancellation
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n) : Prop :=
  ∀ (p : homogeneousYoungHighestWeightSubmodule (n := n) lam)
    (a : Fin r), a.castSucc < row →
      polarization r n a.castSucc a.succ
        (arbitraryRowAxialRaise lam row k
          (((p.val : SpherePacking.Fischer.Homogeneous
            ((r + 1) * n) (∑ i, lam i)) : PolynomialSpace r n))) = 0

def arbitraryRowHighestWeightRaiseOfSimpleRoots
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (hsimple : FixedAxisInitialSimpleRootCancellation lam row k) :
    homogeneousYoungHighestWeightSubmodule (n := n) lam →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n)
        (raiseWeight lam row) where
  toFun p := by
    have hp := (mem_homogeneousYoungHighestWeightSubmodule lam p.val).mp
      p.property
    refine ⟨⟨arbitraryRowAxialRaise lam row k
      (((p.val : SpherePacking.Fischer.Homogeneous
        ((r + 1) * n) (∑ i, lam i)) : PolynomialSpace r n)), ?_⟩, ?_⟩
    · rw [sum_raiseWeight]
      exact arbitraryRowAxialRaise_isHomogeneous lam row k _ p.val.property
    · apply (mem_homogeneousYoungHighestWeightSubmodule
        (raiseWeight lam row) _).mpr
      exact ⟨arbitraryRowAxialRaise_rowEuler lam row k _ hp.1,
        arbitraryRowAxialRaise_polarization_of_initial_simpleRoots
          lam row k _ hp.2 (hsimple p)⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (arbitraryRowAxialRaise lam row k) _ _
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (arbitraryRowAxialRaise lam row k) c _

end ArbitraryRowTransverseYoungBranch

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowUnconditionalBranch

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSimpleRootPathCancellation
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowTransverseYoungBranch
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem fixedAxisInitialSimpleRootCancellation_of_antitone
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (row : Fin (r + 1)) (k : Fin n) :
    FixedAxisInitialSimpleRootCancellation lam row k := by
  intro p a ha
  have hp := (mem_homogeneousYoungHighestWeightSubmodule lam p.val).mp
    p.property
  apply arbitraryRowAxialRaise_polarization lam hdom row k
    (((p.val : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i)) : PolynomialSpace r n))
    hp.1 hp.2
  change a.val < a.val + 1
  omega

def arbitraryRowHighestWeightRaise
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (row : Fin (r + 1)) (k : Fin n) :
    homogeneousYoungHighestWeightSubmodule (n := n) lam →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n)
        (raiseWeight lam row) :=
  arbitraryRowHighestWeightRaiseOfSimpleRoots lam row k
    (fixedAxisInitialSimpleRootCancellation_of_antitone lam hdom row k)

end ArbitraryRowUnconditionalBranch

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowAxialAdjointGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowProjectedLowerOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowTransverseYoungBranch

def arbitraryRowAxialLowerScalar {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) : ℝ :=
  ∏ i ∈ precedingRows row, (shiftedRowGap lam row i + 1)

theorem sortedPrecedingPath_pairwise
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows row) :
    ((S.sort (· ≤ ·)) ++ [row]).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort S (· ≤ ·)
  have hne := List.nodup_iff_pairwise_ne.mp
    (Finset.sort_nodup S (· ≤ ·))
  have hstrict : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2
  apply List.pairwise_append.mpr
  refine ⟨hstrict, by simp, ?_⟩
  intro i hi j hj
  have hj' : j = row := by simpa using hj
  subst j
  exact (mem_precedingRows i row).mp
    (hsub ((Finset.mem_sort (· ≤ ·)).mp hi))

theorem arbitraryRowAxialLower_summand_of_highest
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1))) (hS : S ⊆ precedingRows row)
    (q : PolynomialSpace r n)
    (hhighest : ∀ a b : Fin (r + 1), a < b →
      polarization r n a b q = 0) :
    polarizationPathCoefficient lam row S •
        upperPolarizationPath
          ((S.sort (· ≤ ·)) ++ [row])
          (MvPolynomial.pderiv
            (variableIndex (polarizationPathStart row S) k) q) =
      (∏ i ∈ precedingRows row \ S, shiftedRowGap lam row i) •
        MvPolynomial.pderiv (variableIndex row k) q := by
  rw [polarizationPathStart_eq_sort_headD,
    upperPolarizationPath_pderiv_of_highest row
      (S.sort (· ≤ ·)) k q
      (sortedPrecedingPath_pairwise row S hS) hhighest,
    smul_smul, Finset.length_sort]
  unfold polarizationPathCoefficient
  have hsign : ((-1 : ℝ) ^ S.card) * ((-1 : ℝ) ^ S.card) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [mul_assoc, mul_comm
    (∏ i ∈ precedingRows row \ S, shiftedRowGap lam row i)
    ((-1 : ℝ) ^ S.card), ← mul_assoc, hsign, one_mul]

theorem arbitraryRowAxialLower_of_highest
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (q : PolynomialSpace r n)
    (hhighest : ∀ a b : Fin (r + 1), a < b →
      polarization r n a b q = 0) :
    arbitraryRowAxialLower lam row k q =
      arbitraryRowAxialLowerScalar lam row •
        MvPolynomial.pderiv (variableIndex row k) q := by
  classical
  rw [arbitraryRowAxialLower_apply]
  calc
    (∑ S ∈ (precedingRows row).powerset,
        polarizationPathCoefficient lam row S •
          upperPolarizationPath ((S.sort (· ≤ ·)) ++ [row])
            (MvPolynomial.pderiv
              (variableIndex (polarizationPathStart row S) k) q)) =
        ∑ S ∈ (precedingRows row).powerset,
          (∏ i ∈ precedingRows row \ S, shiftedRowGap lam row i) •
            MvPolynomial.pderiv (variableIndex row k) q := by
      apply Finset.sum_congr rfl
      intro S hS
      exact arbitraryRowAxialLower_summand_of_highest
        lam row k S (Finset.mem_powerset.mp hS) q hhighest
    _ = (∑ S ∈ (precedingRows row).powerset,
          ∏ i ∈ precedingRows row \ S, shiftedRowGap lam row i) •
            MvPolynomial.pderiv (variableIndex row k) q := by
      rw [Finset.sum_smul]
    _ = arbitraryRowAxialLowerScalar lam row •
            MvPolynomial.pderiv (variableIndex row k) q := by
      congr 1
      unfold arbitraryRowAxialLowerScalar
      simpa [add_comm] using
        (Finset.prod_add (fun _ : Fin (r + 1) => (1 : ℝ))
          (shiftedRowGap lam row) (precedingRows row)).symm

end ArbitraryRowAxialAdjointGram

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace AllRankRawForwardAxisRange

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherYoungIteratedAxialProjectionSemigroup
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph

theorem simultaneousHarmonicProjection_residual_mem_gram_all_degree
    {r n d : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) d) :
    ((p : PolynomialSpace r n) -
      ((simultaneousHarmonicProjection r n d p).val :
        PolynomialSpace r n)) ∈ youngGramRadialIdeal r n := by
  by_cases hd : 2 ≤ d
  · exact simultaneousHarmonicProjection_residual_mem_gram_of_two_le hd p
  · have hsmall : d < 2 := by omega
    have htrace : p ∈ homogeneousTraceFreeSubmodule r n d := by
      rw [mem_homogeneousTraceFreeSubmodule]
      exact fun i j =>
        traceOperator_eq_zero_of_isHomogeneous_degree_lt_two
          hsmall (p : PolynomialSpace r n) p.property i j
    let q : homogeneousTraceFreeSubmodule r n d := ⟨p, htrace⟩
    have hfix : simultaneousHarmonicProjection r n d p = q :=
      simultaneousHarmonicProjection_traceFree q
    rw [hfix]
    change (p : PolynomialSpace r n) - (p : PolynomialSpace r n) ∈ _
    simp

theorem youngHarmonicLift_residual_mem_gram_all_degree
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : homogeneousYoungHighestWeightSubmodule (n := n) lam) :
    (((p.val : SpherePacking.Fischer.Homogeneous
          ((r + 1) * n) (∑ i, lam i)) : PolynomialSpace r n) -
      ((youngHarmonicLift lam p : HarmonicYoungSpace (n := n) lam) :
        PolynomialSpace r n)) ∈ youngGramRadialIdeal r n :=
  simultaneousHarmonicProjection_residual_mem_gram_all_degree p.val

theorem reverseInterlacingPolynomialSeed_sub_harmonicBranch_mem_gram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    reverseInterlacingPolynomialSeed lam mu p -
      (reverseInterlacingHarmonicBranch (n := n) lam mu h p :
        PolynomialSpace (r + 1) (n + 1)) ∈
      youngGramRadialIdeal (r + 1) (n + 1) := by
  exact youngHarmonicLift_residual_mem_gram_all_degree lam
    (reverseInterlacingHighestWeightSeed lam mu h p)

theorem arbitraryRowAxialRaise_harmonicBranch_sub_rawSeed_mem_gram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (row : Fin (r + 2)) (p : HarmonicYoungSpace (n := n) mu) :
    arbitraryRowAxialRaise lam row (Fin.last n)
        (reverseInterlacingHarmonicBranch (n := n) lam mu h p :
          PolynomialSpace (r + 1) (n + 1)) -
      arbitraryRowAxialRaise lam row (Fin.last n)
        (reverseInterlacingPolynomialSeed lam mu p) ∈
      youngGramRadialIdeal (r + 1) (n + 1) := by
  apply arbitraryRowAxialRaise_sub_mem_youngGramRadialIdeal
    lam row (Fin.last n)
  simpa only [neg_sub] using
    (youngGramRadialIdeal (r + 1) (n + 1)).neg_mem
      (reverseInterlacingPolynomialSeed_sub_harmonicBranch_mem_gram
        lam mu h p)

theorem arbitraryRowAxialRaise_harmonicBranch_sub_adjacent_mem_gram_of_pathExchange
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (row : Fin (r + 2)) (coefficient : ℝ)
    (hexchange : ∀ p : HarmonicYoungSpace (n := n) mu,
      arbitraryRowAxialRaise low row (Fin.last n)
          (reverseInterlacingPolynomialSeed low mu p) -
        coefficient • reverseInterlacingPolynomialSeed high mu p ∈
        youngGramRadialIdeal (r + 1) (n + 1))
    (p : HarmonicYoungSpace (n := n) mu) :
    arbitraryRowAxialRaise low row (Fin.last n)
        (reverseInterlacingHarmonicBranch (n := n) low mu hlow p :
          PolynomialSpace (r + 1) (n + 1)) -
      coefficient •
        (reverseInterlacingHarmonicBranch (n := n) high mu hhigh p :
          PolynomialSpace (r + 1) (n + 1)) ∈
      youngGramRadialIdeal (r + 1) (n + 1) := by
  have hsource := arbitraryRowAxialRaise_harmonicBranch_sub_rawSeed_mem_gram
    low mu hlow row p
  have htarget :
      coefficient •
        (reverseInterlacingPolynomialSeed high mu p -
          (reverseInterlacingHarmonicBranch (n := n) high mu hhigh p :
            PolynomialSpace (r + 1) (n + 1))) ∈
        youngGramRadialIdeal (r + 1) (n + 1) := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact (youngGramRadialIdeal (r + 1) (n + 1)).mul_mem_left _
      (reverseInterlacingPolynomialSeed_sub_harmonicBranch_mem_gram
        high mu hhigh p)
  have hsum := (youngGramRadialIdeal (r + 1) (n + 1)).add_mem
    ((youngGramRadialIdeal (r + 1) (n + 1)).add_mem hsource (hexchange p))
    htarget
  convert hsum using 1 <;> module

end AllRankRawForwardAxisRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowBaseAxisChannel

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowProjectedLowerOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowUnconditionalBranch
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity

theorem arbitraryRowAxialLowerScalar_pos
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    0 < arbitraryRowAxialLowerScalar lam row := by
  unfold arbitraryRowAxialLowerScalar
  apply Finset.prod_pos
  intro i _
  unfold shiftedRowGap
  positivity

theorem arbitraryRowAxialRaise_fischer_inner_eq_lowerScalar_mul_coordinate
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p q : PolynomialSpace r n)
    (hhighest : ∀ a b : Fin (r + 1), a < b →
      polarization r n a b q = 0) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (arbitraryRowAxialRaise lam row k p) q =
      arbitraryRowAxialLowerScalar lam row *
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (MvPolynomial.X (variableIndex row k) * p) q := by
  rw [arbitraryRowAxialRaise_fischer_adjoint lam row k p q,
    arbitraryRowAxialLower_of_highest lam row k q hhighest,
    SpherePacking.Fischer.polynomialInner_smul_right,
    SpherePacking.Fischer.polynomialInner_X_mul]

end ArbitraryRowBaseAxisChannel

namespace AllRankRawProjectedRaiseMickelsson

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowBaseAxisChannel
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowUnconditionalBranch

def arbitraryRowSameAxisHarmonicRaise
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (row : Fin (r + 1)) (k : Fin n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (raiseWeight lam row) :=
  (youngHarmonicLift (raiseWeight lam row)).comp
    ((arbitraryRowHighestWeightRaise lam hdom row k).comp
      (harmonicYoungHighestWeightEmbedding lam))

theorem arbitraryRowSameAxisHarmonicRaise_inner
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) lam)
    (q : HarmonicYoungSpace (n := n) (raiseWeight lam row)) :
    ⟪arbitraryRowSameAxisHarmonicRaise lam hdom row k p, q⟫_ℝ =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (arbitraryRowAxialRaise lam row k
          (p : PolynomialSpace r n))
        (q : PolynomialSpace r n) := by
  change
    ⟪youngHarmonicLift (raiseWeight lam row)
      (arbitraryRowHighestWeightRaise lam hdom row k
        (harmonicYoungHighestWeightEmbedding lam p)), q⟫_ℝ = _
  exact youngHarmonicLift_fischer_inner (raiseWeight lam row)
    (arbitraryRowHighestWeightRaise lam hdom row k
      (harmonicYoungHighestWeightEmbedding lam p)) q

theorem projectedCoordinateRaise_eq_arbitraryRowSameAxisHarmonicRaise
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateRaise (raiseWeight lam row) lam
        (sum_raiseWeight lam row) row
        (EuclideanSpace.basisFun (Fin n) ℝ k) p =
      (arbitraryRowAxialLowerScalar lam row)⁻¹ •
        arbitraryRowSameAxisHarmonicRaise lam hdom row k p := by
  apply ext_inner_right ℝ
  intro q
  have hq := (mem_harmonicYoungSubmodule (raiseWeight lam row)
    (q : PolynomialSpace r n)).mp q.property
  have hpair :=
    arbitraryRowAxialRaise_fischer_inner_eq_lowerScalar_mul_coordinate
      lam row k (p : PolynomialSpace r n)
        (q : PolynomialSpace r n) hq.2.2.2
  have hscalar : arbitraryRowAxialLowerScalar lam row ≠ 0 :=
    (arbitraryRowAxialLowerScalar_pos lam row).ne'
  have hraise := arbitraryRowSameAxisHarmonicRaise_inner
    lam hdom row k p q
  rw [young_inner_eq_polynomialInner] at hraise
  change
    ⟪youngHomogeneousProjection (raiseWeight lam row)
      (rowAxisHomogeneous (raiseWeight lam row) lam
        (sum_raiseWeight lam row) row
          (EuclideanSpace.basisFun (Fin n) ℝ k) p), q⟫_ℝ =
      ⟪(arbitraryRowAxialLowerScalar lam row)⁻¹ •
        arbitraryRowSameAxisHarmonicRaise lam hdom row k p, q⟫_ℝ
  rw [youngHomogeneousProjection_inner, young_inner_eq_polynomialInner]
  change
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (rowAxisPolynomial row (EuclideanSpace.basisFun (Fin n) ℝ k) *
        (p : PolynomialSpace r n))
      (q : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((arbitraryRowAxialLowerScalar lam row)⁻¹ •
          ((arbitraryRowSameAxisHarmonicRaise lam hdom row k p :
            HarmonicYoungSpace (n := n) (raiseWeight lam row)) :
              PolynomialSpace r n))
        (q : PolynomialSpace r n)
  rw [SpherePacking.Fischer.polynomialInner_smul_left, hraise]
  change
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (rowAxisPolynomial row (EuclideanSpace.basisFun (Fin n) ℝ k) *
        (p : PolynomialSpace r n))
      (q : PolynomialSpace r n) =
      (arbitraryRowAxialLowerScalar lam row)⁻¹ *
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (arbitraryRowAxialRaise lam row k
            (p : PolynomialSpace r n))
          (q : PolynomialSpace r n)
  have haxis : rowAxisPolynomial row
      (EuclideanSpace.basisFun (Fin n) ℝ k) =
        MvPolynomial.X (variableIndex row k) := by
    simp [rowAxisPolynomial_eq_sum, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
  rw [haxis, hpair, ← mul_assoc, inv_mul_cancel₀ hscalar, one_mul]

end AllRankRawProjectedRaiseMickelsson

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace

namespace AllRankCanonicalForwardAxisRange

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawForwardAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowBaseAxisChannel
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowUnconditionalBranch
open MetricCodes.Spherical.HigherYoungIteratedAxialProjectionSemigroup
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph

theorem arbitraryRowSameAxisHarmonicRaise_sub_raw_mem_gram
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) lam) :
    ((arbitraryRowSameAxisHarmonicRaise lam hdom row k p :
        HarmonicYoungSpace (n := n) (raiseWeight lam row)) :
          PolynomialSpace r n) -
      arbitraryRowAxialRaise lam row k (p : PolynomialSpace r n) ∈
      youngGramRadialIdeal r n := by
  have h := youngHarmonicLift_residual_mem_gram_all_degree
    (raiseWeight lam row)
    (arbitraryRowHighestWeightRaise lam hdom row k
      (harmonicYoungHighestWeightEmbedding lam p))
  change
    arbitraryRowAxialRaise lam row k (p : PolynomialSpace r n) -
      ((arbitraryRowSameAxisHarmonicRaise lam hdom row k p :
        HarmonicYoungSpace (n := n) (raiseWeight lam row)) :
          PolynomialSpace r n) ∈ youngGramRadialIdeal r n at h
  simpa only [neg_sub] using (youngGramRadialIdeal r n).neg_mem h

theorem arbitraryRowSameAxisHarmonicRaise_reverseBranch_eq_of_pathExchange
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hdom : Antitone low)
    (coefficient : ℝ)
    (hexchange : ∀ p : HarmonicYoungSpace (n := n) mu,
      arbitraryRowAxialRaise low row (Fin.last n)
          (reverseInterlacingPolynomialSeed low mu p) -
        coefficient •
          reverseInterlacingPolynomialSeed (raiseWeight low row) mu p ∈
        youngGramRadialIdeal (r + 1) (n + 1))
    (p : HarmonicYoungSpace (n := n) mu) :
    arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
        (reverseInterlacingHarmonicBranch (n := n) low mu hlow p) =
      coefficient • reverseInterlacingHarmonicBranch
        (n := n) (raiseWeight low row) mu hhigh p := by
  let source : HarmonicYoungSpace (n := n + 1) low :=
    reverseInterlacingHarmonicBranch (n := n) low mu hlow p
  let target : HarmonicYoungSpace (n := n + 1)
      (raiseWeight low row) :=
    reverseInterlacingHarmonicBranch (n := n)
      (raiseWeight low row) mu hhigh p
  let raised : HarmonicYoungSpace (n := n + 1)
      (raiseWeight low row) :=
    arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n) source
  have hraw :=
    arbitraryRowAxialRaise_harmonicBranch_sub_adjacent_mem_gram_of_pathExchange
      low (raiseWeight low row) mu hlow hhigh row coefficient hexchange p
  have hproject := arbitraryRowSameAxisHarmonicRaise_sub_raw_mem_gram
    low hdom row (Fin.last n) source
  have hdiff : ((raised - coefficient • target :
      HarmonicYoungSpace (n := n + 1) (raiseWeight low row)) :
        PolynomialSpace (r + 1) (n + 1)) ∈
      youngGramRadialIdeal (r + 1) (n + 1) := by
    change
      ((raised : PolynomialSpace (r + 1) (n + 1)) -
        coefficient • (target : PolynomialSpace (r + 1) (n + 1))) ∈ _
    convert (youngGramRadialIdeal (r + 1) (n + 1)).add_mem
      hproject hraw using 1 <;> module
  exact sub_eq_zero.mp
    (harmonicYoung_eq_zero_of_mem_youngGramRadialIdeal
      (raiseWeight low row) (raised - coefficient • target) hdiff)

theorem projectedCoordinateRaise_reverseInterlacingHarmonicBranch_eq_of_pathExchange
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hdom : Antitone low)
    (coefficient : ℝ)
    (hexchange : ∀ p : HarmonicYoungSpace (n := n) mu,
      arbitraryRowAxialRaise low row (Fin.last n)
          (reverseInterlacingPolynomialSeed low mu p) -
        coefficient •
          reverseInterlacingPolynomialSeed (raiseWeight low row) mu p ∈
        youngGramRadialIdeal (r + 1) (n + 1))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch (n := n) low mu hlow p) =
      ((arbitraryRowAxialLowerScalar low row)⁻¹ * coefficient) •
        reverseInterlacingHarmonicBranch
          (n := n) (raiseWeight low row) mu hhigh p := by
  rw [projectedCoordinateRaise_eq_arbitraryRowSameAxisHarmonicRaise
    low hdom row (Fin.last n),
    arbitraryRowSameAxisHarmonicRaise_reverseBranch_eq_of_pathExchange
      low mu row hlow hhigh hdom coefficient hexchange p,
    smul_smul]

theorem projectedCoordinateRaise_reverseInterlacingHarmonicBranch_mem_range_of_pathExchange
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hdom : Antitone low)
    (coefficient : ℝ)
    (hexchange : ∀ p : HarmonicYoungSpace (n := n) mu,
      arbitraryRowAxialRaise low row (Fin.last n)
          (reverseInterlacingPolynomialSeed low mu p) -
        coefficient •
          reverseInterlacingPolynomialSeed (raiseWeight low row) mu p ∈
        youngGramRadialIdeal (r + 1) (n + 1))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch (n := n) low mu hlow p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch
          (n := n) (raiseWeight low row) mu hhigh) := by
  refine ⟨((arbitraryRowAxialLowerScalar low row)⁻¹ * coefficient) • p, ?_⟩
  rw [map_smul]
  exact (projectedCoordinateRaise_reverseInterlacingHarmonicBranch_eq_of_pathExchange
    low mu row hlow hhigh hdom coefficient hexchange p).symm

end AllRankCanonicalForwardAxisRange

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace AllRankCanonicalFibreAxisTransfer

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinFibreNormalization
open MetricCodes.Spherical.HigherRepresentationGraph

theorem canonicalFibreAxisCoefficient_sq
    (raw sourceGram targetGram : ℝ)
    (hsource : 0 < sourceGram) (htarget : 0 < targetGram) :
    (raw * Real.sqrt targetGram / Real.sqrt sourceGram) ^ 2 =
      raw ^ 2 * targetGram / sourceGram := by
  have hs : Real.sqrt sourceGram ≠ 0 :=
    (Real.sqrt_pos.mpr hsource).ne'
  rw [div_pow, mul_pow, Real.sq_sqrt htarget.le,
    Real.sq_sqrt hsource.le]

end AllRankCanonicalFibreAxisTransfer

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

namespace HigherYoungArbitraryRankAdjacentInterlacingSchedule

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingTriangularCoefficient
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem interlacingGap_raiseWeight
    {r : ℕ} {low : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (hlow : Interlaces low mu)
    (row i : Fin (r + 2)) :
    interlacingGap (raiseWeight low row) mu i =
      interlacingGap low mu i + if i = row then 1 else 0 := by
  classical
  by_cases hi : i = row
  · subst i
    have hbase := appendZeroWeight_le_of_interlaces hlow row
    simp only [interlacingGap, raiseWeight, Function.update_self,
      if_true]
    omega
  · have hri : row ≠ i := Ne.symm hi
    simp [interlacingGap, raiseWeight, hi]

theorem reverseInterlacingRowSchedule_raiseWeight_count
    {r : ℕ} {low : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (hlow : Interlaces low mu)
    (row i : Fin (r + 2)) :
    (reverseInterlacingRowSchedule (raiseWeight low row) mu).count i =
      (reverseInterlacingRowSchedule low mu).count i +
        if i = row then 1 else 0 := by
  rw [reverseInterlacingRowSchedule_count,
    reverseInterlacingRowSchedule_count,
    interlacingGap_raiseWeight hlow row i]

theorem reverseInterlacingRowSchedule_raiseWeight_perm
    {r : ℕ} {low : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (hlow : Interlaces low mu)
    (row : Fin (r + 2)) :
    (reverseInterlacingRowSchedule (raiseWeight low row) mu).Perm
      (reverseInterlacingRowSchedule low mu ++ [row]) := by
  classical
  apply List.perm_iff_count.mpr
  intro i
  rw [reverseInterlacingRowSchedule_raiseWeight_count hlow row i,
    List.count_append]
  by_cases hi : i = row
  · subst i
    simp
  · simp [hi, Ne.symm hi]

def adjacentReversePrefix {r : ℕ}
    (low : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) : List (Fin (r + 2)) :=
  (reverseInterlacingRowSchedule low mu).filter
    (fun i => decide (row ≤ i))

def adjacentReverseSuffix {r : ℕ}
    (low : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) : List (Fin (r + 2)) :=
  (reverseInterlacingRowSchedule low mu).filter
    (fun i => decide (i < row))

theorem le_of_mem_adjacentReversePrefix {r : ℕ}
    (low : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row i : Fin (r + 2))
    (hi : i ∈ adjacentReversePrefix low mu row) : row ≤ i := by
  simpa [adjacentReversePrefix] using (List.mem_filter.mp hi).2

theorem lt_of_mem_adjacentReverseSuffix {r : ℕ}
    (low : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row i : Fin (r + 2))
    (hi : i ∈ adjacentReverseSuffix low mu row) : i < row := by
  simpa [adjacentReverseSuffix] using (List.mem_filter.mp hi).2

theorem reverseInterlacingRowSchedule_eq_adjacentReversePrefix_append_suffix
    {r : ℕ} (low : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) :
    reverseInterlacingRowSchedule low mu =
      adjacentReversePrefix low mu row ++
        adjacentReverseSuffix low mu row := by
  classical
  let pref := adjacentReversePrefix low mu row
  let suff := adjacentReverseSuffix low mu row
  have hperm : (pref ++ suff).Perm
      (reverseInterlacingRowSchedule low mu) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.count_append]
    by_cases hi : row ≤ i
    · have hprefix : pref.count i =
          (reverseInterlacingRowSchedule low mu).count i := by
        exact List.count_filter (by simpa using hi)
      have hsuffix : suff.count i = 0 := by
        apply List.count_eq_zero.mpr
        intro hmem
        have hlt := lt_of_mem_adjacentReverseSuffix
          low mu row i hmem
        exact (not_lt_of_ge hi) hlt
      rw [hprefix, hsuffix, Nat.add_zero]
    · have hlt : i < row := lt_of_not_ge hi
      have hprefix : pref.count i = 0 := by
        apply List.count_eq_zero.mpr
        intro hmem
        exact hi (le_of_mem_adjacentReversePrefix
          low mu row i hmem)
      have hsuffix : suff.count i =
          (reverseInterlacingRowSchedule low mu).count i := by
        exact List.count_filter (by simpa using hlt)
      rw [hprefix, hsuffix, Nat.zero_add]
  have hsorted := reverseInterlacingRowSchedule_pairwise_ge low mu
  have hprefix_sorted : pref.Pairwise (· ≥ ·) :=
    hsorted.filter (fun i => decide (row ≤ i))
  have hsuffix_sorted : suff.Pairwise (· ≥ ·) :=
    hsorted.filter (fun i => decide (i < row))
  have hsplit_sorted : (pref ++ suff).Pairwise (· ≥ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hprefix_sorted, hsuffix_sorted, ?_⟩
    intro a ha b hb
    exact (le_of_lt (lt_of_mem_adjacentReverseSuffix
      low mu row b hb)).trans
        (le_of_mem_adjacentReversePrefix low mu row a ha)
  exact hperm.symm.eq_of_sortedGE
    (List.sortedGE_iff_pairwise.mpr hsorted)
    (List.sortedGE_iff_pairwise.mpr hsplit_sorted)

theorem reverseInterlacingRowSchedule_raiseWeight_eq_prefix_cons_suffix
    {r : ℕ} {low : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (hlow : Interlaces low mu)
    (row : Fin (r + 2)) :
    reverseInterlacingRowSchedule (raiseWeight low row) mu =
      adjacentReversePrefix low mu row ++ row ::
        adjacentReverseSuffix low mu row := by
  classical
  let pref := adjacentReversePrefix low mu row
  let suff := adjacentReverseSuffix low mu row
  have hlowSchedule : reverseInterlacingRowSchedule low mu = pref ++ suff :=
    reverseInterlacingRowSchedule_eq_adjacentReversePrefix_append_suffix
      low mu row
  have hperm :
      (reverseInterlacingRowSchedule (raiseWeight low row) mu).Perm
        (pref ++ row :: suff) := by
    have hfirst := reverseInterlacingRowSchedule_raiseWeight_perm hlow row
    rw [hlowSchedule] at hfirst
    have hswap : (pref ++ suff ++ [row]).Perm (pref ++ row :: suff) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := suff) (l₂ := [row])).append_left pref
    exact hfirst.trans hswap
  have hsortedLow := reverseInterlacingRowSchedule_pairwise_ge low mu
  have hprefix_sorted : pref.Pairwise (· ≥ ·) :=
    hsortedLow.filter (fun i => decide (row ≤ i))
  have hsuffix_sorted : suff.Pairwise (· ≥ ·) :=
    hsortedLow.filter (fun i => decide (i < row))
  have hcons_sorted : (row :: suff).Pairwise (· ≥ ·) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_, hsuffix_sorted⟩
    intro i hi
    exact le_of_lt (lt_of_mem_adjacentReverseSuffix low mu row i hi)
  have htarget_sorted : (pref ++ row :: suff).Pairwise (· ≥ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hprefix_sorted, hcons_sorted, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with hrow | hb
    · subst b
      exact le_of_mem_adjacentReversePrefix low mu row a ha
    · exact (le_of_lt (lt_of_mem_adjacentReverseSuffix
        low mu row b hb)).trans
          (le_of_mem_adjacentReversePrefix low mu row a ha)
  exact hperm.eq_of_sortedGE
    (List.sortedGE_iff_pairwise.mpr
      (reverseInterlacingRowSchedule_pairwise_ge (raiseWeight low row) mu))
    (List.sortedGE_iff_pairwise.mpr htarget_sorted)

theorem arbitraryRowPathWeight_append {r : ℕ}
    (lam : Fin (r + 2) → ℕ)
    (pref suff : List (Fin (r + 2))) :
    arbitraryRowPathWeight lam (pref ++ suff) =
      arbitraryRowPathWeight (arbitraryRowPathWeight lam pref) suff := by
  simp only [arbitraryRowPathWeight_eq_foldl, List.foldl_append]

theorem arbitraryRowPathWeight_adjacentReversePrefix_append_suffix
    {r : ℕ} {low : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (hlow : Interlaces low mu)
    (row : Fin (r + 2)) :
    arbitraryRowPathWeight (appendZeroWeight mu)
        (adjacentReversePrefix low mu row ++
          adjacentReverseSuffix low mu row) = low := by
  rw [← reverseInterlacingRowSchedule_eq_adjacentReversePrefix_append_suffix]
  exact arbitraryRowPathWeight_reverseInterlacingRowSchedule hlow

#print axioms arbitraryRowPathWeight_adjacentReversePrefix_append_suffix

end HigherYoungArbitraryRankAdjacentInterlacingSchedule

end

end Spherical

end MetricCodes

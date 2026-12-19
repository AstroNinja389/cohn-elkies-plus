/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 56033–59113.
-/
import OpenMetric06
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical
namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankClebschBranchCoherence

open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem commonAxisReflection_base_to_moving_metriccodes2_17b3e1d2
    {n : ℕ} (o x : SpherePoint n) :
    AssociatedAxisTransport.commonAxisReflection o.val x.val o.val =
      x.val :=
  AssociatedAxisTransport.commonAxisReflection_apply_left
    o.val x.val o.property x.property

theorem projectedCoordinateRaise_movingFibre
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (o x : SpherePoint n)
    (base : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (v : E) :
    projectedCoordinateRaise mu lam hdeg row x.val
        (movingYoungFibre lam o base x v) =
      youngOrthogonalIsometry
        (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu
        (projectedCoordinateRaise mu lam hdeg row o.val (base v)) := by
  change
    projectedCoordinateRaise mu lam hdeg row x.val
        (youngOrthogonalIsometry
          (AssociatedAxisTransport.commonAxisReflection o.val x.val)
          lam (base v)) = _
  simpa only [commonAxisReflection_base_to_moving_metriccodes2_17b3e1d2 o x] using
    (projectedCoordinateRaise_equivariant
      (AssociatedAxisTransport.commonAxisReflection o.val x.val)
      mu lam hdeg row o.val (base v))

theorem projectedCoordinateLower_movingFibre
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (o x : SpherePoint n)
    (base : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (v : E) :
    projectedCoordinateLower mu lam hdeg row x.val
        (movingYoungFibre lam o base x v) =
      youngOrthogonalIsometry
        (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu
        (projectedCoordinateLower mu lam hdeg row o.val (base v)) := by
  change
    projectedCoordinateLower mu lam hdeg row x.val
        (youngOrthogonalIsometry
          (AssociatedAxisTransport.commonAxisReflection o.val x.val)
          lam (base v)) = _
  simpa only [commonAxisReflection_base_to_moving_metriccodes2_17b3e1d2 o x] using
    (projectedCoordinateLower_equivariant
      (AssociatedAxisTransport.commonAxisReflection o.val x.val)
      mu lam hdeg row o.val (base v))

theorem projectedCoordinateRaise_movingFibre_eq_smul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (o : SpherePoint n)
    (source : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (target : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) mu)
    (c : ℝ)
    (hbase : ∀ v : E,
      projectedCoordinateRaise mu lam hdeg row o.val (source v) =
        c • target v)
    (x : SpherePoint n) (v : E) :
    projectedCoordinateRaise mu lam hdeg row x.val
        (movingYoungFibre lam o source x v) =
      c • movingYoungFibre mu o target x v := by
  rw [projectedCoordinateRaise_movingFibre, hbase]
  exact (youngOrthogonalIsometry
    (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu).map_smul
      c (target v)

theorem projectedCoordinateLower_movingFibre_eq_smul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (o : SpherePoint n)
    (source : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (target : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) mu)
    (c : ℝ)
    (hbase : ∀ v : E,
      projectedCoordinateLower mu lam hdeg row o.val (source v) =
        c • target v)
    (x : SpherePoint n) (v : E) :
    projectedCoordinateLower mu lam hdeg row x.val
        (movingYoungFibre lam o source x v) =
      c • movingYoungFibre mu o target x v := by
  rw [projectedCoordinateLower_movingFibre, hbase]
  exact (youngOrthogonalIsometry
    (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu).map_smul
      c (target v)

end AllRankClebschBranchCoherence

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace AllRankArbitraryRowBranchingOperator

open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity

def precedingRows {r : ℕ} (row : Fin (r + 1)) : Finset (Fin (r + 1)) :=
  Finset.univ.filter (fun i => i < row)

@[simp] theorem mem_precedingRows {r : ℕ}
    (i row : Fin (r + 1)) : i ∈ precedingRows row ↔ i < row := by
  simp [precedingRows]

def shiftedRowGap {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row i : Fin (r + 1)) : ℝ :=
  ((lam i - lam row : ℕ) : ℝ) +
    ((row.val - i.val - 1 : ℕ) : ℝ)

def arbitraryRowLeadingScalar {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) : ℝ :=
  ∏ i ∈ precedingRows row, shiftedRowGap lam row i

def lowerPolarizationPath {r n : ℕ} :
    List (Fin (r + 1)) →
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
  | [] => LinearMap.id
  | [_] => LinearMap.id
  | i :: j :: rest =>
      (polarization r n j i).comp
        (lowerPolarizationPath (j :: rest))

def polarizationPathStart {r : ℕ}
    (row : Fin (r + 1)) (S : Finset (Fin (r + 1))) : Fin (r + 1) :=
  if h : S.Nonempty then S.min' h else row

def polarizationPathCoefficient {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (S : Finset (Fin (r + 1))) : ℝ :=
  (-1 : ℝ) ^ S.card *
    ∏ i ∈ precedingRows row \ S, shiftedRowGap lam row i

def arbitraryRowAxialRaise {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) (k : Fin n) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ S ∈ (precedingRows row).powerset,
    polarizationPathCoefficient lam row S •
      ((LinearMap.mulLeft ℝ
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k))).comp
        (lowerPolarizationPath
          ((S.sort (· ≤ ·)) ++ [row])))

@[simp] theorem arbitraryRowAxialRaise_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise lam row k p =
      ∑ S ∈ (precedingRows row).powerset,
        polarizationPathCoefficient lam row S •
          (MvPolynomial.X
            (variableIndex (polarizationPathStart row S) k) *
            lowerPolarizationPath
              ((S.sort (· ≤ ·)) ++ [row]) p) := by
  simp [arbitraryRowAxialRaise]

@[simp] theorem polarizationPathStart_empty {r : ℕ}
    (row : Fin (r + 1)) :
    polarizationPathStart row ∅ = row := by
  simp [polarizationPathStart]

theorem polarizationPathStart_lt_of_nonempty {r : ℕ}
    (row : Fin (r + 1)) (S : Finset (Fin (r + 1)))
    (hS : S.Nonempty) (hsub : S ⊆ precedingRows row) :
    polarizationPathStart row S < row := by
  rw [polarizationPathStart, dif_pos hS]
  exact (mem_precedingRows _ _).mp
    (hsub (Finset.min'_mem S hS))

theorem shiftedRowGap_pos
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row i : Fin (r + 1)) (hi : i < row)
    (hstrict : ∀ j : Fin (r + 1),
      j.val + 1 = row.val → lam row < lam j) :
    0 < shiftedRowGap lam row i := by
  by_cases hadj : i.val + 1 = row.val
  · have hgap : 0 < lam i - lam row :=
      Nat.sub_pos_of_lt (hstrict i hadj)
    unfold shiftedRowGap
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hgap)
      (by positivity)
  · have hshift : 0 < row.val - i.val - 1 := by
      have hil : i.val < row.val := hi
      omega
    unfold shiftedRowGap
    exact add_pos_of_nonneg_of_pos (by positivity)
      (by exact_mod_cast hshift)

theorem arbitraryRowLeadingScalar_pos
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hstrict : ∀ j : Fin (r + 1),
      j.val + 1 = row.val → lam row < lam j) :
    0 < arbitraryRowLeadingScalar lam row := by
  unfold arbitraryRowLeadingScalar
  apply Finset.prod_pos
  intro i hi
  exact shiftedRowGap_pos lam row i
    ((mem_precedingRows i row).mp hi) hstrict

end AllRankArbitraryRowBranchingOperator

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRankInterlacingGapSchedule

open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.ThreeRowYoungBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

def interlacingGap {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) : ℕ :=
  lam row - appendZeroWeight mu row

theorem appendZeroWeight_le_of_interlaces {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (row : Fin (r + 2)) :
    appendZeroWeight mu row ≤ lam row := by
  induction row using Fin.lastCases with
  | last => simp
  | cast i => simpa using (h i).1

theorem appendZeroWeight_add_interlacingGap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (row : Fin (r + 2)) :
    appendZeroWeight mu row + interlacingGap lam mu row = lam row := by
  unfold interlacingGap
  exact Nat.add_sub_of_le (appendZeroWeight_le_of_interlaces h row)

theorem interlaces_of_between_appendZero_and_target {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (theta : Fin (r + 2) → ℕ)
    (hlower : ∀ row, appendZeroWeight mu row ≤ theta row)
    (hupper : ∀ row, theta row ≤ lam row) :
    Interlaces theta mu := by
  intro i
  constructor
  · simpa using hlower i.castSucc
  · exact (hupper i.succ).trans (h i).2

def interlacingRowSchedule {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ) :
    List (Fin (r + 2)) :=
  (List.finRange (r + 2)).flatMap fun row =>
    List.replicate (interlacingGap lam mu row) row

theorem foldl_raiseWeight_apply {r : ℕ}
    (rows : List (Fin (r + 2))) (weight : Fin (r + 2) → ℕ)
    (row : Fin (r + 2)) :
    (rows.foldl (fun w i => raiseWeight w i) weight) row =
      weight row + rows.count row := by
  classical
  induction rows generalizing weight with
  | nil => simp
  | cons i rows ih =>
      rw [List.foldl_cons, ih]
      by_cases hi : i = row
      · subst i
        simp [raiseWeight]
        omega
      · have hri : row ≠ i := Ne.symm hi
        simp [raiseWeight, hi, hri]

theorem interlacingRowSchedule_count {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) :
    (interlacingRowSchedule lam mu).count row =
      interlacingGap lam mu row := by
  classical
  have hgeneral (l : List (Fin (r + 2))) (hl : l.Nodup)
      (f : Fin (r + 2) → ℕ) (i : Fin (r + 2)) :
      (l.flatMap fun j => List.replicate (f j) j).count i =
        if i ∈ l then f i else 0 := by
    induction l with
    | nil => simp
    | cons j tail ih =>
        have hnodup := (List.nodup_cons.mp hl)
        rw [List.flatMap_cons, List.count_append, ih hnodup.2]
        by_cases hji : j = i
        · subst j
          simp [hnodup.1]
        · have hij : i ≠ j := Ne.symm hji
          simp [List.count_replicate, hji, hij]
  simpa [interlacingRowSchedule] using
    hgeneral (List.finRange (r + 2))
      (List.nodup_finRange (r + 2)) (interlacingGap lam mu) row

end HigherYoungArbitraryRankInterlacingGapSchedule

namespace HigherYoungArbitraryRankInterlacingLegalSchedule

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem foldl_interlaces_of_count_le_gap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (rows : List (Fin (r + 2)))
    (hrows : ∀ row, rows.count row ≤ interlacingGap lam mu row) :
    Interlaces
      (rows.foldl (fun weight row => raiseWeight weight row)
        (appendZeroWeight mu)) mu := by
  apply interlaces_of_between_appendZero_and_target h
    (rows.foldl (fun weight row => raiseWeight weight row)
      (appendZeroWeight mu))
  · intro row
    rw [foldl_raiseWeight_apply]
    omega
  · intro row
    rw [foldl_raiseWeight_apply]
    have hgap := appendZeroWeight_add_interlacingGap h row
    have hcount := hrows row
    omega

theorem foldl_strict_predecessor_of_count_lt_gap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (rows : List (Fin (r + 2)))
    (hrows : ∀ row, rows.count row ≤ interlacingGap lam mu row)
    (row j : Fin (r + 2))
    (hrow : rows.count row < interlacingGap lam mu row)
    (hj : j.val + 1 = row.val) :
    (rows.foldl (fun weight i => raiseWeight weight i)
        (appendZeroWeight mu)) row <
      (rows.foldl (fun weight i => raiseWeight weight i)
        (appendZeroWeight mu)) j := by
  let theta : Fin (r + 2) → ℕ :=
    rows.foldl (fun weight i => raiseWeight weight i)
      (appendZeroWeight mu)
  have htheta := foldl_interlaces_of_count_le_gap h rows hrows
  have hval : row.val ≠ 0 := by omega
  let i : Fin (r + 1) :=
    ⟨j.val, by have hjlt := j.isLt; omega⟩
  have hjcast : i.castSucc = j := Fin.ext rfl
  have hisucc : i.succ = row := Fin.ext hj
  have hgap := appendZeroWeight_add_interlacingGap h row
  have hcount := foldl_raiseWeight_apply rows (appendZeroWeight mu) row
  have htheta_lt : theta row < lam row := by
    change (rows.foldl (fun weight i => raiseWeight weight i)
      (appendZeroWeight mu)) row < lam row
    omega
  have htarget : lam row ≤ mu i := by
    simpa [hisucc] using (h i).2
  have hpreceding : mu i ≤ theta j := by
    simpa [hjcast] using (htheta i).1
  exact htheta_lt.trans_le (htarget.trans hpreceding)

theorem foldl_arbitraryRowLeadingScalar_pos_of_count_lt_gap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (rows : List (Fin (r + 2)))
    (hrows : ∀ row, rows.count row ≤ interlacingGap lam mu row)
    (row : Fin (r + 2))
    (hrow : rows.count row < interlacingGap lam mu row) :
    0 < arbitraryRowLeadingScalar
      (rows.foldl (fun weight i => raiseWeight weight i)
        (appendZeroWeight mu)) row := by
  apply arbitraryRowLeadingScalar_pos
  intro j hj
  exact foldl_strict_predecessor_of_count_lt_gap h rows hrows
    row j hrow hj

def reverseInterlacingRowSchedule {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ) :
    List (Fin (r + 2)) :=
  (interlacingRowSchedule lam mu).reverse

theorem reverseInterlacingRowSchedule_count {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) :
    (reverseInterlacingRowSchedule lam mu).count row =
      interlacingGap lam mu row := by
  rw [reverseInterlacingRowSchedule, List.count_reverse]
  exact interlacingRowSchedule_count lam mu row

theorem foldl_reverseInterlacingRowSchedule_eq_target {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) :
    (reverseInterlacingRowSchedule lam mu).foldl
      (fun weight row => raiseWeight weight row)
      (appendZeroWeight mu) = lam := by
  funext row
  rw [foldl_raiseWeight_apply,
    reverseInterlacingRowSchedule_count,
    appendZeroWeight_add_interlacingGap h row]

end HigherYoungArbitraryRankInterlacingLegalSchedule

namespace HigherYoungSameAxisCoefficient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

def transverseGramIdeal (n : ℕ) : Ideal (PolynomialSpace 1 n) :=
  Ideal.span ({rowPairingPolynomial (r := 1) (n := n) 0 0,
    rowPairingPolynomial (r := 1) (n := n) 0 1} :
      Set (PolynomialSpace 1 n))

theorem transverseGramIdeal_ne_top (n : ℕ) :
    transverseGramIdeal n ≠ ⊤ := by
  let e : PolynomialSpace 1 n →+* ℝ :=
    MvPolynomial.eval (fun _ => 0)
  have hle : transverseGramIdeal n ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro p (rfl | rfl)
    · simp [e, rowPairingPolynomial]
    · simp [e, rowPairingPolynomial]
  intro htop
  have hone : (1 : PolynomialSpace 1 n) ∈ transverseGramIdeal n := by
    rw [htop]
    trivial
  have he := hle hone
  change e 1 = 0 at he
  norm_num at he

noncomputable instance transverseGramQuotient_nontrivial (n : ℕ) :
    Nontrivial ((PolynomialSpace 1 n) ⧸ transverseGramIdeal n) :=
  Ideal.Quotient.nontrivial_iff.mpr (transverseGramIdeal_ne_top n)

end HigherYoungSameAxisCoefficient

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem polarization_rowPairingPolynomial {r n : ℕ}
    (i j a b : Fin (r + 1)) :
    polarization r n i j
        (rowPairingPolynomial (r := r) (n := n) a b) =
      (if j = a then rowPairingPolynomial (r := r) (n := n) i b else 0) +
        (if j = b then rowPairingPolynomial (r := r) (n := n) a i else 0) := by
  classical
  unfold rowPairingPolynomial
  rw [map_sum]
  simp_rw [polarization_mul_euler, polarization_X_euler]
  by_cases hja : j = a
  · subst a
    by_cases hjb : j = b
    · subst b
      simp [Finset.sum_add_distrib]
    · simp [hjb]
  · by_cases hjb : j = b
    · subst b
      simp [hja]
    · simp [hja, hjb]

namespace ArbitraryRankMixedTraceRegularity

open MetricCodes.Spherical.HigherHarmonicYoung

abbrev UpperGramPair (r : ℕ) :=
  {z : Fin (r + 1) × Fin (r + 1) // z.1 ≤ z.2}

def gramPairPolynomial {r : ℕ} (n : ℕ)
    (z : UpperGramPair r) : PolynomialSpace r n :=
  rowPairingPolynomial (n := n) z.val.1 z.val.2

def gramQuadraticList (r n : ℕ) : List (PolynomialSpace r n) :=
  (Finset.univ : Finset (UpperGramPair r)).toList.map
    (gramPairPolynomial n)

def gramPriorIdeal (r n k : ℕ) : Ideal (PolynomialSpace r n) :=
  Ideal.ofList ((gramQuadraticList r n).take k)

theorem mem_ideal_smul_top_iff {R : Type*} [CommRing R]
    (I : Ideal R) (p : R) :
    p ∈ (I • (⊤ : Submodule R R) : Submodule R R) ↔ p ∈ I := by
  rw [Ideal.smul_top_eq_map]
  simpa using
    (show p ∈ Submodule.restrictScalars R
      (Ideal.map (algebraMap R R) I) ↔ p ∈ I by simp)

theorem gramQuadraticList_weaklyRegular_iff_saturation
    (r n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialSpace r n)
        (gramQuadraticList r n) ↔
      ∀ k : Fin (gramQuadraticList r n).length,
        ∀ p : PolynomialSpace r n,
          (gramQuadraticList r n)[k] * p ∈
              gramPriorIdeal r n k.val →
            p ∈ gramPriorIdeal r n k.val := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  apply forall_congr'
  intro k
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  constructor
  · intro h p hp
    apply (mem_ideal_smul_top_iff _ p).mp
    apply h p
    apply (mem_ideal_smul_top_iff _ _).mpr
    simpa [gramPriorIdeal, smul_eq_mul] using hp
  · intro h p hp
    apply (mem_ideal_smul_top_iff _ p).mpr
    apply h p
    apply (mem_ideal_smul_top_iff _ _).mp
    simpa [gramPriorIdeal, smul_eq_mul] using hp

def gramPivot {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) : Fin n :=
  ⟨z.val.1.val + z.val.2.val, by
    have hi := z.val.1.isLt
    have hj := z.val.2.isLt
    omega⟩

@[simp] theorem gramPivot_val {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) :
    (gramPivot hn z).val = z.val.1.val + z.val.2.val := rfl

def gramPivotVariables {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) : Finset (Fin ((r + 1) * n)) :=
  {variableIndex z.val.1 (gramPivot hn z),
    variableIndex z.val.2 (gramPivot hn z)}

theorem gramPivot_pair_eq_of_variable_eq {r n : ℕ}
    (hn : 2 * r < n) (z w : UpperGramPair r)
    (a b : Fin (r + 1))
    (ha : a = z.val.1 ∨ a = z.val.2)
    (hb : b = w.val.1 ∨ b = w.val.2)
    (h : variableIndex a (gramPivot hn z) =
      variableIndex b (gramPivot hn w)) :
    z = w := by
  have hindex := (variableIndex_eq_iff_harmonicLift
    a b (gramPivot hn z) (gramPivot hn w)).mp h
  have hrow := congrArg Fin.val hindex.1
  have hcolumn := congrArg Fin.val hindex.2
  have hz := z.property
  have hw := w.property
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [gramPivot_val] at hcolumn <;> omega
  · apply Fin.ext
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [gramPivot_val] at hcolumn <;> omega

theorem gramPivotVariables_disjoint {r n : ℕ}
    (hn : 2 * r < n) (z w : UpperGramPair r) (hzw : z ≠ w) :
    Disjoint (gramPivotVariables hn z) (gramPivotVariables hn w) := by
  apply Finset.disjoint_left.mpr
  intro a haz haw
  simp only [gramPivotVariables, Finset.mem_insert,
    Finset.mem_singleton] at haz haw
  rcases haz with hza | hza <;> rcases haw with hwa | hwa
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.1 w.val.1 (Or.inl rfl) (Or.inl rfl)
      (hza.symm.trans hwa))
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.1 w.val.2 (Or.inl rfl) (Or.inr rfl)
      (hza.symm.trans hwa))
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.2 w.val.1 (Or.inr rfl) (Or.inl rfl)
      (hza.symm.trans hwa))
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.2 w.val.2 (Or.inr rfl) (Or.inr rfl)
      (hza.symm.trans hwa))

def gramPivotExponent {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) : Fin ((r + 1) * n) →₀ ℕ :=
  Finsupp.single (variableIndex z.val.1 (gramPivot hn z)) 1 +
    Finsupp.single (variableIndex z.val.2 (gramPivot hn z)) 1

def gramSummandExponent {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) :
    Fin ((r + 1) * n) →₀ ℕ :=
  Finsupp.single (variableIndex z.val.1 k) 1 +
    Finsupp.single (variableIndex z.val.2 k) 1

theorem gramSummandExponent_support {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) :
    (gramSummandExponent z k).support =
      {variableIndex z.val.1 k, variableIndex z.val.2 k} := by
  classical
  ext a
  by_cases h₁ : a = variableIndex z.val.1 k <;>
    by_cases h₂ : a = variableIndex z.val.2 k <;>
      simp [gramSummandExponent, Finsupp.mem_support_iff, h₁, h₂]

theorem gramPivotExponent_support {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (gramPivotExponent hn z).support = gramPivotVariables hn z := by
  classical
  simpa [gramPivotExponent, gramPivotVariables,
    gramSummandExponent] using
    gramSummandExponent_support z (gramPivot hn z)

theorem gramPivotExponent_support_disjoint {r n : ℕ}
    (hn : 2 * r < n) (z w : UpperGramPair r) (hzw : z ≠ w) :
    Disjoint (gramPivotExponent hn z).support
      (gramPivotExponent hn w).support := by
  simpa [gramPivotExponent_support] using
    gramPivotVariables_disjoint hn z w hzw

theorem gramSummandExponent_eq_pivot_iff {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) (k : Fin n) :
    gramSummandExponent z k = gramPivotExponent hn z ↔
      k = gramPivot hn z := by
  constructor
  · intro h
    by_contra hk
    have hcoeff := congrArg
      (fun d : Fin ((r + 1) * n) →₀ ℕ =>
        d (variableIndex z.val.1 (gramPivot hn z))) h
    by_cases hz : z.val.2 = z.val.1
    · simp [gramSummandExponent, gramPivotExponent,
        variableIndex_eq_iff_harmonicLift,
        hk, Ne.symm hk, hz] at hcoeff
    · simp [gramSummandExponent, gramPivotExponent,
        variableIndex_eq_iff_harmonicLift,
        hk, Ne.symm hk, hz] at hcoeff
  · rintro rfl
    rfl

theorem coeff_gramPairPolynomial_pivot {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    AddMonoidAlgebra.coeff (gramPairPolynomial n z) (gramPivotExponent hn z) = 1 := by
  classical
  unfold gramPairPolynomial rowPairingPolynomial
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (gramPivot hn z)]
  · simp [MvPolynomial.X, MvPolynomial.monomial_mul,
      MvPolynomial.coeff_monomial,
      gramPivotExponent, gramSummandExponent]
  · intro k _ hk
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul,
      MvPolynomial.coeff_monomial, ite_eq_right_iff, one_ne_zero,
      imp_false]
    simpa [gramSummandExponent, gramPivotExponent] using
      (show gramSummandExponent z k ≠ gramPivotExponent hn z from
        fun h => hk ((gramSummandExponent_eq_pivot_iff hn z k).mp h))
  · simp

def gramVariableWeight (r n : ℕ)
    (i : Fin (r + 1)) (k : Fin n) : ℤ :=
  ((n + 2 * r : ℕ) : ℤ) ^ 2 -
    ((k.val : ℤ) - 2 * (i.val : ℤ)) ^ 2

def gramSummandWeight {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) : ℤ :=
  gramVariableWeight r n z.val.1 k +
    gramVariableWeight r n z.val.2 k

theorem gramPivot_weight_sub {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) (k : Fin n) :
    gramSummandWeight z (gramPivot hn z) - gramSummandWeight z k =
      2 * ((k.val : ℤ) -
        ((z.val.1.val : ℤ) + (z.val.2.val : ℤ))) ^ 2 := by
  unfold gramSummandWeight gramVariableWeight
  simp only [gramPivot_val, Nat.cast_add]
  ring

theorem gramPivot_unique_max_weight {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r)
    (k : Fin n) (hk : k ≠ gramPivot hn z) :
    gramSummandWeight z k < gramSummandWeight z (gramPivot hn z) := by
  have hne : (k.val : ℤ) ≠
      ((z.val.1.val : ℤ) + (z.val.2.val : ℤ)) := by
    intro h
    apply hk
    apply Fin.ext
    exact_mod_cast h
  have hpositive :
      0 < 2 * ((k.val : ℤ) -
        ((z.val.1.val : ℤ) + (z.val.2.val : ℤ))) ^ 2 := by
    positivity
  linarith [gramPivot_weight_sub hn z k]

end ArbitraryRankMixedTraceRegularity

end

noncomputable section

set_option autoImplicit false

open Finsupp
open scoped MonomialOrder

def YoungWeightedLex {σ : Type*} (_w : σ → ℕ) := σ →₀ ℕ

def toYoungWeightedLex {σ : Type*} (w : σ → ℕ) :
    (σ →₀ ℕ) ≃ YoungWeightedLex w := Equiv.refl _

def ofYoungWeightedLex {σ : Type*} (w : σ → ℕ) :
    YoungWeightedLex w ≃ (σ →₀ ℕ) := Equiv.refl _

namespace YoungWeightedLex

variable {σ : Type*} (w : σ → ℕ)

noncomputable instance : AddCommMonoid (YoungWeightedLex w) :=
  (ofYoungWeightedLex w).addCommMonoid

@[simp] theorem toYoungWeightedLex_add (a b : σ →₀ ℕ) :
    toYoungWeightedLex w (a + b) =
      toYoungWeightedLex w a + toYoungWeightedLex w b := rfl

@[simp] theorem ofYoungWeightedLex_add (a b : YoungWeightedLex w) :
    ofYoungWeightedLex w (a + b) =
      ofYoungWeightedLex w a + ofYoungWeightedLex w b := rfl

section LinearOrder

variable [LinearOrder σ]

private def key_metriccodes2_a7f44027 (a : YoungWeightedLex w) : Lex (ℕ × Lex (σ →₀ ℕ)) :=
  toLex ((Finsupp.weight w) (ofYoungWeightedLex w a),
    toLex (ofYoungWeightedLex w a))

private theorem key_injective_metriccodes2_a7f44027 : Function.Injective (key_metriccodes2_a7f44027 w) := by
  intro a b hab
  have h := congrArg (fun z : Lex (ℕ × Lex (σ →₀ ℕ)) =>
    (ofLex z).2) hab
  exact (ofYoungWeightedLex w).injective
    ((toLex (α := σ →₀ ℕ)).injective h)

noncomputable instance : LinearOrder (YoungWeightedLex w) :=
  LinearOrder.lift' (key_metriccodes2_a7f44027 w) (key_injective_metriccodes2_a7f44027 w)

theorem lt_iff {a b : YoungWeightedLex w} :
    a < b ↔
      (Finsupp.weight w) (ofYoungWeightedLex w a) <
          (Finsupp.weight w) (ofYoungWeightedLex w b) ∨
        (Finsupp.weight w) (ofYoungWeightedLex w a) =
            (Finsupp.weight w) (ofYoungWeightedLex w b) ∧
          toLex (ofYoungWeightedLex w a) <
            toLex (ofYoungWeightedLex w b) := by
  change key_metriccodes2_a7f44027 w a < key_metriccodes2_a7f44027 w b ↔ _
  exact Prod.Lex.toLex_lt_toLex

theorem le_iff {a b : YoungWeightedLex w} :
    a ≤ b ↔
      (Finsupp.weight w) (ofYoungWeightedLex w a) <
          (Finsupp.weight w) (ofYoungWeightedLex w b) ∨
        (Finsupp.weight w) (ofYoungWeightedLex w a) =
            (Finsupp.weight w) (ofYoungWeightedLex w b) ∧
          toLex (ofYoungWeightedLex w a) ≤
            toLex (ofYoungWeightedLex w b) := by
  change key_metriccodes2_a7f44027 w a ≤ key_metriccodes2_a7f44027 w b ↔ _
  exact Prod.Lex.toLex_le_toLex

instance : IsOrderedCancelAddMonoid (YoungWeightedLex w) where
  le_of_add_le_add_left a b c h := by
    rw [le_iff] at h ⊢
    simpa only [ofYoungWeightedLex_add, map_add, add_lt_add_iff_left,
      add_right_inj, toLex_add, add_le_add_iff_left] using h
  add_le_add_left a b h c := by
    rw [le_iff] at h ⊢
    simpa [ofYoungWeightedLex_add, map_add] using h

variable [WellFoundedGT σ]

instance : WellFoundedLT (YoungWeightedLex w) := by
    have hlex : WellFounded (Finsupp.Lex (α := σ) (· < ·) (· < ·)) :=
      Finsupp.Lex.wellFounded' (fun _ => Nat.not_lt_zero _)
        wellFounded_lt wellFounded_gt
    have hprod := WellFounded.prod_lex
      (show WellFounded ((· < ·) : ℕ → ℕ → Prop) from wellFounded_lt) hlex
    exact hprod.onFun

end LinearOrder

end YoungWeightedLex

def weightedMonomialOrder {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (w : σ → ℕ) : MonomialOrder σ where
  syn := YoungWeightedLex w
  toSyn :=
    { toEquiv := toYoungWeightedLex w
      map_add' := YoungWeightedLex.toYoungWeightedLex_add w }
  toSyn_monotone := by
    intro a b hab
    rw [YoungWeightedLex.le_iff]
    by_cases hweight : (Finsupp.weight w) a < (Finsupp.weight w) b
    · exact Or.inl hweight
    · right
      constructor
      · apply le_antisymm _ (Nat.le_of_not_gt hweight)
        rw [← add_tsub_cancel_of_le hab, map_add]
        exact Nat.le_add_right _ _
      · exact Finsupp.toLex_monotone hab

theorem weightedMonomialOrder_lt_iff
    {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (w : σ → ℕ) (a b : σ →₀ ℕ) :
    a ≺[weightedMonomialOrder w] b ↔
      (Finsupp.weight w) a < (Finsupp.weight w) b ∨
        (Finsupp.weight w) a = (Finsupp.weight w) b ∧ toLex a < toLex b :=
  YoungWeightedLex.lt_iff w

theorem weightedMonomialOrder_lt_of_weight_lt
    {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {w : σ → ℕ} {a b : σ →₀ ℕ}
    (h : (Finsupp.weight w) a < (Finsupp.weight w) b) :
    a ≺[weightedMonomialOrder w] b :=
  (weightedMonomialOrder_lt_iff w a b).2 (Or.inl h)

namespace ArbitraryRankMixedTraceRegularity

theorem gramVariableWeight_nonneg {r n : ℕ}
    (i : Fin (r + 1)) (k : Fin n) :
    0 ≤ gramVariableWeight r n i k := by
  have hi : i.val ≤ r := by omega
  have hk : k.val < n := k.isLt
  have hlow : -((n + 2 * r : ℕ) : ℤ) ≤
      (k.val : ℤ) - 2 * (i.val : ℤ) := by
    push_cast
    omega
  have hupp : (k.val : ℤ) - 2 * (i.val : ℤ) ≤
      ((n + 2 * r : ℕ) : ℤ) := by
    push_cast
    omega
  unfold gramVariableWeight
  nlinarith [mul_nonneg (sub_nonneg.mpr hupp)
    (show 0 ≤ ((n + 2 * r : ℕ) : ℤ) +
      ((k.val : ℤ) - 2 * (i.val : ℤ)) by linarith)]

def gramVariableNatWeight (r n : ℕ)
    (a : Fin ((r + 1) * n)) : ℕ :=
  let z := (finProdFinEquiv (m := r + 1) (n := n)).symm a
  (gramVariableWeight r n z.1 z.2).toNat

@[simp] theorem gramVariableNatWeight_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (k : Fin n) :
    gramVariableNatWeight r n (variableIndex i k) =
      (gramVariableWeight r n i k).toNat := by
  simp [gramVariableNatWeight, variableIndex]

theorem gramSummandExponent_natWeight {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) :
    (Finsupp.weight (gramVariableNatWeight r n))
        (gramSummandExponent z k) =
      (gramSummandWeight z k).toNat := by
  rw [gramSummandExponent, map_add, Finsupp.weight_single,
    Finsupp.weight_single]
  simp only [one_smul, gramVariableNatWeight_variableIndex]
  exact (Int.toNat_add (gramVariableWeight_nonneg z.val.1 k)
    (gramVariableWeight_nonneg z.val.2 k)).symm

theorem gramPivot_unique_max_natWeight {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r)
    (k : Fin n) (hk : k ≠ gramPivot hn z) :
    (Finsupp.weight (gramVariableNatWeight r n))
        (gramSummandExponent z k) <
      (Finsupp.weight (gramVariableNatWeight r n))
        (gramPivotExponent hn z) := by
  change (Finsupp.weight (gramVariableNatWeight r n))
      (gramSummandExponent z k) <
    (Finsupp.weight (gramVariableNatWeight r n))
      (gramSummandExponent z (gramPivot hn z))
  rw [gramSummandExponent_natWeight, gramSummandExponent_natWeight]
  have h := gramPivot_unique_max_weight hn z k hk
  have hk_nonneg : 0 ≤ gramSummandWeight z k :=
    add_nonneg (gramVariableWeight_nonneg z.val.1 k)
      (gramVariableWeight_nonneg z.val.2 k)
  have hp_nonneg : 0 ≤ gramSummandWeight z (gramPivot hn z) :=
    add_nonneg (gramVariableWeight_nonneg z.val.1 (gramPivot hn z))
      (gramVariableWeight_nonneg z.val.2 (gramPivot hn z))
  exact_mod_cast (show
    ((gramSummandWeight z k).toNat : ℤ) <
      ((gramSummandWeight z (gramPivot hn z)).toNat : ℤ) by
        simpa [Int.toNat_of_nonneg hk_nonneg,
          Int.toNat_of_nonneg hp_nonneg] using h)

theorem gramPairPolynomial_support_exponent {r n : ℕ}
    (z : UpperGramPair r)
    {d : Fin ((r + 1) * n) →₀ ℕ}
    (hd : d ∈ (gramPairPolynomial n z).support) :
    ∃ k : Fin n, d = gramSummandExponent z k := by
  classical
  unfold gramPairPolynomial rowPairingPolynomial at hd
  have hsum := MvPolynomial.support_sum hd
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hsum
  refine ⟨k, ?_⟩
  symm
  simpa [MvPolynomial.X, MvPolynomial.monomial_mul,
    gramSummandExponent] using hk

theorem gramPairPolynomial_weighted_degree {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).degree
      (gramPairPolynomial n z) = gramPivotExponent hn z := by
  let m := weightedMonomialOrder (gramVariableNatWeight r n)
  apply m.toSyn.injective
  apply le_antisymm
  · apply MonomialOrder.degree_le_iff.mpr
    intro d hd
    obtain ⟨k, rfl⟩ := gramPairPolynomial_support_exponent z hd
    by_cases hk : k = gramPivot hn z
    · subst k
      exact le_rfl
    · exact le_of_lt (weightedMonomialOrder_lt_of_weight_lt
        (gramPivot_unique_max_natWeight hn z k hk))
  · apply MonomialOrder.le_degree
    rw [MvPolynomial.mem_support_iff,
      coeff_gramPairPolynomial_pivot hn z]
    exact one_ne_zero

theorem gramPairPolynomial_weighted_leadingCoeff {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).leadingCoeff
      (gramPairPolynomial n z) = 1 := by
  rw [MonomialOrder.leadingCoeff,
    gramPairPolynomial_weighted_degree hn z]
  exact coeff_gramPairPolynomial_pivot hn z

theorem gramPairPolynomial_weighted_monic {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).Monic
      (gramPairPolynomial n z) :=
  gramPairPolynomial_weighted_leadingCoeff hn z

theorem gramPairPolynomial_weighted_degree_support_disjoint
    {r n : ℕ} (hn : 2 * r < n)
    (z w : UpperGramPair r) (hzw : z ≠ w) :
    Disjoint
      ((weightedMonomialOrder (gramVariableNatWeight r n)).degree
        (gramPairPolynomial n z)).support
      ((weightedMonomialOrder (gramVariableNatWeight r n)).degree
        (gramPairPolynomial n w)).support := by
  rw [gramPairPolynomial_weighted_degree hn z,
    gramPairPolynomial_weighted_degree hn w]
  exact gramPivotExponent_support_disjoint hn z w hzw

end ArbitraryRankMixedTraceRegularity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators MonomialOrder

theorem finsupp_sup_eq_add_of_disjoint_support
    {σ : Type*} (a b : σ →₀ ℕ)
    (h : Disjoint a.support b.support) :
    a ⊔ b = a + b := by
  ext i
  by_cases ha : a i = 0
  · simp [ha]
  · have hb : b i = 0 := by
      by_contra hb
      exact (Finset.disjoint_left.mp h)
        (Finsupp.mem_support_iff.mpr ha)
        (Finsupp.mem_support_iff.mpr hb)
    simp [hb]

theorem coprime_sPolynomial_eq
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hf : m.Monic f) (hg : m.Monic g)
    (h : Disjoint (m.degree f).support (m.degree g).support) :
    m.sPolynomial f g =
      (m.leadingTerm g - g) * f +
        (f - m.leadingTerm f) * g := by
  rw [m.sPolynomial_def,
    finsupp_sup_eq_add_of_disjoint_support _ _ h,
    hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one]
  have hsub₁ : m.degree f + m.degree g - m.degree f = m.degree g := by
    ext i
    simp
  have hsub₂ : m.degree f + m.degree g - m.degree g = m.degree f := by
    ext i
    simp
  rw [hsub₁, hsub₂]
  simp only [MonomialOrder.leadingTerm,
    hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one]
  ring

theorem coprime_sPolynomial_left_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hf : m.Monic f)
    (hterm : (m.leadingTerm g - g) * f ≠ 0) :
    m.degree ((m.leadingTerm g - g) * f) ≺[m]
      m.degree f + m.degree g := by
  have htail : g - m.leadingTerm g ≠ 0 := by
    intro hzero
    apply hterm
    rw [← neg_sub, hzero, neg_zero, zero_mul]
  have htail' : m.leadingTerm g - g ≠ 0 := by
    intro hzero
    apply htail
    rw [← neg_sub, hzero, neg_zero]
  have hdegree : m.degree g ≠ 0 :=
    m.degree_ne_zero_of_sub_leadingTerm_ne_zero htail
  have hlt := m.degree_sub_leadingTerm_lt_degree hdegree
  rw [m.degree_mul htail' hf.ne_zero,
    show m.leadingTerm g - g = -(g - m.leadingTerm g) by ring,
    m.degree_neg, map_add, map_add]
  simpa [add_comm] using add_lt_add_right hlt (m.toSyn (m.degree f))

theorem coprime_sPolynomial_right_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hg : m.Monic g)
    (hterm : (f - m.leadingTerm f) * g ≠ 0) :
    m.degree ((f - m.leadingTerm f) * g) ≺[m]
      m.degree f + m.degree g := by
  have htail : f - m.leadingTerm f ≠ 0 := by
    intro hzero
    exact hterm (by rw [hzero, zero_mul])
  have hdegree : m.degree f ≠ 0 :=
    m.degree_ne_zero_of_sub_leadingTerm_ne_zero htail
  have hlt := m.degree_sub_leadingTerm_lt_degree hdegree
  rw [m.degree_mul htail hg.ne_zero, map_add, map_add]
  simpa [add_comm] using
    add_lt_add_right hlt (m.toSyn (m.degree g))

theorem coprime_sPolynomial_monomial_left_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hf : m.Monic f)
    (c : σ →₀ ℕ) (a : K)
    (hterm :
      MvPolynomial.monomial c a *
        ((m.leadingTerm g - g) * f) ≠ 0) :
    m.degree
        (MvPolynomial.monomial c a *
          ((m.leadingTerm g - g) * f)) ≺[m]
      c + m.degree f + m.degree g := by
  classical
  have hmono : MvPolynomial.monomial c a ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, zero_mul])
  have hproduct : (m.leadingTerm g - g) * f ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, mul_zero])
  have ha : a ≠ 0 := by
    intro hz
    exact hmono (by simp [hz])
  have hlt := coprime_sPolynomial_left_product_lt m f g hf hproduct
  rw [m.degree_mul hmono hproduct, m.degree_monomial, if_neg ha,
    map_add, map_add, map_add]
  simpa [map_add, add_comm, add_left_comm, add_assoc] using
    add_lt_add_left hlt (m.toSyn c)

theorem coprime_sPolynomial_monomial_right_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hg : m.Monic g)
    (c : σ →₀ ℕ) (a : K)
    (hterm :
      MvPolynomial.monomial c a *
        ((f - m.leadingTerm f) * g) ≠ 0) :
    m.degree
        (MvPolynomial.monomial c a *
          ((f - m.leadingTerm f) * g)) ≺[m]
      c + m.degree f + m.degree g := by
  classical
  have hmono : MvPolynomial.monomial c a ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, zero_mul])
  have hproduct : (f - m.leadingTerm f) * g ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, mul_zero])
  have ha : a ≠ 0 := by
    intro hz
    exact hmono (by simp [hz])
  have hlt := coprime_sPolynomial_right_product_lt m f g hg hproduct
  rw [m.degree_mul hmono hproduct, m.degree_monomial, if_neg ha,
    map_add, map_add, map_add]
  simpa [map_add, add_comm, add_left_comm, add_assoc] using
    add_lt_add_left hlt (m.toSyn c)

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators MonomialOrder

namespace HigherYoungCoprimeLeadingBuchberger

open MvPolynomial
open MetricCodes.Spherical.HigherHarmonicYoung

theorem mem_ofList_iff_exists_linearCombination
    {σ K : Type*} [Field K]
    (fs : List (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    p ∈ Ideal.ofList fs ↔
      ∃ g : {f : MvPolynomial σ K // f ∈ fs} →₀ MvPolynomial σ K,
        Finsupp.linearCombination (MvPolynomial σ K)
          (fun f : {f : MvPolynomial σ K // f ∈ fs} =>
            (f : MvPolynomial σ K)) g = p := by
  change p ∈ Ideal.span {f : MvPolynomial σ K | f ∈ fs} ↔ _
  have hrange :
      Set.range
          (fun f : {f : MvPolynomial σ K // f ∈ fs} =>
            (f : MvPolynomial σ K)) =
        {f : MvPolynomial σ K | f ∈ fs} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact g.property
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
  rw [← hrange, Finsupp.mem_ideal_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hg
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hg

def representationDegree {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) : m.syn :=
  g.support.sup fun i => m.toSyn (m.degree (b i * g i))

theorem degree_mul_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) (hi : g i ≠ 0) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  exact Finset.le_sup (f := fun j => m.toSyn (m.degree (b j * g j)))
    (Finsupp.mem_support_iff.mpr hi)

theorem degree_mul_le_representationDegree_all
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  classical
  by_cases hi : g i = 0
  · simp [hi]
  · exact degree_mul_le_representationDegree m b g i hi

theorem exists_minimalRepresentation
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p) :
    ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p ∧
      ∀ h : ι →₀ MvPolynomial σ K,
        Finsupp.linearCombination (MvPolynomial σ K) b h = p →
          representationDegree m b g ≤ representationDegree m b h := by
  obtain ⟨g, hg⟩ := exists_minimalFor_of_wellFoundedLT
    (fun g : ι →₀ MvPolynomial σ K =>
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (representationDegree m b) hrep
  exact ⟨g, hg.prop, fun h hh => hg.le hh⟩

theorem degree_linearCombination_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) :
    m.toSyn
      (m.degree (Finsupp.linearCombination (MvPolynomial σ K) b g)) ≤
        representationDegree m b g := by
  classical
  simpa [representationDegree, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul, mul_comm] using
      (m.degree_sum_le (s := g.support) (f := fun i => b i * g i))

theorem representationDegree_add_le
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g h : ι →₀ MvPolynomial σ K) :
    representationDegree m b (g + h) ≤
      representationDegree m b g ⊔ representationDegree m b h := by
  classical
  unfold representationDegree
  apply Finset.sup_le
  intro i _
  rw [Finsupp.add_apply, mul_add]
  exact le_trans m.degree_add_le
    (sup_le_sup (degree_mul_le_representationDegree_all m b g i)
      (degree_mul_le_representationDegree_all m b h i))

theorem representationDegree_lt_of_forall
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ i : ι, g i ≠ 0 →
      m.toSyn (m.degree (b i * g i)) < d) :
    representationDegree m b g < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  exact hterm i (Finsupp.mem_support_iff.mp hi)

theorem representationDegree_sum_lt
    {σ K ι α : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α)
    (g : α → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, representationDegree m b (g a) < d) :
    representationDegree m b (∑ a ∈ s, g a) < d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [representationDegree] using hd
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt
        (representationDegree_add_le m b (g a) (∑ j ∈ s, g j))
        ((max_lt_iff).mpr
          ⟨hterm a (Finset.mem_insert_self _ _),
            ih (fun j hj => hterm j (Finset.mem_insert_of_mem hj))⟩)

theorem representationDegree_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b (∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply representationDegree_sum_lt m b s _ d hd
  intro a ha
  exact representationDegree_sum_lt m b t _ d hd (hterm a ha)

theorem representationDegree_add_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (r : ι →₀ MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hr : representationDegree m b r < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b
      (r + ∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply lt_of_le_of_lt
    (representationDegree_add_le m b r (∑ a ∈ s, ∑ a' ∈ t, g a a'))
  exact (max_lt_iff).mpr
    ⟨hr, representationDegree_sum_sum_lt m b s t g d hd hterm⟩

theorem representationDegree_single_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (i : ι) (x : MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hx : b i * x = 0 ∨ m.toSyn (m.degree (b i * x)) < d) :
    representationDegree m b (Finsupp.single i x) < d := by
  classical
  apply representationDegree_lt_of_forall m b _ d hd
  intro j hj
  have hji : j = i := by
    by_contra hne
    exact hj (Finsupp.single_eq_of_ne hne)
  subst j
  rcases hx with hzero | hlt
  · simpa [hzero] using hd
  · simpa using hlt

theorem representationDegree_pair_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (i j : ι) (x y : MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hx : b i * x = 0 ∨ m.toSyn (m.degree (b i * x)) < d)
    (hy : b j * y = 0 ∨ m.toSyn (m.degree (b j * y)) < d) :
    representationDegree m b
      (Finsupp.single i x + Finsupp.single j y) < d := by
  exact lt_of_le_of_lt (representationDegree_add_le m b _ _)
    ((max_lt_iff).mpr
      ⟨representationDegree_single_lt m b i x d hd hx,
       representationDegree_single_lt m b j y d hd hy⟩)

theorem exists_topRepresentationIndex
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hg : g ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  classical
  have hsupport : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
  obtain ⟨i, hi, hmax⟩ :=
    Finset.sup_mem_of_nonempty
      (f := fun j => m.toSyn (m.degree (b j * g j))) hsupport
  exact ⟨i, Finsupp.mem_support_iff.mp hi, hmax⟩

theorem exists_topRepresentationIndex_of_ne_zero
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hp : p ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  apply exists_topRepresentationIndex m b g
  intro hg
  subst g
  exact hp (by simpa using hrep.symm)

theorem exists_degree_le_of_representationImprovement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ≠ 0)
    (p : MvPolynomial σ K)
    (hp : p ≠ 0)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (himprove : ∀ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p →
      m.toSyn (m.degree p) < representationDegree m b g →
        ∃ h : ι →₀ MvPolynomial σ K,
          Finsupp.linearCombination (MvPolynomial σ K) b h = p ∧
          representationDegree m b h < representationDegree m b g) :
    ∃ i : ι, m.degree (b i) ≤ m.degree p := by
  obtain ⟨g, hg, hminimal⟩ := exists_minimalRepresentation m b p hrep
  have hbound : m.toSyn (m.degree p) ≤ representationDegree m b g := by
    simpa [hg] using degree_linearCombination_le_representationDegree m b g
  have hnot : ¬ m.toSyn (m.degree p) < representationDegree m b g := by
    intro hlt
    obtain ⟨h, hh, hstrict⟩ := himprove g hg hlt
    exact (not_lt_of_ge (hminimal h hh)) hstrict
  have hdegree : m.toSyn (m.degree p) = representationDegree m b g :=
    le_antisymm hbound (le_of_not_gt hnot)
  obtain ⟨i, hi, htop⟩ :=
    exists_topRepresentationIndex_of_ne_zero m b p g hg hp
  refine ⟨i, ?_⟩
  have heq : m.degree (b i * g i) = m.degree p :=
    m.toSyn.injective (htop.trans hdegree.symm)
  rw [m.degree_mul (hb i) hi] at heq
  rw [← heq]
  exact self_le_add_right _ _

theorem top_leading_multiple_sPolynomial_decomposition
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (B : Finset ι)
    (b q : ι → MvPolynomial σ K)
    (d : m.syn)
    (hd : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (q i) * b i)) = d ∨
        m.leadingTerm (q i) * b i = 0)
    (hsum : m.toSyn
      (m.degree (∑ i ∈ B, m.leadingTerm (q i) * b i)) < d) :
    ∃ c : ι → ι → K,
      (∑ i ∈ B, m.leadingTerm (q i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (MvPolynomial.monomial
            (m.degree (q i * b i) ⊔ m.degree (q j * b j) -
              m.degree (b i) ⊔ m.degree (b j))
            (m.leadingCoeff (q i) * m.leadingCoeff (q j)) *
            m.sPolynomial (b i) (b j)) := by
  obtain ⟨c, hc⟩ := m.sPolynomial_decomposition'
    (fun i => m.leadingTerm (q i) * b i) hd hsum
  refine ⟨c, ?_⟩
  simpa only [m.sPolynomial_leadingTerm_mul'] using hc

theorem top_leadingTerm_sum_degree_lt
    {σ K ι : Type*} [Field K] [DecidableEq σ]
    (m : MonomialOrder σ)
    (b g : ι → MvPolynomial σ K)
    (s : Finset ι) (D : σ →₀ ℕ)
    (hbound : ∀ i ∈ s,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D)
    (htotal : m.toSyn
      (m.degree (∑ i ∈ s, b i * g i)) < m.toSyn D) :
    m.toSyn (m.degree
      (∑ i ∈ s.filter
        (fun i => m.degree (b i * g i) = D),
        m.leadingTerm (g i) * b i)) < m.toSyn D := by
  classical
  let T : Finset ι := s.filter
    (fun i => m.degree (b i * g i) = D)
  let q : MvPolynomial σ K :=
    ∑ i ∈ T, m.leadingTerm (g i) * b i
  have hdegree : m.toSyn (m.degree q) ≤ m.toSyn D := by
    calc
      m.toSyn (m.degree q) ≤
          T.sup (fun i =>
            m.toSyn (m.degree (m.leadingTerm (g i) * b i))) :=
        m.degree_sum_le
      _ ≤ m.toSyn D := by
        apply Finset.sup_le
        intro i hi
        have hitop := (Finset.mem_filter.mp hi).2
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
  have hcoeff : q.coeff D =
      (∑ i ∈ s, b i * g i).coeff D := by
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    dsimp [q, T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hitop : m.degree (b i * g i) = D
    · simp only [hitop, ↓reduceIte]
      have hlead :
          m.degree (m.leadingTerm (g i) * b i) = D := by
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
      calc
        (m.leadingTerm (g i) * b i).coeff D =
            m.leadingCoeff (m.leadingTerm (g i) * b i) := by
              rw [MonomialOrder.leadingCoeff, hlead]
        _ = m.leadingCoeff (b i * g i) := by
              simp [m.leadingCoeff_mul, mul_comm]
        _ = (b i * g i).coeff D := by
              rw [MonomialOrder.leadingCoeff, hitop]
    · simp only [hitop, ↓reduceIte]
      have hlt : m.toSyn (m.degree (b i * g i)) < m.toSyn D :=
        lt_of_le_of_ne (hbound i hi) (by
          intro h
          exact hitop (m.toSyn.injective h))
      exact (m.coeff_eq_zero_of_lt hlt).symm
  have hcoeffzero : q.coeff D = 0 := by
    rw [hcoeff]
    exact m.coeff_eq_zero_of_lt htotal
  have hD : D ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at htotal
    exact (not_lt_bot htotal)
  apply lt_of_le_of_ne hdegree
  intro heq
  have hdeg : m.degree q = D := m.toSyn.injective heq
  have hq : q ≠ 0 := by
    intro hzero
    apply hD
    simpa [hzero] using hdeg.symm
  exact (m.coeff_degree_ne_zero_iff.mpr hq)
    (by simpa [hdeg] using hcoeffzero)

theorem linearCombination_top_reassembly
    {R ι : Type*} [CommRing R]
    (b : ι → R) (g : ι →₀ R) (B : Finset ι)
    (u : ι → R) (v w : ι → ι → R)
    (hreplace :
      (∑ i ∈ B, u i * b i) =
        ∑ i ∈ B, ∑ j ∈ B, (v i j * b i + w i j * b j)) :
    Finsupp.linearCombination R b
        (g - ∑ i ∈ B, Finsupp.single i (u i) +
          ∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i (v i j) + Finsupp.single j (w i j))) =
      Finsupp.linearCombination R b g := by
  classical
  have hremove :
      Finsupp.linearCombination R b
          (∑ i ∈ B, Finsupp.single i (u i)) =
        ∑ i ∈ B, u i * b i := by
    simp [Finsupp.linearCombination_single, smul_eq_mul]
  have hrestore :
      Finsupp.linearCombination R b
          (∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i (v i j) + Finsupp.single j (w i j))) =
        ∑ i ∈ B, ∑ j ∈ B, (v i j * b i + w i j * b j) := by
    simp [Finsupp.linearCombination_single, smul_eq_mul]
  rw [map_add, map_sub, hremove, hrestore, hreplace]
  ring

theorem linearCombination_buchberger_reassembly
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (B : Finset ι)
    (c : ι → ι → K)
    (P : ι → ι → MvPolynomial σ K)
    (hreplace :
      (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j))) :
    Finsupp.linearCombination (MvPolynomial σ K) b
        (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i)) +
          ∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i
              (c i j • (P i j * (m.leadingTerm (b j) - b j))) +
             Finsupp.single j
              (c i j • (P i j * (b i - m.leadingTerm (b i)))))) =
      Finsupp.linearCombination (MvPolynomial σ K) b g := by
  apply linearCombination_top_reassembly b g B
    (fun i => m.leadingTerm (g i))
    (fun i j => c i j • (P i j * (m.leadingTerm (b j) - b j)))
    (fun i j => c i j • (P i j * (b i - m.leadingTerm (b i))))
  calc
    (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j)) := hreplace
    _ = ∑ i ∈ B, ∑ j ∈ B,
          ((c i j • (P i j * (m.leadingTerm (b j) - b j))) * b i +
            (c i j • (P i j * (b i - m.leadingTerm (b i)))) * b j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [Algebra.smul_def]
      ring

theorem representationDegree_strip_top_leading_terms_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (B : Finset ι)
    (d : m.syn)
    (hd : (⊥ : m.syn) < d)
    (hb : ∀ i : ι, b i ≠ 0)
    (hbound : ∀ i : ι,
      m.toSyn (m.degree (b i * g i)) ≤ d)
    (hB : ∀ i : ι,
      i ∈ B ↔ g i ≠ 0 ∧ m.toSyn (m.degree (b i * g i)) = d) :
    representationDegree m b
      (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  have hcoefficient :
      (g - ∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i ≠ 0 :=
    Finsupp.mem_support_iff.mp hi
  have hslice :
      (∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i =
        if i ∈ B then m.leadingTerm (g i) else 0 := by
    simp [Finsupp.single_apply]
  rw [Finsupp.sub_apply, hslice] at hcoefficient ⊢
  by_cases hiB : i ∈ B
  · simp only [if_pos hiB] at hcoefficient ⊢
    obtain ⟨hgi, htop⟩ := (hB i).mp hiB
    have hdegree := m.degree_ne_zero_of_sub_leadingTerm_ne_zero hcoefficient
    have hsmall := m.degree_sub_leadingTerm_lt_degree hdegree
    rw [m.degree_mul (hb i) hcoefficient, map_add]
    calc
      m.toSyn (m.degree (b i)) +
          m.toSyn (m.degree (g i - m.leadingTerm (g i))) <
        m.toSyn (m.degree (b i)) + m.toSyn (m.degree (g i)) :=
          by simpa [add_comm] using
            add_lt_add_right hsmall (m.toSyn (m.degree (b i)))
      _ = d := by
        rw [← map_add, ← m.degree_mul (hb i) hgi]
        exact htop
  · simp only [if_neg hiB, sub_zero] at hcoefficient ⊢
    exact lt_of_le_of_ne (hbound i)
      (fun heq => hiB ((hB i).mpr ⟨hcoefficient, heq⟩))

theorem buchberger_representation_improvement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hmonic : ∀ i : ι, m.Monic (b i))
    (hdisjoint : ∀ i j : ι, i ≠ j →
      Disjoint (m.degree (b i)).support (m.degree (b j)).support)
    (g : ι →₀ MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hbad : m.toSyn (m.degree p) < representationDegree m b g)
    (hresidual :
      representationDegree m b
        (g - ∑ i ∈ g.support.filter
            (fun i => m.toSyn (m.degree (b i * g i)) =
              representationDegree m b g),
          Finsupp.single i (m.leadingTerm (g i))) <
        representationDegree m b g) :
    ∃ g' : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g' = p ∧
        representationDegree m b g' < representationDegree m b g := by
  classical
  let d : m.syn := representationDegree m b g
  let D : σ →₀ ℕ := m.toSyn.symm d
  let B : Finset ι := g.support.filter
    (fun i => m.toSyn (m.degree (b i * g i)) = d)
  have hd : (⊥ : m.syn) < d :=
    lt_of_le_of_lt bot_le hbad
  have hsum : (∑ i ∈ g.support, b i * g i) = p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum,
      smul_eq_mul, mul_comm] using hrep
  have htotal :
      m.toSyn (m.degree (∑ i ∈ g.support, b i * g i)) <
        m.toSyn D := by
    rw [hsum]
    simpa [D] using hbad
  have hbound : ∀ i ∈ g.support,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D := by
    intro i hi
    simpa [D, d] using
      degree_mul_le_representationDegree m b g i
        (Finsupp.mem_support_iff.mp hi)
  have htopcancel :
      m.toSyn (m.degree
        (∑ i ∈ B, m.leadingTerm (g i) * b i)) < d := by
    have hfilter :
        g.support.filter (fun i => m.degree (b i * g i) = D) = B := by
      ext i
      simp only [B, Finset.mem_filter]
      change
        (i ∈ g.support ∧ m.degree (b i * g i) = D) ↔
          (i ∈ g.support ∧ m.toSyn (m.degree (b i * g i)) = d)
      constructor
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        rw [hdegree]
        simp [D]
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        apply m.toSyn.injective
        simpa [D] using hdegree
    simpa [hfilter, D] using
      top_leadingTerm_sum_degree_lt m b (fun i => g i)
        g.support D hbound htotal
  have htop : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (g i) * b i)) = d ∨
        m.leadingTerm (g i) * b i = 0 := by
    intro i hi
    left
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [m.degree_leadingTerm_mul, mul_comm] using hi'
  obtain ⟨c, hc⟩ := top_leading_multiple_sPolynomial_decomposition
    m B b (fun i => g i) d htop htopcancel
  let P : ι → ι → MvPolynomial σ K := fun i j =>
    if i = j then 0 else
      MvPolynomial.monomial
        (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
          m.degree (b i) ⊔ m.degree (b j))
        (m.leadingCoeff (g i) * m.leadingCoeff (g j))
  have hreplace :
      (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j)) := by
    rw [hc]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · subst j
      simp [P]
    · rw [coprime_sPolynomial_eq m (b i) (b j)
        (hmonic i) (hmonic j) (hdisjoint i j hij)]
      simp [P, hij]
  let residual : ι →₀ MvPolynomial σ K :=
    g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))
  let correction : ι → ι → ι →₀ MvPolynomial σ K := fun i j =>
    Finsupp.single i
      (c i j • (P i j * (m.leadingTerm (b j) - b j))) +
    Finsupp.single j
      (c i j • (P i j * (b i - m.leadingTerm (b i))))
  let g' : ι →₀ MvPolynomial σ K :=
    residual + ∑ i ∈ B, ∑ j ∈ B, correction i j
  refine ⟨g', ?_, ?_⟩
  · dsimp [g', residual, correction]
    rw [linearCombination_buchberger_reassembly m b g B c P hreplace,
      hrep]
  · apply representationDegree_add_sum_sum_lt
      m b residual B B correction d hd
    · simpa [residual, B, d] using hresidual
    · intro i hi j hj
      dsimp [correction]
      apply representationDegree_pair_lt m b i j
        (c i j • (P i j * (m.leadingTerm (b j) - b j)))
        (c i j • (P i j * (b i - m.leadingTerm (b i)))) d hd
      · by_cases hzero :
          b i * (c i j • (P i j *
            (m.leadingTerm (b j) - b j))) = 0
        · exact Or.inl hzero
        · right
          by_cases hij : i = j
          · subst j
            simp [P] at hzero
          · have hpi := (Finset.mem_filter.mp hi).2
            have hpj := (Finset.mem_filter.mp hj).2
            have hterm :
                P i j * ((m.leadingTerm (b j) - b j) * b i) ≠ 0 := by
              intro hz
              apply hzero
              rw [Algebra.smul_def]
              calc
                b i * (MvPolynomial.C (c i j) *
                  (P i j * (m.leadingTerm (b j) - b j))) =
                  MvPolynomial.C (c i j) *
                    (P i j * ((m.leadingTerm (b j) - b j) * b i)) := by ring
                _ = 0 := by rw [hz, mul_zero]
            have hlt := coprime_sPolynomial_monomial_left_product_lt
              m (b i) (b j) (hmonic i)
              (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                m.degree (b i) ⊔ m.degree (b j))
              (m.leadingCoeff (g i) * m.leadingCoeff (g j))
              (by simpa [P, hij] using hterm)
            have hsuple :
                m.degree (b i) ⊔ m.degree (b j) ≤
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              apply sup_le_sup
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hi).1))
                    (hmonic i).ne_zero]
                exact self_le_add_left _ _
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hj).1))
                    (hmonic j).ne_zero]
                exact self_le_add_left _ _
            have hsimpl :
                (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                  m.degree (b i) ⊔ m.degree (b j)) +
                    m.degree (b i) + m.degree (b j) =
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              have hbase := finsupp_sup_eq_add_of_disjoint_support
                (m.degree (b i)) (m.degree (b j))
                (hdisjoint i j hij)
              rw [hbase] at hsuple ⊢
              simpa [add_assoc] using tsub_add_cancel_of_le hsuple
            have htopij :
                m.toSyn
                  (m.degree (g i * b i) ⊔ m.degree (g j * b j)) = d := by
              have hi' : m.degree (g i * b i) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpi
              have hj' : m.degree (g j * b j) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpj
              simp [hi', hj', D]
            rw [hsimpl] at hlt
            have hscaled :
                m.toSyn
                  (m.degree
                    (P i j *
                      ((m.leadingTerm (b j) - b j) * b i))) < d := by
              simpa [P, hij, htopij] using hlt
            have hc0 : c i j ≠ 0 := by
              intro hz
              simp [hz] at hzero
            have hrewrite :
                b i * (c i j •
                  (P i j * (m.leadingTerm (b j) - b j))) =
                    MvPolynomial.C (c i j) *
                      (P i j * ((m.leadingTerm (b j) - b j) * b i)) := by
              simp [Algebra.smul_def]
              ring
            rw [hrewrite, m.degree_mul
              (MvPolynomial.C_ne_zero.mpr hc0) hterm,
              m.degree_C, zero_add]
            exact hscaled
      · by_cases hzero :
          b j * (c i j • (P i j *
            (b i - m.leadingTerm (b i)))) = 0
        · exact Or.inl hzero
        · right
          by_cases hij : i = j
          · subst j
            simp [P] at hzero
          · have hpi := (Finset.mem_filter.mp hi).2
            have hpj := (Finset.mem_filter.mp hj).2
            have hterm :
                P i j * ((b i - m.leadingTerm (b i)) * b j) ≠ 0 := by
              intro hz
              apply hzero
              rw [Algebra.smul_def]
              calc
                b j * (MvPolynomial.C (c i j) *
                  (P i j * (b i - m.leadingTerm (b i)))) =
                  MvPolynomial.C (c i j) *
                    (P i j * ((b i - m.leadingTerm (b i)) * b j)) := by ring
                _ = 0 := by rw [hz, mul_zero]
            have hlt := coprime_sPolynomial_monomial_right_product_lt
              m (b i) (b j) (hmonic j)
              (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                m.degree (b i) ⊔ m.degree (b j))
              (m.leadingCoeff (g i) * m.leadingCoeff (g j))
              (by simpa [P, hij] using hterm)
            have hsuple :
                m.degree (b i) ⊔ m.degree (b j) ≤
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              apply sup_le_sup
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hi).1))
                    (hmonic i).ne_zero]
                exact self_le_add_left _ _
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hj).1))
                    (hmonic j).ne_zero]
                exact self_le_add_left _ _
            have hsimpl :
                (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                  m.degree (b i) ⊔ m.degree (b j)) +
                    m.degree (b i) + m.degree (b j) =
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              have hbase := finsupp_sup_eq_add_of_disjoint_support
                (m.degree (b i)) (m.degree (b j))
                (hdisjoint i j hij)
              rw [hbase] at hsuple ⊢
              simpa [add_assoc] using tsub_add_cancel_of_le hsuple
            have htopij :
                m.toSyn
                  (m.degree (g i * b i) ⊔ m.degree (g j * b j)) = d := by
              have hi' : m.degree (g i * b i) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpi
              have hj' : m.degree (g j * b j) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpj
              simp [hi', hj', D]
            rw [hsimpl] at hlt
            have hscaled :
                m.toSyn
                  (m.degree
                    (P i j *
                      ((b i - m.leadingTerm (b i)) * b j))) < d := by
              simpa [P, hij, htopij] using hlt
            have hc0 : c i j ≠ 0 := by
              intro hz
              simp [hz] at hzero
            have hrewrite :
                b j * (c i j •
                  (P i j * (b i - m.leadingTerm (b i)))) =
                    MvPolynomial.C (c i j) *
                      (P i j * ((b i - m.leadingTerm (b i)) * b j)) := by
              simp [Algebra.smul_def]
              ring
            rw [hrewrite, m.degree_mul
              (MvPolynomial.C_ne_zero.mpr hc0) hterm,
              m.degree_C, zero_add]
            exact hscaled

theorem buchberger_representation_improvement_of_monic
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hmonic : ∀ i : ι, m.Monic (b i))
    (hdisjoint : ∀ i j : ι, i ≠ j →
      Disjoint (m.degree (b i)).support (m.degree (b j)).support)
    (g : ι →₀ MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hbad : m.toSyn (m.degree p) < representationDegree m b g) :
    ∃ g' : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g' = p ∧
        representationDegree m b g' < representationDegree m b g := by
  classical
  let d : m.syn := representationDegree m b g
  let B : Finset ι := g.support.filter
    (fun i => m.toSyn (m.degree (b i * g i)) = d)
  have hd : (⊥ : m.syn) < d := lt_of_le_of_lt bot_le hbad
  have hb : ∀ i : ι, b i ≠ 0 := fun i => (hmonic i).ne_zero
  have hbound : ∀ i : ι,
      m.toSyn (m.degree (b i * g i)) ≤ d := by
    intro i
    exact degree_mul_le_representationDegree_all m b g i
  have hB : ∀ i : ι,
      i ∈ B ↔ g i ≠ 0 ∧ m.toSyn (m.degree (b i * g i)) = d := by
    intro i
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
  have hresidual :
      representationDegree m b
        (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) < d :=
    representationDegree_strip_top_leading_terms_lt m b g B d hd hb hbound hB
  exact buchberger_representation_improvement m b hmonic hdisjoint g p hrep hbad
    (by simpa [B, d] using hresidual)

theorem pairwise_coprime_monic_leadingDivisibility
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ f ∈ fs, m.Monic f)
    (hdisjoint : fs.Pairwise
      (fun f g => Disjoint (m.degree f).support (m.degree g).support)) :
    ∀ p : MvPolynomial σ K, p ∈ Ideal.ofList fs → p ≠ 0 →
      ∃ f ∈ fs, m.degree f ≤ m.degree p := by
  classical
  intro p hp hpzero
  let ι := {f : MvPolynomial σ K // f ∈ fs}
  let b : ι → MvPolynomial σ K := fun i => i.val
  have hbmonic : ∀ i : ι, m.Monic (b i) :=
    fun i => hmonic i.val i.property
  have hbzero : ∀ i : ι, b i ≠ 0 := fun i => (hbmonic i).ne_zero
  have hpair : ∀ i j : ι, i ≠ j →
      Disjoint (m.degree (b i)).support (m.degree (b j)).support := by
    intro i j hij
    apply hdisjoint.forall i.property j.property
    intro heq
    exact hij (Subtype.ext heq)
  have hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p :=
    (mem_ofList_iff_exists_linearCombination fs p).mp hp
  obtain ⟨i, hi⟩ := exists_degree_le_of_representationImprovement
    m b hbzero p hpzero hrep
      (fun g hg hbad =>
        buchberger_representation_improvement_of_monic
          m b hbmonic hpair g p hg hbad)
  exact ⟨i.val, i.property, hi⟩

end HigherYoungCoprimeLeadingBuchberger

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators MonomialOrder

namespace HigherYoungCoprimeLeadingRegularSequence

open MvPolynomial

theorem finsupp_le_add_of_disjoint_support
    {σ : Type*} {a b c : σ →₀ ℕ}
    (hdisjoint : Disjoint a.support b.support)
    (hle : a ≤ b + c) : a ≤ c := by
  intro k
  by_cases ha : a k = 0
  · simp [ha]
  · have hb : b k = 0 := by
      by_contra hb
      exact (Finset.disjoint_left.mp hdisjoint)
        (Finsupp.mem_support_iff.mpr ha)
        (Finsupp.mem_support_iff.mpr hb)
    simpa [hb] using hle k

def IsLeadingGroebnerFamily
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (fs : List (MvPolynomial σ K)) : Prop :=
  ∀ p : MvPolynomial σ K, p ∈ Ideal.ofList fs → p ≠ 0 →
    ∃ f ∈ fs, m.degree f ≤ m.degree p

theorem linearCombination_mem_ofList
    {σ K ι : Type*} [Field K]
    (fs : List (MvPolynomial σ K))
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ∈ fs)
    (g : ι →₀ MvPolynomial σ K) :
    Finsupp.linearCombination (MvPolynomial σ K) b g ∈
      Ideal.ofList fs := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply (Ideal.ofList fs).sum_mem
  intro i _
  exact (Ideal.ofList fs).mul_mem_left (g i)
    (Ideal.subset_span (hb i))

theorem mem_of_mul_mem_of_disjoint_leading
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ g ∈ fs, m.Monic g)
    (hgroebner : IsLeadingGroebnerFamily m fs)
    (f : MvPolynomial σ K) (hf : m.Monic f)
    (hdisjoint : ∀ g ∈ fs,
      Disjoint (m.degree g).support (m.degree f).support)
    (p : MvPolynomial σ K)
    (hp : f * p ∈ Ideal.ofList fs) :
    p ∈ Ideal.ofList fs := by
  classical
  let B := {g : MvPolynomial σ K // g ∈ fs}
  have hunit : ∀ g : B, IsUnit (m.leadingCoeff g.val) := by
    intro g
    rw [(hmonic g.val g.property).leadingCoeff_eq_one]
    exact isUnit_one
  obtain ⟨a, r, hdecomposition, _, hremainder⟩ :=
    m.div (b := fun g : B => g.val) hunit p
  have hcombination :
      Finsupp.linearCombination (MvPolynomial σ K)
        (fun g : B => g.val) a ∈ Ideal.ofList fs :=
    linearCombination_mem_ofList fs (fun g : B => g.val)
      (fun g => g.property) a
  have hproduct : f * r ∈ Ideal.ofList fs := by
    have hsub := (Ideal.ofList fs).sub_mem hp
      ((Ideal.ofList fs).mul_mem_left f hcombination)
    simpa [hdecomposition, mul_add] using hsub
  by_cases hr : r = 0
  · simpa [hdecomposition, hr] using hcombination
  · have hfzero : f ≠ 0 := hf.ne_zero
    have hfrzero : f * r ≠ 0 := mul_ne_zero hfzero hr
    obtain ⟨g, hg, hdegree⟩ := hgroebner (f * r) hproduct hfrzero
    have hdividesRemainder : m.degree g ≤ m.degree r := by
      apply finsupp_le_add_of_disjoint_support (hdisjoint g hg)
      rwa [m.degree_mul hfzero hr] at hdegree
    exact (hremainder (m.degree r) (m.degree_mem_support hr)
      ⟨g, hg⟩ hdividesRemainder).elim

theorem mem_ideal_smul_top_iff {R : Type*} [CommRing R]
    (I : Ideal R) (p : R) :
    p ∈ (I • (⊤ : Submodule R R) : Submodule R R) ↔ p ∈ I := by
  rw [Ideal.smul_top_eq_map]
  simpa using
    (show p ∈ Submodule.restrictScalars R
      (Ideal.map (algebraMap R R) I) ↔ p ∈ I by simp)

theorem mem_of_X_mul_mem_of_avoids_leading_support
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ g ∈ fs, m.Monic g)
    (hgroebner : IsLeadingGroebnerFamily m fs)
    (i : σ)
    (havoid : ∀ g ∈ fs, i ∉ (m.degree g).support)
    (p : MvPolynomial σ K)
    (hp : MvPolynomial.X i * p ∈ Ideal.ofList fs) :
    p ∈ Ideal.ofList fs := by
  apply mem_of_mul_mem_of_disjoint_leading m fs hmonic hgroebner
    (MvPolynomial.X i) m.monic_X
  · intro g hg
    rw [m.degree_X]
    simpa using havoid g hg
  · exact hp

theorem isWeaklyRegular_of_leadingGroebner_prefix
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ f ∈ fs, m.Monic f)
    (hpairwise : fs.Pairwise (fun f g =>
      Disjoint (m.degree f).support (m.degree g).support))
    (hgroebner : ∀ k : Fin fs.length,
      IsLeadingGroebnerFamily m (fs.take k.val)) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) fs := by
  apply (RingTheory.Sequence.isWeaklyRegular_iff_Fin _ _).mpr
  intro k
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  apply (mem_ideal_smul_top_iff _ p).mpr
  apply mem_of_mul_mem_of_disjoint_leading m (fs.take k.val)
    (fun g hg => hmonic g (List.take_subset k.val fs hg))
    (hgroebner k) fs[k] (hmonic fs[k] (List.getElem_mem k.isLt))
  · intro g hg
    obtain ⟨j, hj, hjg⟩ := List.mem_take_iff_getElem.mp hg
    have hjk : j < k.val := lt_of_lt_of_le hj (min_le_left _ _)
    have hjlen : j < fs.length := lt_of_lt_of_le hj (min_le_right _ _)
    have h := (List.pairwise_iff_getElem.mp hpairwise)
      j k.val hjlen k.isLt hjk
    simpa [hjg] using h
  · exact (mem_ideal_smul_top_iff _ _).mp hp

theorem isWeaklyRegular_of_pairwise_disjoint_monic_leading
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ f ∈ fs, m.Monic f)
    (hpairwise : fs.Pairwise (fun f g =>
      Disjoint (m.degree f).support (m.degree g).support)) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) fs := by
  apply isWeaklyRegular_of_leadingGroebner_prefix
    m fs hmonic hpairwise
  intro k
  exact MetricCodes.Spherical.HigherYoungCoprimeLeadingBuchberger.pairwise_coprime_monic_leadingDivisibility
      m (fs.take k.val)
      (fun f hf => hmonic f (List.take_subset k.val fs hf))
      (List.Pairwise.sublist (List.take_sublist k.val fs) hpairwise)

end HigherYoungCoprimeLeadingRegularSequence

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherHarmonicYoung

open ArbitraryRankMixedTraceRegularity
open MetricCodes.Spherical.HigherYoungCoprimeLeadingRegularSequence

theorem rowPairingPolynomial_swap {r n : ℕ}
    (i j : Fin (r + 1)) :
    rowPairingPolynomial (n := n) i j =
      rowPairingPolynomial (n := n) j i := by
  unfold rowPairingPolynomial
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem gramQuadraticList_ideal_eq_youngGramRadialIdeal
    (r n : ℕ) :
    Ideal.ofList (gramQuadraticList r n) =
      youngGramRadialIdeal r n := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    change p ∈ gramQuadraticList r n at hp
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
    exact rowPairingPolynomial_mem_youngGramRadialIdeal z.val.1 z.val.2
  · rw [youngGramRadialIdeal, Ideal.span_le]
    intro p hp
    obtain ⟨⟨i, j⟩, rfl⟩ := hp
    apply Ideal.subset_span
    by_cases hij : i ≤ j
    · let z : UpperGramPair r := ⟨(i, j), hij⟩
      change rowPairingPolynomial (n := n) i j ∈ gramQuadraticList r n
      apply List.mem_map.mpr
      refine ⟨z, ?_, rfl⟩
      simp
    · have hji : j ≤ i := le_of_not_ge hij
      let z : UpperGramPair r := ⟨(j, i), hji⟩
      change rowPairingPolynomial (n := n) i j ∈ gramQuadraticList r n
      rw [rowPairingPolynomial_swap]
      apply List.mem_map.mpr
      refine ⟨z, ?_, rfl⟩
      simp

theorem gramQuadraticList_weighted_monic
    {r n : ℕ} (hn : 2 * r < n)
    (p : PolynomialSpace r n)
    (hp : p ∈ gramQuadraticList r n) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).Monic p := by
  unfold gramQuadraticList at hp
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
  exact gramPairPolynomial_weighted_monic hn z

theorem gramQuadraticList_weighted_degree_pairwise_disjoint
    {r n : ℕ} (hn : 2 * r < n) :
    (gramQuadraticList r n).Pairwise
      (fun p q => Disjoint
        ((weightedMonomialOrder (gramVariableNatWeight r n)).degree p).support
        ((weightedMonomialOrder (gramVariableNatWeight r n)).degree q).support) := by
  unfold gramQuadraticList
  rw [List.pairwise_map]
  apply (Finset.nodup_toList
    (Finset.univ : Finset (UpperGramPair r))).imp
  intro z w hzw
  exact gramPairPolynomial_weighted_degree_support_disjoint hn z w hzw

theorem gramQuadraticList_isWeaklyRegular
    {r n : ℕ} (hn : 2 * r < n) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialSpace r n)
      (gramQuadraticList r n) := by
  apply isWeaklyRegular_of_pairwise_disjoint_monic_leading
    (weightedMonomialOrder (gramVariableNatWeight r n))
    (gramQuadraticList r n)
  · exact gramQuadraticList_weighted_monic hn
  · exact gramQuadraticList_weighted_degree_pairwise_disjoint hn

end HigherHarmonicYoung

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungMixedGapBranching

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem polarization_mem_youngGramRadialIdeal {r N : ℕ}
    (a b : Fin (r + 1)) {p : PolynomialSpace r N}
    (hp : p ∈ youngGramRadialIdeal r N) :
    polarization r N a b p ∈ youngGramRadialIdeal r N := by
  classical
  change p ∈ Submodule.span (PolynomialSpace r N)
    (Set.range fun ij : Fin (r + 1) × Fin (r + 1) =>
      rowPairingPolynomial (n := N) ij.1 ij.2) at hp
  induction hp using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hg
      rw [polarization_rowPairingPolynomial]
      split_ifs with hi hj
      · exact (youngGramRadialIdeal r N).add_mem
          (rowPairingPolynomial_mem_youngGramRadialIdeal a j)
          (rowPairingPolynomial_mem_youngGramRadialIdeal i a)
      · simpa using
          rowPairingPolynomial_mem_youngGramRadialIdeal a j
      · simpa using
          rowPairingPolynomial_mem_youngGramRadialIdeal i a
      · simp
  | zero => simp
  | add p q hp hq ihp ihq =>
      rw [map_add]
      exact (youngGramRadialIdeal r N).add_mem ihp ihq
  | smul c p hp ih =>
      change polarization r N a b (c * p) ∈ youngGramRadialIdeal r N
      rw [MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin.polarization_mul]
      apply (youngGramRadialIdeal r N).add_mem
      · exact (youngGramRadialIdeal r N).mul_mem_left
          (polarization r N a b c) (by
            change p ∈ youngGramRadialIdeal r N
            exact hp)
      · exact (youngGramRadialIdeal r N).mul_mem_left c ih

end HigherYoungMixedGapBranching

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonGramIdeal

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherYoungMixedGapBranching
open MetricCodes.Spherical.HigherChannel

theorem lowerPolarizationPath_mem_youngGramRadialIdeal
    {r n : ℕ} (path : List (Fin (r + 1)))
    {p : PolynomialSpace r n}
    (hp : p ∈ youngGramRadialIdeal r n) :
    lowerPolarizationPath path p ∈ youngGramRadialIdeal r n := by
  induction path with
  | nil => exact hp
  | cons i rest ih =>
      cases rest with
      | nil => exact hp
      | cons j tail =>
          exact polarization_mem_youngGramRadialIdeal j i ih

theorem arbitraryRowAxialRaise_mem_youngGramRadialIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    {p : PolynomialSpace r n}
    (hp : p ∈ youngGramRadialIdeal r n) :
    arbitraryRowAxialRaise lam row k p ∈ youngGramRadialIdeal r n := by
  classical
  rw [arbitraryRowAxialRaise_apply]
  apply Submodule.sum_mem
  intro S _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (youngGramRadialIdeal r n).mul_mem_left _
    ((youngGramRadialIdeal r n).mul_mem_left _
      (lowerPolarizationPath_mem_youngGramRadialIdeal
        ((S.sort (· ≤ ·)) ++ [row]) hp))

theorem arbitraryRowAxialRaise_sub_mem_youngGramRadialIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p q : PolynomialSpace r n)
    (h : p - q ∈ youngGramRadialIdeal r n) :
    arbitraryRowAxialRaise lam row k p -
        arbitraryRowAxialRaise lam row k q ∈
      youngGramRadialIdeal r n := by
  rw [← map_sub]
  exact arbitraryRowAxialRaise_mem_youngGramRadialIdeal lam row k h

def arbitraryRowPathWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    List (Fin (r + 1)) → (Fin (r + 1) → ℕ)
  | [] => lam
  | row :: rows => arbitraryRowPathWeight (raiseWeight lam row) rows

def iteratedArbitraryRowAxialRaise {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (k : Fin n) :
    List (Fin (r + 1)) →
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
  | [] => LinearMap.id
  | row :: rows =>
      (iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows).comp
        (arbitraryRowAxialRaise lam row k)

theorem iteratedArbitraryRowAxialRaise_append
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (k : Fin n)
    (rows rows' : List (Fin (r + 1))) :
    iteratedArbitraryRowAxialRaise lam k (rows ++ rows') =
      (iteratedArbitraryRowAxialRaise
        (arbitraryRowPathWeight lam rows) k rows').comp
        (iteratedArbitraryRowAxialRaise lam k rows) := by
  induction rows generalizing lam with
  | nil => simp [iteratedArbitraryRowAxialRaise, arbitraryRowPathWeight]
  | cons row rows ih =>
      simp only [List.cons_append, iteratedArbitraryRowAxialRaise,
        arbitraryRowPathWeight]
      rw [ih (raiseWeight lam row)]
      exact LinearMap.comp_assoc _ _ _

end ArbitraryRowMickelssonGramIdeal

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonWeightHomogeneity

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem lowerPolarizationPath_isHomogeneous
    {r n m : ℕ} (path : List (Fin (r + 1)))
    (p : PolynomialSpace r n) (hp : p.IsHomogeneous m) :
    (lowerPolarizationPath path p).IsHomogeneous m := by
  induction path with
  | nil => exact hp
  | cons i rest ih =>
      cases rest with
      | nil => exact hp
      | cons j tail =>
          exact polarization_isHomogeneous_harmonicLift
            j i (lowerPolarizationPath (j :: tail) p) ih

theorem arbitraryRowAxialRaise_isHomogeneous
    {r n m : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) (hp : p.IsHomogeneous m) :
    (arbitraryRowAxialRaise lam row k p).IsHomogeneous (m + 1) := by
  classical
  rw [arbitraryRowAxialRaise_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro S _
  rw [MvPolynomial.smul_eq_C_mul]
  simpa using
    (MvPolynomial.isHomogeneous_C (Fin ((r + 1) * n))
      (polarizationPathCoefficient lam row S)).mul
      (by
        simpa [Nat.add_comm] using
          (MvPolynomial.isHomogeneous_X ℝ
            (variableIndex (polarizationPathStart row S) k)).mul
            (lowerPolarizationPath_isHomogeneous
              ((S.sort (· ≤ ·)) ++ [row]) p hp))

theorem rowEuler_lowerPolarizationPath_append_singleton
    {r n : ℕ} (a target : Fin (r + 1))
    (rows : List (Fin (r + 1)))
    (p : PolynomialSpace r n) (c : ℝ)
    (hp : rowEuler r n a p = c • p) :
    rowEuler r n a
        (lowerPolarizationPath (rows ++ [target]) p) =
      c • lowerPolarizationPath (rows ++ [target]) p +
        (if a = target then
          lowerPolarizationPath (rows ++ [target]) p else 0) -
        (if a = rows.headD target then
          lowerPolarizationPath (rows ++ [target]) p else 0) := by
  induction rows with
  | nil =>
      simpa [lowerPolarizationPath] using hp
  | cons i tail ih =>
      cases tail with
      | nil =>
          change
            rowEuler r n a (polarization r n target i p) =
              c • polarization r n target i p +
                (if a = target then polarization r n target i p else 0) -
                (if a = i then polarization r n target i p else 0)
          rw [rowEuler_polarization_commutator, hp, map_smul]
      | cons j tail =>
          have ih' :
              rowEuler r n a
                (lowerPolarizationPath ((j :: tail) ++ [target]) p) =
                c • lowerPolarizationPath ((j :: tail) ++ [target]) p +
                  (if a = target then
                    lowerPolarizationPath ((j :: tail) ++ [target]) p
                    else 0) -
                  (if a = j then
                    lowerPolarizationPath ((j :: tail) ++ [target]) p
                    else 0) := by
            simpa using ih
          change
            rowEuler r n a
              (polarization r n j i
                (lowerPolarizationPath ((j :: tail) ++ [target]) p)) =
              c • polarization r n j i
                (lowerPolarizationPath ((j :: tail) ++ [target]) p) +
              (if a = target then
                polarization r n j i
                  (lowerPolarizationPath ((j :: tail) ++ [target]) p)
                else 0) -
              (if a = i then
                polarization r n j i
                  (lowerPolarizationPath ((j :: tail) ++ [target]) p)
                else 0)
          rw [rowEuler_polarization_commutator, ih',
            map_sub, map_add, map_smul]
          split_ifs <;>
            (try simp only [map_zero, zero_add, add_zero,
              sub_zero, sub_self]) <;> try abel

theorem sort_headD_eq_polarizationPathStart
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1))) :
    (S.sort (· ≤ ·)).headD row = polarizationPathStart row S := by
  classical
  by_cases hS : S.Nonempty
  · rw [polarizationPathStart, dif_pos hS]
    have hlength : 0 < (S.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr hS
    have hfirst := Finset.sorted_zero_eq_min'_aux S hlength hS
    cases hlist : S.sort (· ≤ ·) with
    | nil => simp [hlist] at hlength
    | cons i tail =>
        change i = S.min' hS
        simpa [hlist] using hfirst
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hempty, polarizationPathStart]

theorem rowEuler_axialCoordinate_lowerPolarizationPath
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (p : PolynomialSpace r n)
    (hp : rowEuler r n a p = (lam a : ℝ) • p) :
    rowEuler r n a
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p) =
      (raiseWeight lam row a : ℝ) •
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p) := by
  have haxis :
      rowEuler r n a
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k)) =
        if a = polarizationPathStart row S then
          MvPolynomial.X (variableIndex a k) else 0 := by
    simpa only [polarization_self] using
      polarization_X_euler a a (polarizationPathStart row S) k
  rw [rowEuler_mul, haxis,
    rowEuler_lowerPolarizationPath_append_singleton
      a row (S.sort (· ≤ ·)) p (lam a) hp,
    sort_headD_eq_polarizationPathStart]
  by_cases harow : a = row
  · subst a
    by_cases hstart : row = polarizationPathStart row S
    · rw [← hstart]
      simp only [ite_true, raiseWeight, Function.update_self,
        Nat.cast_add, Nat.cast_one, MvPolynomial.smul_eq_C_mul,
        map_add, map_one]
      ring
    · simp [hstart, raiseWeight, Nat.cast_add,
        MvPolynomial.smul_eq_C_mul]
      ring
  · by_cases hastart : a = polarizationPathStart row S
    · subst a
      have hstartrow : polarizationPathStart row S ≠ row := harow
      simp [hstartrow, Ne.symm hstartrow, raiseWeight,
        Nat.cast_add, MvPolynomial.smul_eq_C_mul]
      ring
    · simp [harow, hastart, raiseWeight, Nat.cast_add,
        MvPolynomial.smul_eq_C_mul]
      ring

theorem arbitraryRowAxialRaise_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (hp : ∀ a : Fin (r + 1),
      rowEuler r n a p = (lam a : ℝ) • p)
    (a : Fin (r + 1)) :
    rowEuler r n a (arbitraryRowAxialRaise lam row k p) =
      (raiseWeight lam row a : ℝ) •
        arbitraryRowAxialRaise lam row k p := by
  classical
  rw [arbitraryRowAxialRaise_apply, map_sum,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul,
    rowEuler_axialCoordinate_lowerPolarizationPath
      lam row a k S p (hp a), smul_comm]

theorem sum_raiseWeight
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) :
    (∑ a : Fin (r + 1), raiseWeight lam row a) =
      (∑ a : Fin (r + 1), lam a) + 1 := by
  classical
  unfold raiseWeight
  rw [Finset.sum_update_of_mem (Finset.mem_univ row)]
  rw [Finset.sdiff_singleton_eq_erase]
  have hsum := Finset.add_sum_erase
    (Finset.univ : Finset (Fin (r + 1))) lam
    (Finset.mem_univ row)
  omega

end ArbitraryRowMickelssonWeightHomogeneity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowSameAxisSchedule

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem sum_arbitraryRowPathWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (rows : List (Fin (r + 1))) :
    (∑ i, arbitraryRowPathWeight lam rows i) =
      (∑ i, lam i) + rows.length := by
  induction rows generalizing lam with
  | nil => simp [arbitraryRowPathWeight]
  | cons row rows ih =>
      simp only [arbitraryRowPathWeight, List.length_cons]
      rw [ih (raiseWeight lam row), sum_raiseWeight]
      omega

theorem iteratedArbitraryRowAxialRaise_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (k : Fin n)
    (rows : List (Fin (r + 1)))
    (p : PolynomialSpace r n)
    (hp : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (i : Fin (r + 1)) :
    rowEuler r n i (iteratedArbitraryRowAxialRaise lam k rows p) =
      (arbitraryRowPathWeight lam rows i : ℝ) •
        iteratedArbitraryRowAxialRaise lam k rows p := by
  induction rows generalizing lam p with
  | nil => simpa [iteratedArbitraryRowAxialRaise,
        arbitraryRowPathWeight] using hp i
  | cons row rows ih =>
      change
        rowEuler r n i
          (iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
            (arbitraryRowAxialRaise lam row k p)) =
          (arbitraryRowPathWeight (raiseWeight lam row) rows i : ℝ) •
            iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
              (arbitraryRowAxialRaise lam row k p)
      exact ih (raiseWeight lam row)
        (arbitraryRowAxialRaise lam row k p)
        (arbitraryRowAxialRaise_rowEuler lam row k p hp)

theorem iteratedArbitraryRowAxialRaise_isHomogeneous
    {r n d : ℕ} (lam : Fin (r + 1) → ℕ) (k : Fin n)
    (rows : List (Fin (r + 1)))
    (p : PolynomialSpace r n) (hp : p.IsHomogeneous d) :
    (iteratedArbitraryRowAxialRaise lam k rows p).IsHomogeneous
      (d + rows.length) := by
  induction rows generalizing lam p d with
  | nil => simpa [iteratedArbitraryRowAxialRaise] using hp
  | cons row rows ih =>
      change
        (iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
          (arbitraryRowAxialRaise lam row k p)).IsHomogeneous
            (d + (rows.length + 1))
      have h := ih (raiseWeight lam row)
        (arbitraryRowAxialRaise lam row k p)
        (arbitraryRowAxialRaise_isHomogeneous lam row k p hp)
      convert h using 1 <;> omega

end ArbitraryRowSameAxisSchedule

namespace ArbitraryRankInterlacingPolynomialSeed

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem arbitraryRowPathWeight_eq_foldl {r : ℕ}
    (weight : Fin (r + 1) → ℕ)
    (rows : List (Fin (r + 1))) :
    arbitraryRowPathWeight weight rows =
      rows.foldl (fun lam row => raiseWeight lam row) weight := by
  induction rows generalizing weight with
  | nil => rfl
  | cons row rows ih =>
      exact ih (raiseWeight weight row)

end ArbitraryRankInterlacingPolynomialSeed

namespace ArbitraryRankReverseInterlacingPolynomialSeed

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem arbitraryRowPathWeight_reverseInterlacingRowSchedule {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) :
    arbitraryRowPathWeight (appendZeroWeight mu)
      (reverseInterlacingRowSchedule lam mu) = lam := by
  rw [arbitraryRowPathWeight_eq_foldl]
  exact foldl_reverseInterlacingRowSchedule_eq_target h

def reverseInterlacingPolynomialSeed
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      PolynomialSpace (r + 1) (n + 1) :=
  (iteratedArbitraryRowAxialRaise
    (appendZeroWeight mu) (Fin.last n)
    (reverseInterlacingRowSchedule lam mu)).comp
      ((harmonicYoungSubmodule (n := n + 1)
        (appendZeroWeight mu)).subtype.comp
          (terminalZeroSelectedBranchIsometry mu).toLinearMap)

theorem reverseInterlacingPolynomialSeed_rowEuler
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu)
    (i : Fin (r + 2)) :
    rowEuler (r + 1) (n + 1) i
      (reverseInterlacingPolynomialSeed lam mu p) =
      (lam i : ℝ) • reverseInterlacingPolynomialSeed lam mu p := by
  let q : HarmonicYoungSpace (n := n + 1)
      (appendZeroWeight mu) :=
    terminalZeroSelectedBranchIsometry mu p
  have heuler :=
    iteratedArbitraryRowAxialRaise_rowEuler
      (appendZeroWeight mu) (Fin.last n)
      (reverseInterlacingRowSchedule lam mu)
      (q : PolynomialSpace (r + 1) (n + 1))
      ((mem_harmonicYoungSubmodule (appendZeroWeight mu)
        (q : PolynomialSpace (r + 1) (n + 1))).mp q.property).2.1 i
  rw [arbitraryRowPathWeight_reverseInterlacingRowSchedule h] at heuler
  exact heuler

theorem reverseInterlacingPolynomialSeed_isHomogeneous
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (reverseInterlacingPolynomialSeed lam mu p).IsHomogeneous
      (∑ i, lam i) := by
  let q : HarmonicYoungSpace (n := n + 1)
      (appendZeroWeight mu) :=
    terminalZeroSelectedBranchIsometry mu p
  have hdegree :=
    iteratedArbitraryRowAxialRaise_isHomogeneous
      (appendZeroWeight mu) (Fin.last n)
      (reverseInterlacingRowSchedule lam mu)
      (q : PolynomialSpace (r + 1) (n + 1))
      ((mem_harmonicYoungSubmodule (appendZeroWeight mu)
        (q : PolynomialSpace (r + 1) (n + 1))).mp q.property).1
  have hsum := sum_arbitraryRowPathWeight (appendZeroWeight mu)
    (reverseInterlacingRowSchedule lam mu)
  rw [arbitraryRowPathWeight_reverseInterlacingRowSchedule h] at hsum
  rw [hsum]
  exact hdegree

end ArbitraryRankReverseInterlacingPolynomialSeed

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonHighest

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching

theorem polarization_lowerPolarizationPath_commute_tail
    {r n : ℕ} (row a b : Fin (r + 1))
    (hrow : row ≤ a) (hab : a < b)
    (path : List (Fin (r + 1)))
    (hpath : ∀ i ∈ path, i ≤ row)
    (hordered : path.Pairwise (· < ·))
    (p : PolynomialSpace r n) :
    polarization r n a b (lowerPolarizationPath path p) =
      lowerPolarizationPath path (polarization r n a b p) := by
  induction path generalizing p with
  | nil => rfl
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          have hpair := (List.pairwise_cons.mp hordered)
          have hij : i < j := hpair.1 j (by simp)
          have hjrow : j ≤ row := hpath j (by simp)
          have hbj : b ≠ j := by
            intro h
            have hja : j ≤ a := hjrow.trans hrow
            subst b
            exact (not_lt_of_ge hja) hab
          have hia : i ≠ a := by
            intro h
            have hile : i < a := hij.trans_le (hjrow.trans hrow)
            exact (ne_of_lt hile) h
          change
            polarization r n a b
                (polarization r n j i
                  (lowerPolarizationPath (j :: tail) p)) =
              polarization r n j i
                (lowerPolarizationPath (j :: tail)
                  (polarization r n a b p))
          rw [polarization_polarization_commutator]
          simp only [if_neg hbj, if_neg hia, add_zero, sub_zero]
          congr 1
          apply ih
          · intro z hz
            exact hpath z (by simp [hz])
          · exact hpair.2

theorem sortedPolarizationPath_pairwise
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

theorem sortedPolarizationPath_le_row
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows row)
    (i : Fin (r + 1))
    (hi : i ∈ (S.sort (· ≤ ·)) ++ [row]) :
    i ≤ row := by
  rcases (List.mem_append.mp hi) with hi | hi
  · exact le_of_lt ((mem_precedingRows i row).mp
      (hsub ((Finset.mem_sort (· ≤ ·)).mp hi)))
  · have : i = row := by simpa using hi
    simpa [this]

theorem polarizationPathStart_le_row
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows row) :
    polarizationPathStart row S ≤ row := by
  by_cases hS : S.Nonempty
  · exact le_of_lt
      (polarizationPathStart_lt_of_nonempty row S hS hsub)
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hzero]

theorem arbitraryRowAxialRaise_polarization_tail
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1)) (k : Fin n)
    (hrow : row ≤ a) (hab : a < b)
    (p : PolynomialSpace r n)
    (hhighest : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) = 0 := by
  classical
  rw [arbitraryRowAxialRaise_apply, map_sum]
  apply Finset.sum_eq_zero
  intro S hS
  have hsub : S ⊆ precedingRows row := Finset.mem_powerset.mp hS
  have hstart : polarizationPathStart row S ≤ row :=
    polarizationPathStart_le_row row S hsub
  have hne : b ≠ polarizationPathStart row S := by
    intro heq
    have hba : b ≤ a := by
      rw [heq]
      exact hstart.trans hrow
    exact (not_lt_of_ge hba) hab
  rw [map_smul]
  change
    polarizationPathCoefficient lam row S •
      polarization r n a b
        (MvPolynomial.X (variableIndex (polarizationPathStart row S) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p) = 0
  rw [polarization_mul_euler, polarization_X_euler, if_neg hne,
    zero_mul, zero_add,
    polarization_lowerPolarizationPath_commute_tail row a b hrow hab
      ((S.sort (· ≤ ·)) ++ [row])
      (sortedPolarizationPath_le_row row S hsub)
      (sortedPolarizationPath_pairwise row S hsub),
    hhighest a b hab, map_zero, mul_zero, smul_zero]

theorem arbitraryRowAxialRaise_polarization_of_initial_simpleRoots
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (hhighest : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0)
    (hsimple : ∀ a : Fin r, a.castSucc < row →
      polarization r n a.castSucc a.succ
        (arbitraryRowAxialRaise lam row k p) = 0)
    (a b : Fin (r + 1)) (hab : a < b) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) = 0 := by
  apply polarization_eq_zero_of_simpleRoots
    (arbitraryRowAxialRaise lam row k p) (i := a) (j := b) _ hab
  intro c
  by_cases hc : c.castSucc < row
  · exact hsimple c hc
  · apply arbitraryRowAxialRaise_polarization_tail lam row
      c.castSucc c.succ k (le_of_not_gt hc)
    · change c.val < c.val + 1
      omega
    · exact hhighest

end ArbitraryRowMickelssonHighest

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonSimpleRoot

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

theorem simpleRoot_laterLower_of_highest
    {r n : ℕ} (a b j : Fin (r + 1))
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n j b q) = 0 := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hbj' : b ≠ j := ne_of_lt hbj
  have hba : b ≠ a := (ne_of_lt hab).symm
  simp [hbj', hba]

theorem simpleRoot_incomingLower_of_highest
    {r n : ℕ} (i a b : Fin (r + 1))
    (hia : i < a) (hab : a < b)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n b i q) =
      polarization r n a i q := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hia' : i ≠ a := ne_of_lt hia
  simp [hia']

theorem simpleRoot_outgoingLower_of_highest
    {r n : ℕ} (a b j : Fin (r + 1))
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n j a q) =
      -polarization r n j b q := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hbj' : b ≠ j := ne_of_lt hbj
  simp [hbj']

theorem simpleRoot_path_neither
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n j i q) = 0 := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hbj' : b ≠ j := ne_of_lt hbj
  have hia' : i ≠ a := ne_of_lt hia
  simp [hbj', hia']

theorem simpleRoot_oppositeLaterLower_of_highest
    {r n : ℕ} (a b j : Fin (r + 1))
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n) (A B : ℝ)
    (hq : polarization r n a b q = 0)
    (hqa : rowEuler r n a q = A • q)
    (hqb : rowEuler r n b q = B • q) :
    polarization r n a b
        (polarization r n b a (polarization r n j b q)) =
      (A - B + 1) • polarization r n j b q := by
  have htail : polarization r n a b (polarization r n j b q) = 0 :=
    simpleRoot_laterLower_of_highest a b j hab hbj q hq
  have hja : a ≠ j := ne_of_lt (hab.trans hbj)
  have hba : a ≠ b := ne_of_lt hab
  have hbj' : b ≠ j := ne_of_lt hbj
  have ha :
      rowEuler r n a (polarization r n j b q) =
        A • polarization r n j b q := by
    rw [rowEuler_polarization_commutator, hqa, map_smul]
    simp [hja, hba]
  have hb :
      rowEuler r n b (polarization r n j b q) =
        B • polarization r n j b q - polarization r n j b q := by
    rw [rowEuler_polarization_commutator, hqb, map_smul]
    simp [hbj']
  rw [polarization_polarization_commutator, htail, map_zero]
  simp only [ite_true, zero_add, polarization_self]
  rw [ha, hb]
  simp [MvPolynomial.smul_eq_C_mul]
  ring

theorem simpleRoot_path_first_only
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (polarization r n a i (polarization r n j a q)) =
      -polarization r n a i (polarization r n j b q) := by
  rw [polarization_polarization_commutator]
  have hba : b ≠ a := (ne_of_lt hab).symm
  have hia' : i ≠ a := ne_of_lt hia
  simp only [if_neg hba, if_neg hia', add_zero, sub_zero]
  rw [simpleRoot_outgoingLower_of_highest a b j hab hbj q hq,
    map_neg]

theorem simpleRoot_path_second_only
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (polarization r n b i (polarization r n j b q)) =
      polarization r n a i (polarization r n j b q) := by
  exact simpleRoot_incomingLower_of_highest i a b hia hab
    (polarization r n j b q)
    (simpleRoot_laterLower_of_highest a b j hab hbj q hq)

theorem simpleRoot_path_both
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n) (A B : ℝ)
    (hq : polarization r n a b q = 0)
    (hqa : rowEuler r n a q = A • q)
    (hqb : rowEuler r n b q = B • q) :
    polarization r n a b
        (polarization r n a i
          (polarization r n b a (polarization r n j b q))) =
      (A - B + 1) •
        polarization r n a i (polarization r n j b q) := by
  rw [polarization_polarization_commutator]
  have hba : b ≠ a := (ne_of_lt hab).symm
  have hia' : i ≠ a := ne_of_lt hia
  simp only [if_neg hba, if_neg hia', add_zero, sub_zero]
  rw [simpleRoot_oppositeLaterLower_of_highest
    a b j hab hbj q A B hq hqa hqb, map_smul]

theorem simpleRoot_coordinate_first_only
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          polarization r n j a q) =
      -(MvPolynomial.X (variableIndex a k) *
        polarization r n j b q) := by
  rw [polarization_mul_euler, polarization_X_euler]
  have hba : b ≠ a := (ne_of_lt hab).symm
  simp only [if_neg hba, zero_mul, zero_add]
  rw [simpleRoot_outgoingLower_of_highest a b j hab hbj q hq,
    mul_neg]

theorem simpleRoot_coordinate_second_only
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex b k) *
          polarization r n j b q) =
      MvPolynomial.X (variableIndex a k) *
        polarization r n j b q := by
  rw [polarization_mul_euler, polarization_X_euler]
  simp only [ite_true]
  rw [simpleRoot_laterLower_of_highest a b j hab hbj q hq]
  simp

theorem simpleRoot_coordinate_both
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n) (A B : ℝ)
    (hq : polarization r n a b q = 0)
    (hqa : rowEuler r n a q = A • q)
    (hqb : rowEuler r n b q = B • q) :
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          polarization r n b a (polarization r n j b q)) =
      (A - B + 1) •
        (MvPolynomial.X (variableIndex a k) *
          polarization r n j b q) := by
  rw [polarization_mul_euler, polarization_X_euler]
  have hba : b ≠ a := (ne_of_lt hab).symm
  simp only [if_neg hba, zero_mul, zero_add]
  rw [simpleRoot_oppositeLaterLower_of_highest
    a b j hab hbj q A B hq hqa hqb]
  simp [MvPolynomial.smul_eq_C_mul]
  ring

#print axioms simpleRoot_coordinate_both

end ArbitraryRowMickelssonSimpleRoot

end

end HigherHarmonicYoung

end Spherical

end MetricCodes

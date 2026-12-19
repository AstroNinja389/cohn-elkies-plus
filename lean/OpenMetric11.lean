/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 68872–73382.
-/
import OpenMetric10

set_option maxHeartbeats 800000


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MetricCodes

namespace Spherical

namespace HigherHarmonicYoung

noncomputable section

open scoped BigOperators

namespace ArbitraryRowFirstAxisIntertwining

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathRecurrence
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem sum_powerset_erase_insert
    {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (P : Finset α) (a : α) (ha : a ∈ P) (f : Finset α → M) :
    (∑ S ∈ P.powerset, f S) =
      ∑ S ∈ (P.erase a).powerset, (f S + f (insert a S)) := by
  classical
  calc
    (∑ S ∈ P.powerset, f S) =
        ∑ S ∈ (insert a (P.erase a)).powerset, f S := by
          rw [Finset.insert_erase ha]
    _ = (∑ S ∈ (P.erase a).powerset, f S) +
          ∑ S ∈ (P.erase a).powerset, f (insert a S) := by
          rw [Finset.sum_powerset_insert (by simp)]
    _ = ∑ S ∈ (P.erase a).powerset,
          (f S + f (insert a S)) := by
          rw [Finset.sum_add_distrib]

end ArbitraryRowFirstAxisIntertwining

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondGapShift

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathRecurrence

theorem shiftedRowGap_raiseWeight_of_ne
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (target preceding raised : Fin (r + 1))
    (htarget : target ≠ raised) (hpreceding : preceding ≠ raised) :
    shiftedRowGap (raiseWeight lam raised) target preceding =
      shiftedRowGap lam target preceding := by
  simp [shiftedRowGap, raiseWeight, htarget, hpreceding]

theorem shiftedRowGap_raiseWeight_later
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised preceding : Fin (r + 1))
    (htarget : target < raised) (hpreceding : preceding < target) :
    shiftedRowGap (raiseWeight lam raised) target preceding =
      shiftedRowGap lam target preceding := by
  apply shiftedRowGap_raiseWeight_of_ne lam target preceding raised
  · exact ne_of_lt htarget
  · exact ne_of_lt (hpreceding.trans htarget)

theorem shiftedRowGap_raiseWeight_preceding
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1))
    (hne : target ≠ raised) (hdom : lam target ≤ lam raised) :
    shiftedRowGap (raiseWeight lam raised) target raised =
      shiftedRowGap lam target raised + 1 := by
  have hnat : lam raised + 1 - lam target =
      (lam raised - lam target) + 1 := by omega
  simp [shiftedRowGap, raiseWeight, hne, hnat, Nat.cast_add]
  ring

theorem polarizationPathCoefficient_raiseWeight_later
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (htarget : target < raised)
    (S : Finset (Fin (r + 1))) :
    polarizationPathCoefficient (raiseWeight lam raised) target S =
      polarizationPathCoefficient lam target S := by
  classical
  unfold polarizationPathCoefficient
  congr 1
  apply Finset.prod_congr rfl
  intro preceding hpreceding
  apply shiftedRowGap_raiseWeight_later lam target raised preceding htarget
  exact (mem_precedingRows preceding target).mp
    (Finset.mem_sdiff.mp hpreceding).1

theorem arbitraryRowAxialRaise_raiseWeight_later
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (htarget : target < raised)
    (k : Fin n) :
    arbitraryRowAxialRaise (raiseWeight lam raised) target k =
      arbitraryRowAxialRaise lam target k := by
  apply LinearMap.ext
  intro p
  rw [arbitraryRowAxialRaise_apply, arbitraryRowAxialRaise_apply]
  apply Finset.sum_congr rfl
  intro S _
  rw [polarizationPathCoefficient_raiseWeight_later
    lam target raised htarget S]

theorem polarizationPathCoefficient_raiseWeight_of_mem
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (htarget : target ≠ raised)
    (S : Finset (Fin (r + 1))) (hS : raised ∈ S) :
    polarizationPathCoefficient (raiseWeight lam raised) target S =
      polarizationPathCoefficient lam target S := by
  classical
  unfold polarizationPathCoefficient
  congr 1
  apply Finset.prod_congr rfl
  intro preceding hpreceding
  apply shiftedRowGap_raiseWeight_of_ne lam target preceding raised htarget
  intro heq
  subst preceding
  exact (Finset.mem_sdiff.mp hpreceding).2 hS

theorem polarizationPathCoefficient_raiseWeight_of_not_mem
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (hrow : raised < target)
    (hdom : lam target ≤ lam raised)
    (S : Finset (Fin (r + 1))) (hS : raised ∉ S) :
    polarizationPathCoefficient (raiseWeight lam raised) target S =
      polarizationPathCoefficient lam target S -
        polarizationPathCoefficient lam target (insert raised S) := by
  rw [polarizationPathCoefficient_insert
    (raiseWeight lam raised) target raised S hrow hS,
    shiftedRowGap_raiseWeight_preceding lam target raised
      (ne_of_gt hrow) hdom,
    polarizationPathCoefficient_raiseWeight_of_mem lam target raised
      (ne_of_gt hrow) (insert raised S) (Finset.mem_insert_self _ _),
    polarizationPathCoefficient_insert lam target raised S hrow hS]
  ring

end ArbitraryRowSameAxisDiamondGapShift

namespace ArbitraryRowSameAxisDiamondPathCommutator

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowFirstAxisIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondGapShift

def diamondPathOperator {r n : ℕ}
    (target : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1))) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  (LinearMap.mulLeft ℝ
    (MvPolynomial.X (variableIndex (polarizationPathStart target S) k))).comp
      (lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [target]))

@[simp] theorem diamondPathOperator_apply {r n : ℕ}
    (target : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1))) (p : PolynomialSpace r n) :
    diamondPathOperator target k S p =
      MvPolynomial.X (variableIndex (polarizationPathStart target S) k) *
        lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [target]) p := rfl

def diamondOmittedRowOperator {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (k : Fin n) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ S ∈ ((precedingRows target).erase raised).powerset,
    polarizationPathCoefficient lam target (insert raised S) •
      diamondPathOperator target k S

@[simp] theorem diamondOmittedRowOperator_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    diamondOmittedRowOperator lam target raised k p =
      ∑ S ∈ ((precedingRows target).erase raised).powerset,
        polarizationPathCoefficient lam target (insert raised S) •
          (MvPolynomial.X
            (variableIndex (polarizationPathStart target S) k) *
              lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [target]) p) := by
  simp [diamondOmittedRowOperator]

theorem arbitraryRowAxialRaise_raiseWeight_eq_sub_omitted
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (hrow : raised < target)
    (hdom : lam target ≤ lam raised) (k : Fin n) :
    arbitraryRowAxialRaise (raiseWeight lam raised) target k =
      arbitraryRowAxialRaise lam target k -
        diamondOmittedRowOperator lam target raised k := by
  classical
  apply LinearMap.ext
  intro p
  rw [LinearMap.sub_apply, arbitraryRowAxialRaise_apply,
    arbitraryRowAxialRaise_apply, diamondOmittedRowOperator_apply]
  have hmem : raised ∈ precedingRows target :=
    (mem_precedingRows raised target).mpr hrow
  rw [sum_powerset_erase_insert (precedingRows target) raised hmem,
    sum_powerset_erase_insert (precedingRows target) raised hmem,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hsub : S ⊆ (precedingRows target).erase raised :=
    Finset.mem_powerset.mp hS
  have hnot : raised ∉ S := by
    intro h
    exact (Finset.mem_erase.mp (hsub h)).1 rfl
  rw [polarizationPathCoefficient_raiseWeight_of_not_mem
    lam target raised hrow hdom S hnot,
    polarizationPathCoefficient_raiseWeight_of_mem
      lam target raised (ne_of_gt hrow)
      (insert raised S) (Finset.mem_insert_self _ _), sub_smul]
  abel

theorem arbitraryRowAxialRaise_sameAxis_diamond_iff_commutator
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i < j)
    (hdom : lam j ≤ lam i) (k : Fin n) :
    ((arbitraryRowAxialRaise (raiseWeight lam i) j k).comp
        (arbitraryRowAxialRaise lam i k) =
      (arbitraryRowAxialRaise (raiseWeight lam j) i k).comp
        (arbitraryRowAxialRaise lam j k)) ↔
      ((arbitraryRowAxialRaise lam j k).comp
          (arbitraryRowAxialRaise lam i k) -
        (arbitraryRowAxialRaise lam i k).comp
          (arbitraryRowAxialRaise lam j k) =
          (diamondOmittedRowOperator lam j i k).comp
            (arbitraryRowAxialRaise lam i k)) := by
  rw [arbitraryRowAxialRaise_raiseWeight_eq_sub_omitted
    lam j i hij hdom k,
    arbitraryRowAxialRaise_raiseWeight_later lam i j hij k,
    LinearMap.sub_comp]
  constructor
  · intro h
    have h' := (sub_eq_iff_eq_add).mp h
    rw [h']
    abel
  · intro h
    have h' := (sub_eq_iff_eq_add).mp h
    rw [h']
    abel

end ArbitraryRowSameAxisDiamondPathCommutator

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowSameAxisDiamond

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowFirstAxisIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonHighest
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator

theorem raiseWeight_raiseWeight_comm
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i ≠ j) :
    raiseWeight (raiseWeight lam i) j =
      raiseWeight (raiseWeight lam j) i := by
  funext a
  by_cases hai : a = i
  · subst a
    simp [raiseWeight, hij, Ne.symm hij]
  · by_cases haj : a = j
    · subst a
      simp [raiseWeight, hij, Ne.symm hij]
    · simp [raiseWeight, hai, haj]

end ArbitraryRowSameAxisDiamond

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankInterlacingAdjacentPathExchange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamond
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungArbitraryRankAdjacentInterlacingSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

def DominantSameAxisDiamond (r n : ℕ) : Prop :=
  ∀ (lam : Fin (r + 1) → ℕ) (_ : Antitone lam)
    (i j : Fin (r + 1)) (_ : i < j) (k : Fin n)
    (p : PolynomialSpace r n),
    arbitraryRowAxialRaise (raiseWeight lam i) j k
        (arbitraryRowAxialRaise lam i k p) =
      arbitraryRowAxialRaise (raiseWeight lam j) i k
        (arbitraryRowAxialRaise lam j k p)

def DominantSameAxisRowDiamond {r : ℕ} (n : ℕ)
    (row : Fin (r + 1)) : Prop :=
  ∀ (lam : Fin (r + 1) → ℕ) (_ : Antitone lam)
    (i : Fin (r + 1)) (_ : i < row) (k : Fin n)
    (p : PolynomialSpace r n),
    arbitraryRowAxialRaise (raiseWeight lam i) row k
        (arbitraryRowAxialRaise lam i k p) =
      arbitraryRowAxialRaise (raiseWeight lam row) i k
        (arbitraryRowAxialRaise lam row k p)

theorem iteratedArbitraryRowAxialRaise_move_last_of_rowDiamond
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (rows : List (Fin (r + 1))) (row : Fin (r + 1))
    (hdiamond : DominantSameAxisRowDiamond n row)
    (hrows : ∀ i ∈ rows, i < row)
    (hdom : ∀ (front : List (Fin (r + 1))),
      (∀ i, front.count i ≤ rows.count i) →
        Antitone (arbitraryRowPathWeight lam front))
    (k : Fin n) (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise (arbitraryRowPathWeight lam rows) row k
        (iteratedArbitraryRowAxialRaise lam k rows p) =
      iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
        (arbitraryRowAxialRaise lam row k p) := by
  classical
  induction rows generalizing lam p with
  | nil => rfl
  | cons i rest ih =>
      have hi : i < row := hrows i (by simp)
      have hrest : ∀ j ∈ rest, j < row := by
        intro j hj
        exact hrows j (by simp [hj])
      have hdom0 : Antitone lam := by
        simpa [arbitraryRowPathWeight] using
          hdom [] (by simp)
      have hdomrest : ∀ (front : List (Fin (r + 1))),
          (∀ j, front.count j ≤ rest.count j) →
            Antitone
              (arbitraryRowPathWeight (raiseWeight lam i) front) := by
        intro front hfront
        have hfull : ∀ j,
            (i :: front).count j ≤ (i :: rest).count j := by
          intro j
          by_cases hij : i = j
          · subst j
            simpa using Nat.add_le_add_left (hfront i) 1
          · simp [hij, hfront j]
        simpa [arbitraryRowPathWeight] using hdom (i :: front) hfull
      change
        arbitraryRowAxialRaise
            (arbitraryRowPathWeight (raiseWeight lam i) rest) row k
          (iteratedArbitraryRowAxialRaise (raiseWeight lam i) k rest
            (arbitraryRowAxialRaise lam i k p)) =
        iteratedArbitraryRowAxialRaise
          (raiseWeight (raiseWeight lam row) i) k rest
          (arbitraryRowAxialRaise (raiseWeight lam row) i k
            (arbitraryRowAxialRaise lam row k p))
      rw [ih (lam := raiseWeight lam i)
        (p := arbitraryRowAxialRaise lam i k p) hrest hdomrest]
      rw [hdiamond lam hdom0 i hi k p]
      rw [raiseWeight_raiseWeight_comm lam i row (ne_of_lt hi)]

theorem arbitraryRowPathWeight_adjacentReverseSuffix_antitone
    {r : ℕ} {low : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (hlow : Interlaces low mu)
    (row : Fin (r + 2))
    (front : List (Fin (r + 2)))
    (hfront : ∀ i,
      front.count i ≤ (adjacentReverseSuffix low mu row).count i) :
    Antitone
      (arbitraryRowPathWeight
        (arbitraryRowPathWeight (appendZeroWeight mu)
          (adjacentReversePrefix low mu row)) front) := by
  have hcount : ∀ i,
      (adjacentReversePrefix low mu row ++ front).count i ≤
        interlacingGap low mu i := by
    intro i
    have hlowcount :
        (adjacentReversePrefix low mu row ++
          adjacentReverseSuffix low mu row).count i =
            interlacingGap low mu i := by
      rw [← reverseInterlacingRowSchedule_eq_adjacentReversePrefix_append_suffix,
        reverseInterlacingRowSchedule_count]
    simp only [List.count_append] at hlowcount ⊢
    have hfronti := hfront i
    omega
  have hinterlaces := foldl_interlaces_of_count_le_gap hlow
    (adjacentReversePrefix low mu row ++ front) hcount
  rw [← arbitraryRowPathWeight_eq_foldl,
    arbitraryRowPathWeight_append] at hinterlaces
  exact hinterlaces.antitone_ambient

theorem reverseInterlacingPolynomialSeed_adjacent_raise_of_rowDiamond
    {r n : ℕ}
    {low : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (hlow : Interlaces low mu) (row : Fin (r + 2))
    (hdiamond : DominantSameAxisRowDiamond (n + 1) row)
    (p : HarmonicYoungSpace (n := n) mu) :
    arbitraryRowAxialRaise low row (Fin.last n)
        (reverseInterlacingPolynomialSeed low mu p) =
      reverseInterlacingPolynomialSeed (raiseWeight low row) mu p := by
  let pref := adjacentReversePrefix low mu row
  let suff := adjacentReverseSuffix low mu row
  let theta := arbitraryRowPathWeight (appendZeroWeight mu) pref
  let z : PolynomialSpace (r + 1) (n + 1) :=
    ((terminalZeroSelectedBranchIsometry mu p :
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu)) :
      PolynomialSpace (r + 1) (n + 1))
  have hlowpath : arbitraryRowPathWeight theta suff = low := by
    simpa [theta, pref, suff, arbitraryRowPathWeight_append] using
      arbitraryRowPathWeight_adjacentReversePrefix_append_suffix hlow row
  have hsplitlow :
      reverseInterlacingRowSchedule low mu = pref ++ suff :=
    reverseInterlacingRowSchedule_eq_adjacentReversePrefix_append_suffix
      low mu row
  have hsplithigh :
      reverseInterlacingRowSchedule (raiseWeight low row) mu =
        pref ++ row :: suff :=
    reverseInterlacingRowSchedule_raiseWeight_eq_prefix_cons_suffix hlow row
  change
    arbitraryRowAxialRaise low row (Fin.last n)
        (iteratedArbitraryRowAxialRaise (appendZeroWeight mu)
          (Fin.last n) (reverseInterlacingRowSchedule low mu) z) =
      iteratedArbitraryRowAxialRaise (appendZeroWeight mu)
          (Fin.last n)
          (reverseInterlacingRowSchedule (raiseWeight low row) mu) z
  rw [hsplitlow, hsplithigh,
    iteratedArbitraryRowAxialRaise_append,
    iteratedArbitraryRowAxialRaise_append]
  change
    arbitraryRowAxialRaise low row (Fin.last n)
      (iteratedArbitraryRowAxialRaise theta (Fin.last n) suff
        (iteratedArbitraryRowAxialRaise (appendZeroWeight mu)
          (Fin.last n) pref z)) =
      iteratedArbitraryRowAxialRaise (raiseWeight theta row)
        (Fin.last n) suff
          (arbitraryRowAxialRaise theta row (Fin.last n)
            (iteratedArbitraryRowAxialRaise (appendZeroWeight mu)
              (Fin.last n) pref z))
  rw [← hlowpath]
  apply iteratedArbitraryRowAxialRaise_move_last_of_rowDiamond
    theta suff row hdiamond
  · intro i hi
    exact lt_of_mem_adjacentReverseSuffix low mu row i hi
  · intro t ht
    exact arbitraryRowPathWeight_adjacentReverseSuffix_antitone
      hlow row t ht

theorem reverseInterlacingPolynomialSeed_adjacent_raise_of_diamond
    {r n : ℕ} (hdiamond : DominantSameAxisDiamond (r + 1) (n + 1))
    {low : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (hlow : Interlaces low mu) (row : Fin (r + 2))
    (p : HarmonicYoungSpace (n := n) mu) :
    arbitraryRowAxialRaise low row (Fin.last n)
        (reverseInterlacingPolynomialSeed low mu p) =
      reverseInterlacingPolynomialSeed (raiseWeight low row) mu p := by
  exact reverseInterlacingPolynomialSeed_adjacent_raise_of_rowDiamond
    hlow row
      (fun lam hdom i hi k q => hdiamond lam hdom i row hi k q) p

end ArbitraryRankInterlacingAdjacentPathExchange

namespace AllRankGelfandTsetlinAdjacentProjectedCoefficient

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalFibreAxisTransfer
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalForwardAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinAdjacentFibrePhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingAdjacentPathExchange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowBaseAxisChannel
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowUnconditionalBranch
open MetricCodes.Spherical.HigherRepresentationGraph

def canonicalAdjacentProjectedRaiseCoefficient
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh) : ℝ :=
  adjacentNormalizedAxisCoefficient
    (canonicalGelfandTsetlinFischerGram low mu hlow hlowGram)
    (canonicalGelfandTsetlinFischerGram
      (raiseWeight low row) mu hhigh hhighGram)
    (arbitraryRowAxialLowerScalar low row)⁻¹

theorem projectedCoordinateRaise_canonicalGelfandTsetlinFibre_eq_of_pathExchange
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hdom : Antitone low)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh)
    (hexchange : ∀ p : HarmonicYoungSpace (n := n) mu,
      arbitraryRowAxialRaise low row (Fin.last n)
          (reverseInterlacingPolynomialSeed low mu p) -
        reverseInterlacingPolynomialSeed (raiseWeight low row) mu p ∈
        youngGramRadialIdeal (r + 1) (n + 1))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (canonicalGelfandTsetlinFibre low mu hlow hlowGram p) =
      canonicalAdjacentProjectedRaiseCoefficient
        low mu row hlow hhigh hlowGram hhighGram •
        canonicalGelfandTsetlinFibre
          (raiseWeight low row) mu hhigh hhighGram p := by
  apply canonicalGelfandTsetlinFibre_channel_apply
    low (raiseWeight low row) mu hlow hhigh hlowGram hhighGram
    (projectedCoordinateRaise (raiseWeight low row) low
      (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)))
    (arbitraryRowAxialLowerScalar low row)⁻¹
  intro q
  simpa using
    (projectedCoordinateRaise_reverseInterlacingHarmonicBranch_eq_of_pathExchange
      low mu row hlow hhigh hdom 1
      (by simpa using hexchange) q)

theorem canonicalAdjacentProjectedRaiseCoefficient_sq
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh) :
    canonicalAdjacentProjectedRaiseCoefficient
      low mu row hlow hhigh hlowGram hhighGram ^ 2 =
      (arbitraryRowAxialLowerScalar low row)⁻¹ ^ 2 *
        canonicalGelfandTsetlinFischerGram
          (raiseWeight low row) mu hhigh hhighGram /
        canonicalGelfandTsetlinFischerGram low mu hlow hlowGram := by
  unfold canonicalAdjacentProjectedRaiseCoefficient
    adjacentNormalizedAxisCoefficient
  exact canonicalFibreAxisCoefficient_sq
    (arbitraryRowAxialLowerScalar low row)⁻¹
    (canonicalGelfandTsetlinFischerGram low mu hlow hlowGram)
    (canonicalGelfandTsetlinFischerGram
      (raiseWeight low row) mu hhigh hhighGram)
    (canonicalGelfandTsetlinFischerGram_pos low mu hlow hlowGram)
    (canonicalGelfandTsetlinFischerGram_pos
      (raiseWeight low row) mu hhigh hhighGram)

theorem canonicalAdjacentProjectedRaiseCoefficient_sq_iff_fischerGram
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh) :
    canonicalAdjacentProjectedRaiseCoefficient
        low mu row hlow hhigh hlowGram hhighGram ^ 2 =
      internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row ↔
    canonicalGelfandTsetlinFischerGram
        (raiseWeight low row) mu hhigh hhighGram =
      arbitraryRowAxialLowerScalar low row ^ 2 *
        internalRowLowerGramScalar (raiseWeight low row) row *
        canonicalGelfandTsetlinFischerGram low mu hlow hlowGram *
        plusProbability (n + 1) low mu row := by
  rw [canonicalAdjacentProjectedRaiseCoefficient_sq]
  have hgap : arbitraryRowAxialLowerScalar low row ≠ 0 :=
    (arbitraryRowAxialLowerScalar_pos low row).ne'
  have hlowpos : canonicalGelfandTsetlinFischerGram
      low mu hlow hlowGram ≠ 0 :=
    (canonicalGelfandTsetlinFischerGram_pos
      low mu hlow hlowGram).ne'
  constructor <;> intro h
  · field_simp [hgap, hlowpos] at h ⊢
    nlinarith [h]
  · field_simp [hgap, hlowpos] at h ⊢
    nlinarith [h]

theorem canonicalAdjacentProjectedRaiseCoefficient_sq_of_fischerGram
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh)
    (hgram : canonicalGelfandTsetlinFischerGram
        (raiseWeight low row) mu hhigh hhighGram =
      arbitraryRowAxialLowerScalar low row ^ 2 *
        internalRowLowerGramScalar (raiseWeight low row) row *
        canonicalGelfandTsetlinFischerGram low mu hlow hlowGram *
        plusProbability (n + 1) low mu row) :
    canonicalAdjacentProjectedRaiseCoefficient
        low mu row hlow hhigh hlowGram hhighGram ^ 2 =
      internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row :=
  (canonicalAdjacentProjectedRaiseCoefficient_sq_iff_fischerGram
    low mu row hlow hhigh hlowGram hhighGram).2 hgram

end AllRankGelfandTsetlinAdjacentProjectedCoefficient

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondFullCommutator

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowFirstAxisIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathRecurrence
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator

def diamondPairResidual {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1))) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  let Z := arbitraryRowAxialRaise lam raised k
  let omitted := diamondPathOperator target k S
  let inserted := diamondPathOperator target k (insert raised S)
  ((inserted.comp Z - Z.comp inserted) -
    shiftedRowGap lam target raised •
      (omitted.comp Z - Z.comp omitted)) - omitted.comp Z

@[simp] theorem diamondPairResidual_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1))) (p : PolynomialSpace r n) :
    diamondPairResidual lam target raised k S p =
      ((diamondPathOperator target k (insert raised S)
            (arbitraryRowAxialRaise lam raised k p) -
          arbitraryRowAxialRaise lam raised k
            (diamondPathOperator target k (insert raised S) p)) -
        shiftedRowGap lam target raised •
          (diamondPathOperator target k S
              (arbitraryRowAxialRaise lam raised k p) -
            arbitraryRowAxialRaise lam raised k
              (diamondPathOperator target k S p))) -
        diamondPathOperator target k S
          (arbitraryRowAxialRaise lam raised k p) := rfl

theorem arbitraryRowAxialRaise_eq_paired_paths
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (hrow : raised < target)
    (k : Fin n) (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise lam target k p =
      ∑ S ∈ ((precedingRows target).erase raised).powerset,
        polarizationPathCoefficient lam target (insert raised S) •
          (diamondPathOperator target k (insert raised S) p -
            shiftedRowGap lam target raised •
              diamondPathOperator target k S p) := by
  classical
  rw [arbitraryRowAxialRaise_apply,
    sum_powerset_erase_insert (precedingRows target) raised
      ((mem_precedingRows raised target).mpr hrow)]
  apply Finset.sum_congr rfl
  intro S hS
  have hsub : S ⊆ (precedingRows target).erase raised :=
    Finset.mem_powerset.mp hS
  have hnot : raised ∉ S := by
    intro h
    exact (Finset.mem_erase.mp (hsub h)).1 rfl
  rw [polarizationPathCoefficient_insert lam target raised S hrow hnot]
  simp only [diamondPathOperator_apply, smul_sub, smul_smul]
  module

theorem arbitraryRowAxialRaise_commutator_sub_omitted_eq_sum_residual
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (hrow : raised < target)
    (k : Fin n) :
    ((arbitraryRowAxialRaise lam target k).comp
          (arbitraryRowAxialRaise lam raised k) -
        (arbitraryRowAxialRaise lam raised k).comp
          (arbitraryRowAxialRaise lam target k)) -
        (diamondOmittedRowOperator lam target raised k).comp
          (arbitraryRowAxialRaise lam raised k) =
      ∑ S ∈ ((precedingRows target).erase raised).powerset,
        polarizationPathCoefficient lam target (insert raised S) •
          diamondPairResidual lam target raised k S := by
  classical
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply,
    diamondPairResidual_apply]
  rw [arbitraryRowAxialRaise_eq_paired_paths lam target raised hrow k
        (arbitraryRowAxialRaise lam raised k p),
      arbitraryRowAxialRaise_eq_paired_paths lam target raised hrow k p,
      diamondOmittedRowOperator_apply]
  simp_rw [map_sum, map_smul, map_sub]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [smul_sub, smul_smul, diamondPathOperator_apply, map_smul]
  module

theorem arbitraryRowAxialRaise_commutator_iff_sum_residual_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target raised : Fin (r + 1)) (hrow : raised < target)
    (k : Fin n) :
    ((arbitraryRowAxialRaise lam target k).comp
          (arbitraryRowAxialRaise lam raised k) -
        (arbitraryRowAxialRaise lam raised k).comp
          (arbitraryRowAxialRaise lam target k) =
        (diamondOmittedRowOperator lam target raised k).comp
          (arbitraryRowAxialRaise lam raised k)) ↔
      (∑ S ∈ ((precedingRows target).erase raised).powerset,
        polarizationPathCoefficient lam target (insert raised S) •
          diamondPairResidual lam target raised k S) = 0 := by
  rw [← sub_eq_zero,
    arbitraryRowAxialRaise_commutator_sub_omitted_eq_sum_residual
      lam target raised hrow k]

end ArbitraryRowSameAxisDiamondFullCommutator

namespace ArbitraryRowSameAxisDiamondGapDifference

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathRecurrence

theorem shiftedRowGap_sub_shiftedRowGap
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (a i j : Fin (r + 1)) (hai : a < i) (hij : i < j)
    (hji : lam j ≤ lam i) (hia : lam i ≤ lam a) :
    shiftedRowGap lam j a - shiftedRowGap lam i a =
      shiftedRowGap lam j i + 1 := by
  have hja : lam j ≤ lam a := hji.trans hia
  have hja_index : 1 ≤ j.val - a.val := by omega
  have hia_index : 1 ≤ i.val - a.val := by omega
  have hji_index : 1 ≤ j.val - i.val := by omega
  unfold shiftedRowGap
  rw [Nat.cast_sub hja, Nat.cast_sub hia, Nat.cast_sub hji,
    Nat.cast_sub hja_index, Nat.cast_sub hia_index,
    Nat.cast_sub hji_index,
    Nat.cast_sub (by omega : a.val ≤ j.val),
    Nat.cast_sub (by omega : a.val ≤ i.val),
    Nat.cast_sub (by omega : i.val ≤ j.val)]
  norm_num
  ring

end ArbitraryRowSameAxisDiamondGapDifference

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowSameAxisDiamondRootCommutator

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator

theorem polarization_axialCoordinate_mul_lowerPolarizationPath_sub
    {r n : ℕ} (a b start : Fin (r + 1)) (k : Fin n)
    (path : List (Fin (r + 1))) (p : PolynomialSpace r n) :
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath path p) -
        MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath path (polarization r n a b p) =
      (if b = start then
        MvPolynomial.X (variableIndex a k) *
          lowerPolarizationPath path p
      else 0) +
        MvPolynomial.X (variableIndex start k) *
          upperPolarizationPathCommutator a b path p := by
  rw [polarization_mul_euler, polarization_X_euler,
    polarization_lowerPolarizationPath_commutator]
  split_ifs <;> ring

def axialCoordinateLowerPath
    {r n : ℕ} (start : Fin (r + 1)) (k : Fin n)
    (path : List (Fin (r + 1))) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X (variableIndex start k))).comp
    (lowerPolarizationPath path)

@[simp] theorem axialCoordinateLowerPath_apply
    {r n : ℕ} (start : Fin (r + 1)) (k : Fin n)
    (path : List (Fin (r + 1))) (p : PolynomialSpace r n) :
    axialCoordinateLowerPath start k path p =
      MvPolynomial.X (variableIndex start k) *
        lowerPolarizationPath path p := rfl

theorem polarization_arbitraryRowAxialRaise_commutator_sum
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) -
        arbitraryRowAxialRaise lam row k (polarization r n a b p) =
      ∑ S ∈ (precedingRows row).powerset,
        polarizationPathCoefficient lam row S •
          ((if b = polarizationPathStart row S then
            MvPolynomial.X (variableIndex a k) *
              lowerPolarizationPath
                ((S.sort (· ≤ ·)) ++ [row]) p
          else 0) +
            MvPolynomial.X
                (variableIndex (polarizationPathStart row S) k) *
              upperPolarizationPathCommutator a b
                ((S.sort (· ≤ ·)) ++ [row]) p) := by
  classical
  rw [arbitraryRowAxialRaise_apply, map_sum,
    arbitraryRowAxialRaise_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul, ← smul_sub,
    polarization_axialCoordinate_mul_lowerPolarizationPath_sub]

end ArbitraryRowSameAxisDiamondRootCommutator

namespace ArbitraryRowSameAxisDiamondSuffixRootCommute

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondRootCommutator

theorem upperPolarizationPathCommutator_eq_zero_of_avoids
    {r n : ℕ} (a b : Fin (r + 1))
    (path : List (Fin (r + 1)))
    (ha : a ∉ path) (hb : b ∉ path) :
    upperPolarizationPathCommutator (n := n) a b path = 0 := by
  induction path with
  | nil => rfl
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          have harest : a ∉ j :: tail := by
            intro h
            exact ha (by simp [h])
          have hbrest : b ∉ j :: tail := by
            intro h
            exact hb (by simp [h])
          have hbjne : b ≠ j := by
            intro h
            subst b
            exact hb (by simp)
          have hiane : i ≠ a := by
            intro h
            subst i
            exact ha (by simp)
          change
            (polarization r n j i).comp
                (upperPolarizationPathCommutator a b (j :: tail)) +
              (if b = j then
                (polarization r n a i).comp
                  (lowerPolarizationPath (j :: tail))
              else 0) -
              (if i = a then
                (polarization r n j b).comp
                  (lowerPolarizationPath (j :: tail))
              else 0) = 0
          rw [ih harest hbrest, if_neg hbjne, if_neg hiane]
          simp

theorem polarization_arbitraryRowAxialRaise_commutator_eq_zero_of_gt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1))
    (ha : row < a) (hb : row < b) (k : Fin n)
    (p : PolynomialSpace r n) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) -
      arbitraryRowAxialRaise lam row k (polarization r n a b p) = 0 := by
  classical
  rw [polarization_arbitraryRowAxialRaise_commutator_sum]
  apply Finset.sum_eq_zero
  intro S hS
  have hsub : S ⊆ precedingRows row := Finset.mem_powerset.mp hS
  have hstart : polarizationPathStart row S ≤ row := by
    by_cases hnon : S.Nonempty
    · exact le_of_lt
        (polarizationPathStart_lt_of_nonempty row S hnon hsub)
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      subst S
      simp
  have hpath :
      ∀ q ∈ ((S.sort (· ≤ ·)) ++ [row]), q ≤ row := by
    intro q hq
    rcases List.mem_append.mp hq with hsorted | hlast
    · exact le_of_lt
        ((mem_precedingRows q row).mp
          (hsub ((Finset.mem_sort (· ≤ ·)).mp hsorted)))
    · have hqrow : q = row := by simpa using hlast
      subst q
      exact le_rfl
  have hnota : a ∉ ((S.sort (· ≤ ·)) ++ [row]) := by
    intro h
    exact (not_lt_of_ge (hpath a h)) ha
  have hnotb : b ∉ ((S.sort (· ≤ ·)) ++ [row]) := by
    intro h
    exact (not_lt_of_ge (hpath b h)) hb
  have hbstart : b ≠ polarizationPathStart row S :=
    ne_of_gt (lt_of_le_of_lt hstart hb)
  rw [if_neg hbstart,
    upperPolarizationPathCommutator_eq_zero_of_avoids
      a b ((S.sort (· ≤ ·)) ++ [row]) hnota hnotb]
  simp

theorem polarization_arbitraryRowAxialRaise_commute_of_gt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1))
    (ha : row < a) (hb : row < b) (k : Fin n)
    (p : PolynomialSpace r n) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) =
      arbitraryRowAxialRaise lam row k (polarization r n a b p) :=
  sub_eq_zero.mp
    (polarization_arbitraryRowAxialRaise_commutator_eq_zero_of_gt
      lam row a b ha hb k p)

theorem lowerPolarizationPath_arbitraryRowAxialRaise_commute_of_gt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (path : List (Fin (r + 1)))
    (hpath : ∀ q ∈ path, row < q)
    (p : PolynomialSpace r n) :
    lowerPolarizationPath path (arbitraryRowAxialRaise lam row k p) =
      arbitraryRowAxialRaise lam row k (lowerPolarizationPath path p) := by
  induction path generalizing p with
  | nil => rfl
  | cons first rest ih =>
      cases rest with
      | nil => rfl
      | cons next tail =>
          have hfirst : row < first := hpath first (by simp)
          have hnext : row < next := hpath next (by simp)
          have hrest : ∀ q ∈ (next :: tail), row < q := by
            intro q hq
            exact hpath q (by simp [hq])
          change
            polarization r n next first
                (lowerPolarizationPath (next :: tail)
                  (arbitraryRowAxialRaise lam row k p)) =
              arbitraryRowAxialRaise lam row k
                (polarization r n next first
                  (lowerPolarizationPath (next :: tail) p))
          rw [ih hrest]
          exact polarization_arbitraryRowAxialRaise_commute_of_gt
            lam row next first hnext hfirst k _

end ArbitraryRowSameAxisDiamondSuffixRootCommute

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondResidualSuffixPartition

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondFullCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondRootCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSuffixRootCommute

def precedingDiamondSubset {r : ℕ}
    (pivot : Fin (r + 1)) (S : Finset (Fin (r + 1))) :
    Finset (Fin (r + 1)) := S.filter (fun a => a < pivot)

def succeedingDiamondSubset {r : ℕ}
    (pivot : Fin (r + 1)) (S : Finset (Fin (r + 1))) :
    Finset (Fin (r + 1)) := S.filter (fun a => pivot < a)

theorem sort_eq_preceding_append_succeeding
    {r : ℕ} (pivot : Fin (r + 1))
    (S : Finset (Fin (r + 1))) (hpivot : pivot ∉ S) :
    S.sort (· ≤ ·) =
      (precedingDiamondSubset pivot S).sort (· ≤ ·) ++
        (succeedingDiamondSubset pivot S).sort (· ≤ ·) := by
  classical
  let L := precedingDiamondSubset pivot S
  let U := succeedingDiamondSubset pivot S
  let path := L.sort (· ≤ ·) ++ U.sort (· ≤ ·)
  have hnodup : path.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.sort_nodup L (· ≤ ·),
      Finset.sort_nodup U (· ≤ ·), ?_⟩
    intro a ha b hb hab
    have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mp ha
    have hbU : b ∈ U := (Finset.mem_sort (· ≤ ·)).mp hb
    have halow : a < pivot := (Finset.mem_filter.mp haL).2
    have hbhigh : pivot < b := (Finset.mem_filter.mp hbU).2
    exact (ne_of_lt (halow.trans hbhigh)) hab
  have hsorted : path.Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨Finset.pairwise_sort L (· ≤ ·),
      Finset.pairwise_sort U (· ≤ ·), ?_⟩
    intro a ha b hb
    have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mp ha
    have hbU : b ∈ U := (Finset.mem_sort (· ≤ ·)).mp hb
    exact le_of_lt
      ((Finset.mem_filter.mp haL).2.trans
        (Finset.mem_filter.mp hbU).2)
  have hfin : path.toFinset = S := by
    ext a
    simp only [path, List.toFinset_append,
      List.mem_toFinset, Finset.mem_union, Finset.mem_sort,
      L, U, precedingDiamondSubset, succeedingDiamondSubset,
      Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩)
      · exact ha
      · exact ha
    · intro ha
      have hne : a ≠ pivot := by
        intro heq
        subst a
        exact hpivot ha
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨ha, hgt⟩
  have hcanonical := (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr hsorted
  simpa [hfin, path, L, U] using hcanonical

theorem sort_insert_eq_preceding_cons_succeeding
    {r : ℕ} (pivot : Fin (r + 1))
    (S : Finset (Fin (r + 1))) (hpivot : pivot ∉ S) :
    (insert pivot S).sort (· ≤ ·) =
      (precedingDiamondSubset pivot S).sort (· ≤ ·) ++
        pivot :: (succeedingDiamondSubset pivot S).sort (· ≤ ·) := by
  classical
  let L := precedingDiamondSubset pivot S
  let U := succeedingDiamondSubset pivot S
  let path := L.sort (· ≤ ·) ++ pivot :: U.sort (· ≤ ·)
  have hnodup : path.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.sort_nodup L (· ≤ ·), ?_, ?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_, Finset.sort_nodup U (· ≤ ·)⟩
      intro h
      have hU : pivot ∈ U := (Finset.mem_sort (· ≤ ·)).mp h
      exact (lt_irrefl pivot) (Finset.mem_filter.mp hU).2
    · intro a ha b hb hab
      have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mp ha
      have halow : a < pivot := (Finset.mem_filter.mp haL).2
      rcases List.mem_cons.mp hb with hb | hb
      · rw [hb] at hab
        exact (ne_of_lt halow) hab
      · have hbU : b ∈ U := (Finset.mem_sort (· ≤ ·)).mp hb
        exact (ne_of_lt (halow.trans (Finset.mem_filter.mp hbU).2)) hab
  have hsorted : path.Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨Finset.pairwise_sort L (· ≤ ·), ?_, ?_⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_, Finset.pairwise_sort U (· ≤ ·)⟩
      intro a ha
      exact le_of_lt (Finset.mem_filter.mp
        ((Finset.mem_sort (· ≤ ·)).mp ha)).2
    · intro a ha b hb
      have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mp ha
      have halow : a < pivot := (Finset.mem_filter.mp haL).2
      rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact halow.le
      · exact le_of_lt
          (halow.trans (Finset.mem_filter.mp
            ((Finset.mem_sort (· ≤ ·)).mp hb)).2)
  have hfin : path.toFinset = insert pivot S := by
    ext a
    simp only [path, List.toFinset_append,
      List.mem_toFinset, Finset.mem_union, List.toFinset_cons,
      Finset.mem_insert, Finset.mem_sort,
      L, U, precedingDiamondSubset, succeedingDiamondSubset,
      Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ha | ⟨ha, _⟩)
      · exact Or.inr ha
      · exact Or.inl ha
      · exact Or.inr ha
    · rintro (rfl | ha)
      · exact Or.inr (Or.inl rfl)
      · have hne : a ≠ pivot := by
          intro heq
          subst a
          exact hpivot ha
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨ha, hlt⟩
        · exact Or.inr (Or.inr ⟨ha, hgt⟩)
  have hcanonical := (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr hsorted
  simpa [hfin, path, L, U] using hcanonical

def omittedDiamondPrefix {r n : ℕ}
    (target : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (front : List (Fin (r + 1))) (next : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  axialCoordinateLowerPath
    (polarizationPathStart target S) k (front ++ [next])

def insertedDiamondPrefix {r n : ℕ}
    (target pivot : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (front : List (Fin (r + 1))) (next : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  (axialCoordinateLowerPath
    (polarizationPathStart target (insert pivot S)) k (front ++ [pivot])).comp
      (polarization r n next pivot)

theorem diamondPathOperator_eq_omittedPrefix_comp_suffix
    {r n : ℕ} (target pivot : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (front : List (Fin (r + 1)))
    (next : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (hsplit : (S.sort (· ≤ ·)) ++ [target] = front ++ next :: tail) :
    diamondPathOperator target k S =
      (omittedDiamondPrefix target k S front next).comp
        (lowerPolarizationPath (next :: tail)) := by
  apply LinearMap.ext
  intro p
  simp only [diamondPathOperator_apply, omittedDiamondPrefix,
    axialCoordinateLowerPath_apply, LinearMap.comp_apply]
  rw [hsplit, lowerPolarizationPath_append_cons_apply]

theorem diamondPathOperator_eq_insertedPrefix_comp_suffix
    {r n : ℕ} (target pivot : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (front : List (Fin (r + 1)))
    (next : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (hsplit : ((insert pivot S).sort (· ≤ ·)) ++ [target] =
      front ++ pivot :: next :: tail) :
    diamondPathOperator target k (insert pivot S) =
      (insertedDiamondPrefix target pivot k S front next).comp
        (lowerPolarizationPath (next :: tail)) := by
  apply LinearMap.ext
  intro p
  simp only [diamondPathOperator_apply, insertedDiamondPrefix,
    axialCoordinateLowerPath_apply, LinearMap.comp_apply]
  rw [hsplit,
    lowerPolarizationPath_append_cons_apply front pivot (next :: tail)]
  rfl

def diamondPrefixResidual {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target pivot : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (front : List (Fin (r + 1))) (next : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  let Z := arbitraryRowAxialRaise lam pivot k
  let omitted := omittedDiamondPrefix target k S front next
  let inserted := insertedDiamondPrefix target pivot k S front next
  ((inserted.comp Z - Z.comp inserted) -
    shiftedRowGap lam target pivot •
      (omitted.comp Z - Z.comp omitted)) - omitted.comp Z

theorem diamondPairResidual_eq_prefix_comp_suffix
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target pivot : Fin (r + 1)) (hpivot : pivot < target) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (front : List (Fin (r + 1)))
    (next : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (homit : (S.sort (· ≤ ·)) ++ [target] = front ++ next :: tail)
    (hinsert : ((insert pivot S).sort (· ≤ ·)) ++ [target] =
      front ++ pivot :: next :: tail)
    (hnext : pivot < next)
    (htail : ∀ a ∈ tail, pivot < a) :
    diamondPairResidual lam target pivot k S =
      (diamondPrefixResidual lam target pivot k S front next).comp
        (lowerPolarizationPath (next :: tail)) := by
  let suffix : PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
    lowerPolarizationPath (next :: tail)
  let Z : PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
    arbitraryRowAxialRaise lam pivot k
  have hcomm : suffix.comp Z = Z.comp suffix := by
    apply LinearMap.ext
    intro p
    exact lowerPolarizationPath_arbitraryRowAxialRaise_commute_of_gt
      lam pivot k (next :: tail)
      (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hnext
        · exact htail a ha)
      p
  rw [diamondPairResidual,
    diamondPathOperator_eq_omittedPrefix_comp_suffix
      target pivot k S front next tail homit,
    diamondPathOperator_eq_insertedPrefix_comp_suffix
      target pivot k S front next tail hinsert]
  change
    ((((insertedDiamondPrefix target pivot k S front next).comp suffix).comp Z -
      Z.comp ((insertedDiamondPrefix target pivot k S front next).comp suffix)) -
      shiftedRowGap lam target pivot •
        (((omittedDiamondPrefix target k S front next).comp suffix).comp Z -
          Z.comp ((omittedDiamondPrefix target k S front next).comp suffix))) -
        ((omittedDiamondPrefix target k S front next).comp suffix).comp Z =
      (diamondPrefixResidual lam target pivot k S front next).comp suffix
  simp only [diamondPrefixResidual, LinearMap.sub_comp,
    LinearMap.smul_comp, LinearMap.comp_assoc, hcomm]
  rfl

end ArbitraryRowSameAxisDiamondResidualSuffixPartition

namespace ArbitraryRowSameAxisDiamondSpectralPath

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonLastRoot
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondGapDifference

def spectralPathCoeff {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (pivot : Fin (r + 1))
    (t : ℝ) (S : Finset (Fin (r + 1))) : ℝ :=
  (-1 : ℝ) ^ S.card *
    ∏ a ∈ precedingRows pivot \ S, (shiftedRowGap lam pivot a + t)

def spectralPathOperator {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (pivot target : Fin (r + 1)) (k : Fin n) (t : ℝ) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ S ∈ (precedingRows pivot).powerset,
    spectralPathCoeff lam pivot t S • diamondPathOperator target k S

@[simp] theorem spectralPathOperator_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (pivot target : Fin (r + 1)) (k : Fin n) (t : ℝ)
    (p : PolynomialSpace r n) :
    spectralPathOperator lam pivot target k t p =
      ∑ S ∈ (precedingRows pivot).powerset,
        spectralPathCoeff lam pivot t S • diamondPathOperator target k S p := by
  simp [spectralPathOperator]

@[simp] theorem spectralPathCoeff_zero {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (pivot : Fin (r + 1))
    (S : Finset (Fin (r + 1))) :
    spectralPathCoeff lam pivot 0 S =
      polarizationPathCoefficient lam pivot S := by
  simp [spectralPathCoeff, polarizationPathCoefficient]

@[simp] theorem spectralPathOperator_self_zero {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (pivot : Fin (r + 1)) (k : Fin n) :
    spectralPathOperator lam pivot pivot k 0 =
      arbitraryRowAxialRaise lam pivot k := by
  simp [spectralPathOperator, arbitraryRowAxialRaise,
    diamondPathOperator]

theorem spectralPathCoeff_insert {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (pivot a : Fin (r + 1)) (t : ℝ)
    (S : Finset (Fin (r + 1)))
    (ha : a < pivot) (haS : a ∉ S) :
    spectralPathCoeff lam pivot t S =
      -(shiftedRowGap lam pivot a + t) *
        spectralPathCoeff lam pivot t (insert a S) := by
  classical
  have hamem : a ∈ precedingRows pivot \ S := by
    simp [ha, haS]
  have hprod := Finset.mul_prod_erase
    (precedingRows pivot \ S)
      (fun b => shiftedRowGap lam pivot b + t) hamem
  have hdiff : precedingRows pivot \ insert a S =
      (precedingRows pivot \ S).erase a :=
    Finset.sdiff_insert (precedingRows pivot) S a
  unfold spectralPathCoeff
  rw [Finset.card_insert_of_notMem haS, hdiff, pow_succ, ← hprod]
  ring

@[simp] theorem spectralPathOperator_zero_pivot {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target : Fin (r + 1)) (k : Fin n) (t : ℝ) :
    spectralPathOperator lam 0 target k t =
      LinearMap.mulLeft ℝ (MvPolynomial.X (variableIndex target k)) := by
  have hpre : precedingRows (0 : Fin (r + 1)) = ∅ := by
    ext a
    simp
  simp [spectralPathOperator, hpre, spectralPathCoeff,
    diamondPathOperator, polarizationPathStart, lowerPolarizationPath]

theorem shiftedRowGap_succ_eq_add_predecessor {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (a : Fin r) (b : Fin (r + 1)) (hb : b < a.castSucc) :
    shiftedRowGap lam a.succ b =
      shiftedRowGap lam a.castSucc b +
        shiftedRowGap lam a.succ a.castSucc + 1 := by
  have hstep : a.castSucc < a.succ := by
    change a.val < a.val + 1
    omega
  have hgap := shiftedRowGap_sub_shiftedRowGap
    lam b a.castSucc a.succ hb hstep
      (hdom hstep.le) (hdom hb.le)
  linarith

theorem spectralPathCoeff_succ_insert_predecessor {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (a : Fin r) (t : ℝ) (S : Finset (Fin (r + 1)))
    (hS : S ⊆ precedingRows a.castSucc) :
    spectralPathCoeff lam a.succ t (insert a.castSucc S) =
      -spectralPathCoeff lam a.castSucc
        (t + shiftedRowGap lam a.succ a.castSucc + 1) S := by
  classical
  have hnot : a.castSucc ∉ S := by
    intro ha
    exact (lt_irrefl a.castSucc)
      ((mem_precedingRows a.castSucc a.castSucc).mp (hS ha))
  have hdiff :
      precedingRows a.succ \ insert a.castSucc S =
        precedingRows a.castSucc \ S := by
    rw [precedingRows_succ a]
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hb | hb, hnotb⟩
      · exact False.elim (hnotb (Or.inl hb))
      · exact ⟨hb, fun h => hnotb (Or.inr h)⟩
    · rintro ⟨hb, hbS⟩
      exact ⟨Or.inr hb, by
        rintro (rfl | hb')
        · exact (lt_irrefl a.castSucc)
            ((mem_precedingRows a.castSucc a.castSucc).mp hb)
        · exact hbS hb'⟩
  have hprod :
      (∏ b ∈ precedingRows a.castSucc \ S,
        (shiftedRowGap lam a.succ b + t)) =
      ∏ b ∈ precedingRows a.castSucc \ S,
        (shiftedRowGap lam a.castSucc b +
          (t + shiftedRowGap lam a.succ a.castSucc + 1)) := by
    apply Finset.prod_congr rfl
    intro b hb
    rw [shiftedRowGap_succ_eq_add_predecessor
      lam hdom a b
        ((mem_precedingRows b a.castSucc).mp
          (Finset.mem_sdiff.mp hb).1)]
    ring
  unfold spectralPathCoeff
  rw [Finset.card_insert_of_notMem hnot, hdiff, hprod, pow_succ]
  ring

theorem spectralPathCoeff_succ_of_preceding {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (a : Fin r) (t : ℝ) (S : Finset (Fin (r + 1)))
    (hS : S ⊆ precedingRows a.castSucc) :
    spectralPathCoeff lam a.succ t S =
      (shiftedRowGap lam a.succ a.castSucc + t) *
        spectralPathCoeff lam a.castSucc
          (t + shiftedRowGap lam a.succ a.castSucc + 1) S := by
  have hnot : a.castSucc ∉ S := by
    intro ha
    exact (lt_irrefl a.castSucc)
      ((mem_precedingRows a.castSucc a.castSucc).mp (hS ha))
  have hstep : a.castSucc < a.succ := by
    change a.val < a.val + 1
    omega
  rw [spectralPathCoeff_insert lam a.succ a.castSucc t S hstep hnot,
    spectralPathCoeff_succ_insert_predecessor lam hdom a t S hS]
  ring

theorem diamondPathOperator_insert_predecessor {r n : ℕ}
    (a : Fin r) (target : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (hS : S ⊆ precedingRows a.castSucc) :
    diamondPathOperator target k (insert a.castSucc S) =
      (diamondPathOperator a.castSucc k S).comp
        (polarization r n target a.castSucc) := by
  classical
  have hstart :
      polarizationPathStart target (insert a.castSucc S) =
        polarizationPathStart a.castSucc S := by
    by_cases hnon : S.Nonempty
    · rw [polarizationPathStart,
        dif_pos (S.insert_nonempty a.castSucc),
        polarizationPathStart, dif_pos hnon,
        Finset.min'_insert a.castSucc S hnon]
      apply min_eq_right
      exact le_of_lt ((mem_precedingRows (S.min' hnon) a.castSucc).mp
        (hS (Finset.min'_mem S hnon)))
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      simp [hempty, polarizationPathStart]
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, diamondPathOperator_apply]
  rw [sort_insert_last_of_preceding a S hS, hstart]
  simp only [List.append_assoc, List.singleton_append]
  rw [lowerPolarizationPath_append_cons_apply
    (S.sort (· ≤ ·)) a.castSucc [target] p]
  rfl

theorem spectralPathOperator_succ {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (a : Fin r) (target : Fin (r + 1))
    (k : Fin n) (t : ℝ) :
    spectralPathOperator lam a.succ target k t =
      (shiftedRowGap lam a.succ a.castSucc + t) •
        spectralPathOperator lam a.castSucc target k
          (t + shiftedRowGap lam a.succ a.castSucc + 1) -
      (spectralPathOperator lam a.castSucc a.castSucc k
        (t + shiftedRowGap lam a.succ a.castSucc + 1)).comp
          (polarization r n target a.castSucc) := by
  classical
  apply LinearMap.ext
  intro p
  rw [spectralPathOperator_apply, precedingRows_succ a,
    Finset.sum_powerset_insert (by simp)]
  have hfirst :
      (∑ S ∈ (precedingRows a.castSucc).powerset,
        spectralPathCoeff lam a.succ t S •
          diamondPathOperator target k S p) =
        (shiftedRowGap lam a.succ a.castSucc + t) •
          spectralPathOperator lam a.castSucc target k
            (t + shiftedRowGap lam a.succ a.castSucc + 1) p := by
    rw [spectralPathOperator_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [spectralPathCoeff_succ_of_preceding
      lam hdom a t S (Finset.mem_powerset.mp hS), mul_smul]
  have hsecond :
      (∑ S ∈ (precedingRows a.castSucc).powerset,
        spectralPathCoeff lam a.succ t (insert a.castSucc S) •
          diamondPathOperator target k (insert a.castSucc S) p) =
        -(spectralPathOperator lam a.castSucc a.castSucc k
          (t + shiftedRowGap lam a.succ a.castSucc + 1)
            (polarization r n target a.castSucc p)) := by
    rw [spectralPathOperator_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    rw [spectralPathCoeff_succ_insert_predecessor
      lam hdom a t S (Finset.mem_powerset.mp hS),
      diamondPathOperator_insert_predecessor
        a target k S (Finset.mem_powerset.mp hS)]
    simp
  rw [hfirst, hsecond]
  simp [LinearMap.smul_apply, LinearMap.comp_apply, sub_eq_add_neg]

end ArbitraryRowSameAxisDiamondSpectralPath

namespace ArbitraryRowSameAxisDiamondSuffixCoefficientFactor

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondGapDifference
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondResidualSuffixPartition
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath

theorem diamondSubset_eq_preceding_union_succeeding
    {r : ℕ} (pivot : Fin (r + 1))
    (S : Finset (Fin (r + 1))) (hpivot : pivot ∉ S) :
    S = precedingDiamondSubset pivot S ∪ succeedingDiamondSubset pivot S := by
  ext a
  simp only [Finset.mem_union, precedingDiamondSubset, succeedingDiamondSubset,
    Finset.mem_filter]
  constructor
  · intro ha
    have hne : a ≠ pivot := by
      intro heq
      subst a
      exact hpivot ha
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨ha, hlt⟩
    · exact Or.inr ⟨ha, hgt⟩
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩)
    · exact ha
    · exact ha

def diamondSucceedingRows {r : ℕ}
    (target pivot : Fin (r + 1)) : Finset (Fin (r + 1)) :=
  (precedingRows target).filter (fun a => pivot < a)

@[simp] theorem mem_diamondSucceedingRows {r : ℕ}
    (target pivot a : Fin (r + 1)) :
    a ∈ diamondSucceedingRows target pivot ↔ a < target ∧ pivot < a := by
  simp [diamondSucceedingRows]

theorem diamondOmittedRows_eq_preceding_union_succeeding
    {r : ℕ} (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (S : Finset (Fin (r + 1))) :
    precedingRows target \ insert pivot S =
      (precedingRows pivot \ precedingDiamondSubset pivot S) ∪
        (diamondSucceedingRows target pivot \
          succeedingDiamondSubset pivot S) := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
    mem_precedingRows, mem_diamondSucceedingRows,
    precedingDiamondSubset, succeedingDiamondSubset, Finset.mem_filter]
  constructor
  · rintro ⟨hatarget, hnot⟩
    have hne : a ≠ pivot := by
      intro heq
      exact hnot (Or.inl heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, fun ha => hnot (Or.inr ha.1)⟩
    · exact Or.inr ⟨⟨hatarget, hgt⟩, fun ha => hnot (Or.inr ha.1)⟩
  · rintro (⟨halow, hnot⟩ | ⟨⟨hatarget, hahigh⟩, hnot⟩)
    · refine ⟨halow.trans hpivot, ?_⟩
      rintro (heq | haS)
      · exact (ne_of_lt halow) heq
      · exact hnot ⟨haS, halow⟩
    · refine ⟨hatarget, ?_⟩
      rintro (heq | haS)
      · exact (ne_of_gt hahigh) heq
      · exact hnot ⟨haS, hahigh⟩

def upperDiamondPathCoefficient {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target pivot : Fin (r + 1))
    (S : Finset (Fin (r + 1))) : ℝ :=
  (-1 : ℝ) ^ (succeedingDiamondSubset pivot S).card *
    ∏ a ∈ diamondSucceedingRows target pivot \
      succeedingDiamondSubset pivot S, shiftedRowGap lam target a

theorem shiftedRowGap_target_eq_pivot_add_spectralShift
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (target pivot a : Fin (r + 1))
    (hpivot : pivot < target) (ha : a < pivot) :
    shiftedRowGap lam target a =
      shiftedRowGap lam pivot a + (shiftedRowGap lam target pivot + 1) := by
  have hgap := shiftedRowGap_sub_shiftedRowGap lam a pivot target ha hpivot
    (hdom hpivot.le) (hdom ha.le)
  linarith

theorem polarizationPathCoefficient_insert_pivot_factor
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (S : Finset (Fin (r + 1))) (hS : pivot ∉ S) :
    polarizationPathCoefficient lam target (insert pivot S) =
      -upperDiamondPathCoefficient lam target pivot S *
        spectralPathCoeff lam pivot
          (shiftedRowGap lam target pivot + 1)
          (precedingDiamondSubset pivot S) := by
  classical
  let lower := precedingDiamondSubset pivot S
  let upper := succeedingDiamondSubset pivot S
  have hdisjoint : Disjoint lower upper := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (not_lt_of_ge (Finset.mem_filter.mp hb).2.le)
      (Finset.mem_filter.mp ha).2
  have hcard : S.card = lower.card + upper.card := by
    rw [diamondSubset_eq_preceding_union_succeeding pivot S hS,
      Finset.card_union_of_disjoint hdisjoint]
  have hblocks :
      Disjoint (precedingRows pivot \ lower)
        (diamondSucceedingRows target pivot \ upper) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have halow : a < pivot :=
      (mem_precedingRows a pivot).mp (Finset.mem_sdiff.mp ha).1
    have hahigh : pivot < a :=
      (mem_diamondSucceedingRows target pivot a).mp
        (Finset.mem_sdiff.mp hb).1 |>.2
    exact (not_lt_of_ge hahigh.le) halow
  have hprod :
      (∏ a ∈ precedingRows target \ insert pivot S,
        shiftedRowGap lam target a) =
        (∏ a ∈ precedingRows pivot \ lower,
          (shiftedRowGap lam pivot a +
            (shiftedRowGap lam target pivot + 1))) *
          (∏ a ∈ diamondSucceedingRows target pivot \ upper,
            shiftedRowGap lam target a) := by
    rw [diamondOmittedRows_eq_preceding_union_succeeding
      target pivot hpivot S, Finset.prod_union hblocks]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    exact shiftedRowGap_target_eq_pivot_add_spectralShift
      lam hdom target pivot a hpivot
        ((mem_precedingRows a pivot).mp (Finset.mem_sdiff.mp ha).1)
  unfold polarizationPathCoefficient upperDiamondPathCoefficient spectralPathCoeff
  rw [Finset.card_insert_of_notMem hS, hcard, pow_add, pow_add, hprod]
  ring

end ArbitraryRowSameAxisDiamondSuffixCoefficientFactor

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondSuffixSummation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondFullCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondResidualSuffixPartition
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondRootCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSuffixCoefficientFactor

theorem sum_powerset_disjoint_union
    {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (lower upper : Finset α) (hdisjoint : Disjoint lower upper)
    (f : Finset α → M) :
    (∑ S ∈ (lower ∪ upper).powerset, f S) =
      ∑ U ∈ upper.powerset,
        ∑ L ∈ lower.powerset, f (L ∪ U) := by
  classical
  rw [← Finset.sum_product upper.powerset lower.powerset
    (fun z => f (z.2 ∪ z.1))]
  apply Finset.sum_bij
    (fun S _ => (S ∩ upper, S ∩ lower))
  · intro S _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro S hS T hT heq
    have hu : S ∩ upper = T ∩ upper := congrArg Prod.fst heq
    have hl : S ∩ lower = T ∩ lower := congrArg Prod.snd heq
    have hsubS : S ⊆ lower ∪ upper := Finset.mem_powerset.mp hS
    have hsubT : T ⊆ lower ∪ upper := Finset.mem_powerset.mp hT
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp (hsubS ha) with halow | haup
      · have ha' : a ∈ S ∩ lower := Finset.mem_inter.mpr ⟨ha, halow⟩
        rw [hl] at ha'
        exact (Finset.mem_inter.mp ha').1
      · have ha' : a ∈ S ∩ upper := Finset.mem_inter.mpr ⟨ha, haup⟩
        rw [hu] at ha'
        exact (Finset.mem_inter.mp ha').1
    · intro ha
      rcases Finset.mem_union.mp (hsubT ha) with halow | haup
      · have ha' : a ∈ T ∩ lower := Finset.mem_inter.mpr ⟨ha, halow⟩
        rw [← hl] at ha'
        exact (Finset.mem_inter.mp ha').1
      · have ha' : a ∈ T ∩ upper := Finset.mem_inter.mpr ⟨ha, haup⟩
        rw [← hu] at ha'
        exact (Finset.mem_inter.mp ha').1
  · rintro ⟨U, L⟩ hUL
    have hU : U ⊆ upper :=
      Finset.mem_powerset.mp (Finset.mem_product.mp hUL).1
    have hL : L ⊆ lower :=
      Finset.mem_powerset.mp (Finset.mem_product.mp hUL).2
    refine ⟨L ∪ U, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union_left _ (hL ha)
      · exact Finset.mem_union_right _ (hU ha)
    · apply Prod.ext
      · change (L ∪ U) ∩ upper = U
        ext a
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨ha, haup⟩
          rcases Finset.mem_union.mp ha with halow | haU
          · exact False.elim
              ((Finset.disjoint_left.mp hdisjoint (hL halow)) haup)
          · exact haU
        · intro ha
          exact ⟨Finset.mem_union_right _ ha, hU ha⟩
      · change (L ∪ U) ∩ lower = L
        ext a
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨ha, halow⟩
          rcases Finset.mem_union.mp ha with haL | haup
          · exact haL
          · exact False.elim
              ((Finset.disjoint_left.mp hdisjoint halow) (hU haup))
        · intro ha
          exact ⟨Finset.mem_union_left _ ha, hL ha⟩
  · intro S hS
    congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro ha
      rcases Finset.mem_union.mp ((Finset.mem_powerset.mp hS) ha) with
        halow | haup
      · exact Or.inl ⟨ha, halow⟩
      · exact Or.inr ⟨ha, haup⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩)
      · exact ha
      · exact ha

theorem precedingRows_erase_pivot_eq_union
    {r : ℕ} (target pivot : Fin (r + 1)) (hpivot : pivot < target) :
    (precedingRows target).erase pivot =
      precedingRows pivot ∪ diamondSucceedingRows target pivot := by
  ext a
  simp only [Finset.mem_erase, Finset.mem_union,
    mem_precedingRows, mem_diamondSucceedingRows]
  constructor
  · rintro ⟨hne, hatarget⟩
    rcases lt_or_gt_of_ne hne with hlow | hhigh
    · exact Or.inl hlow
    · exact Or.inr ⟨hatarget, hhigh⟩
  · rintro (hlow | ⟨hatarget, hhigh⟩)
    · exact ⟨ne_of_lt hlow, hlow.trans hpivot⟩
    · exact ⟨ne_of_gt hhigh, hatarget⟩

theorem precedingRows_disjoint_diamondSucceedingRows
    {r : ℕ} (target pivot : Fin (r + 1)) :
    Disjoint (precedingRows pivot)
      (diamondSucceedingRows target pivot) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (not_lt_of_ge
    ((mem_diamondSucceedingRows target pivot a).mp hb).2.le)
      ((mem_precedingRows a pivot).mp ha)

theorem precedingDiamondSubset_union
    {r : ℕ} (target pivot : Fin (r + 1))
    (L U : Finset (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot) :
    precedingDiamondSubset pivot (L ∪ U) = L := by
  ext a
  simp only [precedingDiamondSubset, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨haL | haU, hlow⟩
    · exact haL
    · exact False.elim ((not_lt_of_ge
        ((mem_diamondSucceedingRows target pivot a).mp (hU haU)).2.le) hlow)
  · intro ha
    exact ⟨Or.inl ha, (mem_precedingRows a pivot).mp (hL ha)⟩

theorem succeedingDiamondSubset_union
    {r : ℕ} (target pivot : Fin (r + 1))
    (L U : Finset (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot) :
    succeedingDiamondSubset pivot (L ∪ U) = U := by
  ext a
  simp only [succeedingDiamondSubset, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨haL | haU, hhigh⟩
    · exact False.elim ((not_lt_of_ge hhigh.le)
        ((mem_precedingRows a pivot).mp (hL haL)))
    · exact haU
  · intro ha
    exact ⟨Or.inr ha,
      ((mem_diamondSucceedingRows target pivot a).mp (hU ha)).2⟩

theorem pivot_not_mem_preceding_union_succeeding
    {r : ℕ} (target pivot : Fin (r + 1))
    (L U : Finset (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot) :
    pivot ∉ L ∪ U := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact (lt_irrefl pivot)
      ((mem_precedingRows pivot pivot).mp (hL h))
  · exact (lt_irrefl pivot)
      ((mem_diamondSucceedingRows target pivot pivot).mp (hU h)).2

theorem polarizationPathCoefficient_insert_union_factor
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (L U : Finset (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot) :
    polarizationPathCoefficient lam target (insert pivot (L ∪ U)) =
      -upperDiamondPathCoefficient lam target pivot U *
        spectralPathCoeff lam pivot
          (shiftedRowGap lam target pivot + 1) L := by
  rw [polarizationPathCoefficient_insert_pivot_factor
    lam hdom target pivot hpivot (L ∪ U)
      (pivot_not_mem_preceding_union_succeeding
        target pivot L U hL hU),
    precedingDiamondSubset_union target pivot L U hL hU]
  congr 2
  unfold upperDiamondPathCoefficient
  have hupper : succeedingDiamondSubset pivot (L ∪ U) = U :=
    succeedingDiamondSubset_union target pivot L U hL hU
  have hself : succeedingDiamondSubset pivot U = U := by
    ext a
    simp only [succeedingDiamondSubset, Finset.mem_filter]
    constructor
    · exact And.left
    · intro ha
      exact ⟨ha,
        ((mem_diamondSucceedingRows target pivot a).mp (hU ha)).2⟩
  rw [hupper, hself]

def diamondUpperSuffixNext {r : ℕ}
    (target : Fin (r + 1)) (U : Finset (Fin (r + 1))) : Fin (r + 1) :=
  ((U.sort (· ≤ ·)) ++ [target]).headD target

def diamondUpperSuffixTail {r : ℕ}
    (target : Fin (r + 1)) (U : Finset (Fin (r + 1))) :
    List (Fin (r + 1)) :=
  ((U.sort (· ≤ ·)) ++ [target]).tail

theorem upperDiamondSuffix_eq_next_cons_tail
    {r : ℕ} (target : Fin (r + 1))
    (U : Finset (Fin (r + 1))) :
    (U.sort (· ≤ ·)) ++ [target] =
      diamondUpperSuffixNext target U :: diamondUpperSuffixTail target U := by
  have hnon : (U.sort (· ≤ ·)) ++ [target] ≠ [] := by
    intro h
    have hmem : target ∈ (U.sort (· ≤ ·)) ++ [target] := by simp
    rw [h] at hmem
    simp at hmem
  unfold diamondUpperSuffixNext diamondUpperSuffixTail
  cases hpath : (U.sort (· ≤ ·)) ++ [target] with
  | nil => exact False.elim (hnon hpath)
  | cons a tail => simp

theorem polarizationPathStart_union_eq_lower_next
    {r : ℕ} (target pivot next : Fin (r + 1))
    (L U : Finset (Fin (r + 1))) (tail : List (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot)
    (hupper : (U.sort (· ≤ ·)) ++ [target] = next :: tail) :
    polarizationPathStart target (L ∪ U) =
      polarizationPathStart next L := by
  have hnot := pivot_not_mem_preceding_union_succeeding
    target pivot L U hL hU
  rw [← sort_headD_eq_polarizationPathStart target (L ∪ U),
    sort_eq_preceding_append_succeeding pivot (L ∪ U) hnot,
    precedingDiamondSubset_union target pivot L U hL hU,
    succeedingDiamondSubset_union target pivot L U hL hU,
    ← sort_headD_eq_polarizationPathStart next L]
  cases hlower : L.sort (· ≤ ·) with
  | nil =>
      simp only [List.nil_append, List.headD_nil]
      have hhead :
          (U.sort (· ≤ ·)).headD target =
            ((U.sort (· ≤ ·)) ++ [target]).headD target := by
        cases U.sort (· ≤ ·) <;> rfl
      rw [hhead, hupper]
      rfl
  | cons a rest => simp

theorem polarizationPathStart_insert_union_eq_lower_pivot
    {r : ℕ} (target pivot : Fin (r + 1))
    (L U : Finset (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot) :
    polarizationPathStart target (insert pivot (L ∪ U)) =
      polarizationPathStart pivot L := by
  have hnot := pivot_not_mem_preceding_union_succeeding
    target pivot L U hL hU
  rw [← sort_headD_eq_polarizationPathStart target (insert pivot (L ∪ U)),
    sort_insert_eq_preceding_cons_succeeding pivot (L ∪ U) hnot,
    precedingDiamondSubset_union target pivot L U hL hU,
    succeedingDiamondSubset_union target pivot L U hL hU,
    ← sort_headD_eq_polarizationPathStart pivot L]
  cases hlower : L.sort (· ≤ ·) <;> simp

theorem omittedDiamondPrefix_union_eq_lowerPath
    {r n : ℕ} (target pivot next : Fin (r + 1)) (k : Fin n)
    (L U : Finset (Fin (r + 1))) (tail : List (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot)
    (hupper : (U.sort (· ≤ ·)) ++ [target] = next :: tail) :
    omittedDiamondPrefix target k (L ∪ U)
        (L.sort (· ≤ ·)) next =
      diamondPathOperator next k L := by
  unfold omittedDiamondPrefix diamondPathOperator axialCoordinateLowerPath
  rw [polarizationPathStart_union_eq_lower_next
    target pivot next L U tail hL hU hupper]

theorem insertedDiamondPrefix_union_eq_lowerPath_comp_root
    {r n : ℕ} (target pivot next : Fin (r + 1)) (k : Fin n)
    (L U : Finset (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot) :
    insertedDiamondPrefix target pivot k (L ∪ U)
        (L.sort (· ≤ ·)) next =
      (diamondPathOperator pivot k L).comp
        (polarization r n next pivot) := by
  unfold insertedDiamondPrefix diamondPathOperator axialCoordinateLowerPath
  rw [polarizationPathStart_insert_union_eq_lower_pivot
    target pivot L U hL hU]

def localSpectralDiamondResidual {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target pivot next : Fin (r + 1)) (k : Fin n)
    (L : Finset (Fin (r + 1))) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  let Z := arbitraryRowAxialRaise lam pivot k
  let omitted := diamondPathOperator next k L
  let inserted := (diamondPathOperator pivot k L).comp
    (polarization r n next pivot)
  ((inserted.comp Z - Z.comp inserted) -
    shiftedRowGap lam target pivot •
      (omitted.comp Z - Z.comp omitted)) - omitted.comp Z

def spectralDiamondPrefixResidual {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target pivot next : Fin (r + 1)) (k : Fin n) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  let h := shiftedRowGap lam target pivot
  let Z := arbitraryRowAxialRaise lam pivot k
  let diagonal := spectralPathOperator lam pivot pivot k (h + 1)
  let offdiagonal := spectralPathOperator lam pivot next k (h + 1)
  (((diagonal.comp (polarization r n next pivot)).comp Z -
      Z.comp (diagonal.comp (polarization r n next pivot))) -
    h • (offdiagonal.comp Z - Z.comp offdiagonal)) -
      offdiagonal.comp Z

def spectralDiamondResidualTransform {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (target pivot next : Fin (r + 1)) (k : Fin n) :
    ((PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n) ×
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)) →ₗ[ℝ]
        (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n) :=
  let E := PolynomialSpace r n
  let Z := arbitraryRowAxialRaise lam pivot k
  let rightRoot : (E →ₗ[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E) :=
    LinearMap.lcomp ℝ E (polarization r n next pivot)
  let rightZ : (E →ₗ[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E) :=
    LinearMap.lcomp ℝ E Z
  let leftZ : (E →ₗ[ℝ] E) →ₗ[ℝ] (E →ₗ[ℝ] E) :=
    LinearMap.compRight ℝ Z
  let comm := rightZ - leftZ
  ((comm.comp rightRoot).comp (LinearMap.fst ℝ (E →ₗ[ℝ] E) (E →ₗ[ℝ] E))) -
    (((shiftedRowGap lam target pivot • comm + rightZ)).comp
      (LinearMap.snd ℝ (E →ₗ[ℝ] E) (E →ₗ[ℝ] E)))

@[simp] theorem spectralDiamondResidualTransform_apply
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target pivot next : Fin (r + 1)) (k : Fin n)
    (A B : PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n) :
    spectralDiamondResidualTransform lam target pivot next k (A, B) =
      ((((A.comp (polarization r n next pivot)).comp
          (arbitraryRowAxialRaise lam pivot k) -
        (arbitraryRowAxialRaise lam pivot k).comp
          (A.comp (polarization r n next pivot))) -
        shiftedRowGap lam target pivot •
          (B.comp (arbitraryRowAxialRaise lam pivot k) -
            (arbitraryRowAxialRaise lam pivot k).comp B)) -
        B.comp (arbitraryRowAxialRaise lam pivot k)) := by
  unfold spectralDiamondResidualTransform
  simp only [LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.compRight_apply]
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.lcomp_apply]
  module

theorem sum_spectralLocalDiamondResidual_eq_spectralPrefix
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target pivot next : Fin (r + 1)) (k : Fin n) :
    (∑ L ∈ (precedingRows pivot).powerset,
      spectralPathCoeff lam pivot (shiftedRowGap lam target pivot + 1) L •
        localSpectralDiamondResidual lam target pivot next k L) =
      spectralDiamondPrefixResidual lam target pivot next k := by
  let T := spectralDiamondResidualTransform lam target pivot next k
  let path (L : Finset (Fin (r + 1))) :
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n) ×
        (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n) :=
    (diamondPathOperator pivot k L, diamondPathOperator next k L)
  have hlocal (L : Finset (Fin (r + 1))) :
      T (path L) =
        localSpectralDiamondResidual lam target pivot next k L := by
    unfold T path localSpectralDiamondResidual
    exact spectralDiamondResidualTransform_apply lam target pivot next k
      (diamondPathOperator pivot k L) (diamondPathOperator next k L)
  have hsum :
      (∑ L ∈ (precedingRows pivot).powerset,
        spectralPathCoeff lam pivot (shiftedRowGap lam target pivot + 1) L •
          localSpectralDiamondResidual lam target pivot next k L) =
        T (∑ L ∈ (precedingRows pivot).powerset,
          spectralPathCoeff lam pivot (shiftedRowGap lam target pivot + 1) L •
            path L) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro L _
    rw [map_smul, hlocal]
  rw [hsum]
  have hpair :
      (∑ L ∈ (precedingRows pivot).powerset,
        spectralPathCoeff lam pivot (shiftedRowGap lam target pivot + 1) L •
          path L) =
        (spectralPathOperator lam pivot pivot k
          (shiftedRowGap lam target pivot + 1),
          spectralPathOperator lam pivot next k
            (shiftedRowGap lam target pivot + 1)) := by
    apply Prod.ext
    · simp [path, spectralPathOperator, Prod.fst_sum]
    · simp [path, spectralPathOperator, Prod.snd_sum]
  rw [hpair]
  unfold T spectralDiamondPrefixResidual
  exact spectralDiamondResidualTransform_apply lam target pivot next k
    (spectralPathOperator lam pivot pivot k
      (shiftedRowGap lam target pivot + 1))
    (spectralPathOperator lam pivot next k
      (shiftedRowGap lam target pivot + 1))

theorem diamondPairResidual_union_eq_local_comp_suffix
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target pivot next : Fin (r + 1)) (hpivot : pivot < target)
    (k : Fin n) (L U : Finset (Fin (r + 1)))
    (tail : List (Fin (r + 1)))
    (hL : L ⊆ precedingRows pivot)
    (hU : U ⊆ diamondSucceedingRows target pivot)
    (hupper : (U.sort (· ≤ ·)) ++ [target] = next :: tail) :
    diamondPairResidual lam target pivot k (L ∪ U) =
      (localSpectralDiamondResidual lam target pivot next k L).comp
        (lowerPolarizationPath (next :: tail)) := by
  have hnot := pivot_not_mem_preceding_union_succeeding
    target pivot L U hL hU
  have hsorted :
      ((L ∪ U).sort (· ≤ ·)) ++ [target] =
        (L.sort (· ≤ ·)) ++ next :: tail := by
    rw [sort_eq_preceding_append_succeeding pivot (L ∪ U) hnot,
      precedingDiamondSubset_union target pivot L U hL hU,
      succeedingDiamondSubset_union target pivot L U hL hU,
      List.append_assoc, hupper]
  have hinsert :
      ((insert pivot (L ∪ U)).sort (· ≤ ·)) ++ [target] =
        (L.sort (· ≤ ·)) ++ pivot :: next :: tail := by
    rw [sort_insert_eq_preceding_cons_succeeding
      pivot (L ∪ U) hnot,
      precedingDiamondSubset_union target pivot L U hL hU,
      succeedingDiamondSubset_union target pivot L U hL hU,
      List.append_assoc]
    simp only [List.cons_append]
    rw [hupper]
  have hnext : pivot < next := by
    have hmem : next ∈ (U.sort (· ≤ ·)) ++ [target] := by
      rw [hupper]
      simp
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact ((mem_diamondSucceedingRows target pivot next).mp
        (hU ((Finset.mem_sort (· ≤ ·)).mp hmem))).2
    · have hnexttarget : next = target := by simpa using hmem
      simpa [hnexttarget] using hpivot
  have htail : ∀ a ∈ tail, pivot < a := by
    intro a ha
    have hmem : a ∈ (U.sort (· ≤ ·)) ++ [target] := by
      rw [hupper]
      simp [ha]
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact ((mem_diamondSucceedingRows target pivot a).mp
        (hU ((Finset.mem_sort (· ≤ ·)).mp hmem))).2
    · have hatarget : a = target := by simpa using hmem
      simpa [hatarget] using hpivot
  rw [diamondPairResidual_eq_prefix_comp_suffix
    lam target pivot hpivot k (L ∪ U) (L.sort (· ≤ ·)) next tail
      hsorted hinsert hnext htail]
  unfold diamondPrefixResidual localSpectralDiamondResidual
  rw [omittedDiamondPrefix_union_eq_lowerPath
    target pivot next k L U tail hL hU hupper,
    insertedDiamondPrefix_union_eq_lowerPath_comp_root
      target pivot next k L U hL hU]

theorem sum_weightedDiamondPairResidual_eq_sum_upper_lower
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (k : Fin n) :
    (∑ S ∈ ((precedingRows target).erase pivot).powerset,
      polarizationPathCoefficient lam target (insert pivot S) •
        diamondPairResidual lam target pivot k S) =
      -(∑ U ∈ (diamondSucceedingRows target pivot).powerset,
        upperDiamondPathCoefficient lam target pivot U •
          (∑ L ∈ (precedingRows pivot).powerset,
            spectralPathCoeff lam pivot
              (shiftedRowGap lam target pivot + 1) L •
                diamondPairResidual lam target pivot k (L ∪ U))) := by
  classical
  rw [precedingRows_erase_pivot_eq_union target pivot hpivot,
    sum_powerset_disjoint_union (precedingRows pivot)
      (diamondSucceedingRows target pivot)
      (precedingRows_disjoint_diamondSucceedingRows target pivot)]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  have hUsub : U ⊆ diamondSucceedingRows target pivot :=
    Finset.mem_powerset.mp hU
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro L hL
  rw [polarizationPathCoefficient_insert_union_factor
    lam hdom target pivot hpivot L U
      (Finset.mem_powerset.mp hL) hUsub]
  module

theorem pivot_lt_diamondUpperSuffixNext
    {r : ℕ} (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (U : Finset (Fin (r + 1)))
    (hU : U ⊆ diamondSucceedingRows target pivot) :
    pivot < diamondUpperSuffixNext target U := by
  let next := diamondUpperSuffixNext target U
  have hupper := upperDiamondSuffix_eq_next_cons_tail target U
  have hmem : next ∈ (U.sort (· ≤ ·)) ++ [target] := by
    rw [hupper]
    simp [next]
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact ((mem_diamondSucceedingRows target pivot next).mp
      (hU ((Finset.mem_sort (· ≤ ·)).mp hmem))).2
  · have hnexttarget : next = target := by simpa using hmem
    simpa [next, hnexttarget] using hpivot

theorem sum_weightedDiamondPairResidual_eq_sum_spectralPrefix_suffix
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (k : Fin n) :
    (∑ S ∈ ((precedingRows target).erase pivot).powerset,
      polarizationPathCoefficient lam target (insert pivot S) •
        diamondPairResidual lam target pivot k S) =
      -(∑ U ∈ (diamondSucceedingRows target pivot).powerset,
        upperDiamondPathCoefficient lam target pivot U •
          (spectralDiamondPrefixResidual lam target pivot
            (diamondUpperSuffixNext target U) k).comp
              (lowerPolarizationPath
                ((U.sort (· ≤ ·)) ++ [target]))) := by
  classical
  rw [sum_weightedDiamondPairResidual_eq_sum_upper_lower
    lam hdom target pivot hpivot k]
  congr 1
  apply Finset.sum_congr rfl
  intro U hU
  have hUsub : U ⊆ diamondSucceedingRows target pivot :=
    Finset.mem_powerset.mp hU
  let next := diamondUpperSuffixNext target U
  let tail := diamondUpperSuffixTail target U
  have hupper : (U.sort (· ≤ ·)) ++ [target] = next :: tail :=
    upperDiamondSuffix_eq_next_cons_tail target U
  congr 1
  rw [hupper]
  calc
    (∑ L ∈ (precedingRows pivot).powerset,
      spectralPathCoeff lam pivot (shiftedRowGap lam target pivot + 1) L •
        diamondPairResidual lam target pivot k (L ∪ U)) =
      (∑ L ∈ (precedingRows pivot).powerset,
        spectralPathCoeff lam pivot (shiftedRowGap lam target pivot + 1) L •
          localSpectralDiamondResidual lam target pivot next k L).comp
            (lowerPolarizationPath (next :: tail)) := by
      apply LinearMap.ext
      intro p
      simp only [LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro L hL
      rw [diamondPairResidual_union_eq_local_comp_suffix
        lam target pivot next hpivot k L U tail
          (Finset.mem_powerset.mp hL) hUsub hupper]
      rfl
    _ = (spectralDiamondPrefixResidual lam target pivot next k).comp
          (lowerPolarizationPath (next :: tail)) := by
      rw [sum_spectralLocalDiamondResidual_eq_spectralPrefix
        lam target pivot next k]

end ArbitraryRowSameAxisDiamondSuffixSummation

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondSpectralRootTransport

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondRootCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath

theorem upperPolarizationPathCommutator_append_pivot
    {r n : ℕ} (pivot target : Fin (r + 1)) (hpt : pivot < target)
    (front : List (Fin (r + 1))) (hnon : front ≠ [])
    (hfront : ∀ a ∈ front, a < pivot) :
    upperPolarizationPathCommutator (n := n) target pivot
        (front ++ [pivot]) =
      lowerPolarizationPath (n := n) (front ++ [target]) := by
  induction front with
  | nil => exact False.elim (hnon rfl)
  | cons first rest ih =>
      have hfirst : first < pivot := hfront first (by simp)
      have hfirstTarget : first ≠ target :=
        ne_of_lt (hfirst.trans hpt)
      cases rest with
      | nil =>
          simp [upperPolarizationPathCommutator,
            lowerPolarizationPath, hfirstTarget]
      | cons second tail =>
          have hsecond : second < pivot := hfront second (by simp)
          have hpivotSecond : pivot ≠ second := ne_of_gt hsecond
          have hrest : ∀ a ∈ (second :: tail), a < pivot := by
            intro a ha
            exact hfront a (by simp [ha])
          change
            (polarization r n second first).comp
                  (upperPolarizationPathCommutator target pivot
                    ((second :: tail) ++ [pivot])) +
                (if pivot = second then
                  (polarization r n target first).comp
                    (lowerPolarizationPath ((second :: tail) ++ [pivot]))
                else 0) -
                (if first = target then
                  (polarization r n second pivot).comp
                    (lowerPolarizationPath ((second :: tail) ++ [pivot]))
                else 0) =
              (polarization r n second first).comp
                (lowerPolarizationPath ((second :: tail) ++ [target]))
          rw [if_neg hpivotSecond, if_neg hfirstTarget,
            ih (by simp) hrest]
          simp

theorem polarization_diamondPathOperator_pivot_sub
    {r n : ℕ} (pivot target : Fin (r + 1)) (hpt : pivot < target)
    (k : Fin n) (S : Finset (Fin (r + 1)))
    (hS : S ⊆ precedingRows pivot)
    (p : PolynomialSpace r n) :
    polarization r n target pivot (diamondPathOperator pivot k S p) -
        diamondPathOperator pivot k S
          (polarization r n target pivot p) =
      diamondPathOperator target k S p := by
  classical
  by_cases hnon : S.Nonempty
  · have hstart : polarizationPathStart pivot S < pivot :=
      polarizationPathStart_lt_of_nonempty pivot S hnon hS
    have hstart_ne : pivot ≠ polarizationPathStart pivot S :=
      ne_of_gt hstart
    have hstarts : polarizationPathStart target S =
        polarizationPathStart pivot S := by
      simp [polarizationPathStart, hnon]
    have hlistnon : S.sort (· ≤ ·) ≠ [] := by
      intro h
      have hempty : S = ∅ := by
        simpa using congrArg List.toFinset h
      exact hnon.ne_empty hempty
    have hlist : ∀ a ∈ S.sort (· ≤ ·), a < pivot := by
      intro a ha
      exact (mem_precedingRows a pivot).mp
        (hS ((Finset.mem_sort (· ≤ ·)).mp ha))
    rw [diamondPathOperator_apply, diamondPathOperator_apply,
      polarization_axialCoordinate_mul_lowerPolarizationPath_sub,
      if_neg hstart_ne, zero_add,
      upperPolarizationPathCommutator_append_pivot
        pivot target hpt (S.sort (· ≤ ·)) hlistnon hlist]
    simpa [diamondPathOperator_apply, hstarts]
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
    subst S
    simp only [diamondPathOperator_apply, polarizationPathStart_empty,
      Finset.sort_empty, List.nil_append, lowerPolarizationPath,
      LinearMap.id_apply]
    rw [polarization_mul_euler, polarization_X_euler]
    simp

theorem upperPolarizationPathCommutator_later_target_eq_zero
    {r n : ℕ} (pivot rootTarget target : Fin (r + 1))
    (hroot : pivot < rootTarget) (htarget : pivot < target)
    (front : List (Fin (r + 1)))
    (hfront : ∀ a ∈ front, a < pivot) :
    upperPolarizationPathCommutator (n := n) rootTarget pivot
        (front ++ [target]) = 0 := by
  induction front with
  | nil => simp [upperPolarizationPathCommutator]
  | cons first rest ih =>
      have hfirst : first < pivot := hfront first (by simp)
      have hfirstRoot : first ≠ rootTarget :=
        ne_of_lt (hfirst.trans hroot)
      cases rest with
      | nil =>
          have hpivotTarget : pivot ≠ target := ne_of_lt htarget
          simp [upperPolarizationPathCommutator, hpivotTarget,
            hfirstRoot]
      | cons second tail =>
          have hsecond : second < pivot := hfront second (by simp)
          have hpivotSecond : pivot ≠ second := ne_of_gt hsecond
          have hrest : ∀ a ∈ (second :: tail), a < pivot := by
            intro a ha
            exact hfront a (by simp [ha])
          change
            (polarization r n second first).comp
                  (upperPolarizationPathCommutator rootTarget pivot
                    ((second :: tail) ++ [target])) +
                (if pivot = second then
                  (polarization r n rootTarget first).comp
                    (lowerPolarizationPath ((second :: tail) ++ [target]))
                else 0) -
                (if first = rootTarget then
                  (polarization r n second pivot).comp
                    (lowerPolarizationPath ((second :: tail) ++ [target]))
                else 0) = 0
          rw [if_neg hpivotSecond, if_neg hfirstRoot, ih hrest]
          simp

theorem polarization_diamondPathOperator_later_target_sub_eq_zero
    {r n : ℕ} (pivot rootTarget target : Fin (r + 1))
    (hroot : pivot < rootTarget) (htarget : pivot < target)
    (k : Fin n) (S : Finset (Fin (r + 1)))
    (hS : S ⊆ precedingRows pivot)
    (p : PolynomialSpace r n) :
    polarization r n rootTarget pivot
          (diamondPathOperator target k S p) -
        diamondPathOperator target k S
          (polarization r n rootTarget pivot p) = 0 := by
  classical
  have hstart : pivot ≠ polarizationPathStart target S := by
    by_cases hnon : S.Nonempty
    · have hbefore : polarizationPathStart target S < pivot := by
        rw [polarizationPathStart, dif_pos hnon]
        exact (mem_precedingRows _ pivot).mp
          (hS (Finset.min'_mem S hnon))
      exact ne_of_gt hbefore
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
      simp [hempty, ne_of_lt htarget]
  have hlist : ∀ a ∈ S.sort (· ≤ ·), a < pivot := by
    intro a ha
    exact (mem_precedingRows a pivot).mp
      (hS ((Finset.mem_sort (· ≤ ·)).mp ha))
  rw [diamondPathOperator_apply, diamondPathOperator_apply,
    polarization_axialCoordinate_mul_lowerPolarizationPath_sub,
    if_neg hstart,
    upperPolarizationPathCommutator_later_target_eq_zero
      pivot rootTarget target hroot htarget
      (S.sort (· ≤ ·)) hlist]
  simp

theorem polarization_spectralPathOperator_later_target_sub_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (pivot rootTarget target : Fin (r + 1))
    (hroot : pivot < rootTarget) (htarget : pivot < target)
    (k : Fin n) (t : ℝ) (p : PolynomialSpace r n) :
    polarization r n rootTarget pivot
          (spectralPathOperator lam pivot target k t p) -
        spectralPathOperator lam pivot target k t
          (polarization r n rootTarget pivot p) = 0 := by
  classical
  rw [spectralPathOperator_apply, map_sum,
    spectralPathOperator_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  rw [map_smul, ← smul_sub,
    polarization_diamondPathOperator_later_target_sub_eq_zero
      pivot rootTarget target hroot htarget k S
      (Finset.mem_powerset.mp hS), smul_zero]

theorem polarization_comp_spectralPathOperator_later_target_commute
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (pivot rootTarget target : Fin (r + 1))
    (hroot : pivot < rootTarget) (htarget : pivot < target)
    (k : Fin n) (t : ℝ) :
    (polarization r n rootTarget pivot).comp
          (spectralPathOperator lam pivot target k t) =
        (spectralPathOperator lam pivot target k t).comp
          (polarization r n rootTarget pivot) := by
  apply LinearMap.ext
  intro p
  exact sub_eq_zero.mp
    (polarization_spectralPathOperator_later_target_sub_eq_zero
      lam pivot rootTarget target hroot htarget k t p)

theorem polarization_spectralPathOperator_self_sub
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (pivot target : Fin (r + 1)) (hpt : pivot < target)
    (k : Fin n) (t : ℝ) (p : PolynomialSpace r n) :
    polarization r n target pivot
          (spectralPathOperator lam pivot pivot k t p) -
        spectralPathOperator lam pivot pivot k t
          (polarization r n target pivot p) =
      spectralPathOperator lam pivot target k t p := by
  classical
  rw [spectralPathOperator_apply, map_sum,
    spectralPathOperator_apply, spectralPathOperator_apply,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  rw [map_smul, ← smul_sub,
    polarization_diamondPathOperator_pivot_sub
      pivot target hpt k S (Finset.mem_powerset.mp hS)]

theorem polarization_comp_spectralPathOperator_self_sub
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (pivot target : Fin (r + 1)) (hpt : pivot < target)
    (k : Fin n) (t : ℝ) :
    (polarization r n target pivot).comp
          (spectralPathOperator lam pivot pivot k t) -
        (spectralPathOperator lam pivot pivot k t).comp
          (polarization r n target pivot) =
      spectralPathOperator lam pivot target k t := by
  apply LinearMap.ext
  intro p
  exact polarization_spectralPathOperator_self_sub
    lam pivot target hpt k t p

theorem polarization_comp_arbitraryRowAxialRaise_sub
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (pivot target : Fin (r + 1)) (hpt : pivot < target)
    (k : Fin n) :
    (polarization r n target pivot).comp
          (arbitraryRowAxialRaise lam pivot k) -
        (arbitraryRowAxialRaise lam pivot k).comp
          (polarization r n target pivot) =
      spectralPathOperator lam pivot target k 0 := by
  simpa using polarization_comp_spectralPathOperator_self_sub
    lam pivot target hpt k 0

end ArbitraryRowSameAxisDiamondSpectralRootTransport

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondUniversalPluckerCancellation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonHighest
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondFullCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondGapDifference
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondResidualSuffixPartition
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralRootTransport
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSuffixCoefficientFactor

theorem spectralBooleanPrefixResidual_eq_zero_of_rtt
    {r n : ℕ}
    (A B C D E : PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
    (h : ℝ)
    (hcomm : A.comp B = B.comp A)
    (hroot : E.comp B - B.comp E = D)
    (hrtt : (h + 1) • (C.comp B - B.comp C) =
      A.comp D - B.comp C) :
    (((A.comp E).comp B - B.comp (A.comp E)) -
        h • (C.comp B - B.comp C)) - C.comp B = 0 := by
  have htransport :
      (A.comp E).comp B - B.comp (A.comp E) = A.comp D := by
    calc
      (A.comp E).comp B - B.comp (A.comp E) =
          A.comp (E.comp B) - (B.comp A).comp E := by
            simp only [LinearMap.comp_assoc]
      _ = A.comp (E.comp B) - (A.comp B).comp E := by rw [hcomm]
      _ = A.comp (E.comp B - B.comp E) := by
            rw [LinearMap.comp_sub, LinearMap.comp_assoc]
      _ = A.comp D := by rw [hroot]
  rw [htransport]
  have hrelation :
      A.comp D = (h + 1) • (C.comp B - B.comp C) + B.comp C := by
    rw [hrtt]
    module
  rw [hrelation]
  module

theorem spectralPathPrefixResidual_eq_zero_of_rtt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (pivot next : Fin (r + 1)) (hpivot : pivot < next)
    (k : Fin n) (h : ℝ)
    (hcomm :
      (spectralPathOperator lam pivot pivot k (h + 1)).comp
          (arbitraryRowAxialRaise lam pivot k) =
        (arbitraryRowAxialRaise lam pivot k).comp
          (spectralPathOperator lam pivot pivot k (h + 1)))
    (hrtt :
      (h + 1) •
          ((spectralPathOperator lam pivot next k (h + 1)).comp
              (arbitraryRowAxialRaise lam pivot k) -
            (arbitraryRowAxialRaise lam pivot k).comp
              (spectralPathOperator lam pivot next k (h + 1))) =
        (spectralPathOperator lam pivot pivot k (h + 1)).comp
            (spectralPathOperator lam pivot next k 0) -
          (arbitraryRowAxialRaise lam pivot k).comp
            (spectralPathOperator lam pivot next k (h + 1))) :
    ((((spectralPathOperator lam pivot pivot k (h + 1)).comp
            (polarization r n next pivot)).comp
          (arbitraryRowAxialRaise lam pivot k) -
        (arbitraryRowAxialRaise lam pivot k).comp
          ((spectralPathOperator lam pivot pivot k (h + 1)).comp
            (polarization r n next pivot))) -
      h •
        ((spectralPathOperator lam pivot next k (h + 1)).comp
            (arbitraryRowAxialRaise lam pivot k) -
          (arbitraryRowAxialRaise lam pivot k).comp
            (spectralPathOperator lam pivot next k (h + 1)))) -
      (spectralPathOperator lam pivot next k (h + 1)).comp
        (arbitraryRowAxialRaise lam pivot k) = 0 := by
  exact spectralBooleanPrefixResidual_eq_zero_of_rtt
    (spectralPathOperator lam pivot pivot k (h + 1))
    (arbitraryRowAxialRaise lam pivot k)
    (spectralPathOperator lam pivot next k (h + 1))
    (spectralPathOperator lam pivot next k 0)
    (polarization r n next pivot) h hcomm
    (polarization_comp_arbitraryRowAxialRaise_sub lam pivot next hpivot k)
    hrtt

end ArbitraryRowSameAxisDiamondUniversalPluckerCancellation

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondSpectralAbstractRTT

open MetricCodes.Spherical.HigherHarmonicYoung

theorem spectralStep_rtt
    {r n : ℕ}
    (A B C D E F S T : PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
    (x y : ℝ)
    (hAB : A * B = B * A)
    (hSB : S * B - B * S = D)
    (hTA : T * A - A * T = E)
    (hTB : T * B - B * T = F)
    (hSF : S * F = F * S)
    (hTC : T * C = C * T)
    (hTD : T * D = D * T)
    (hST : S * T = T * S)
    (hcross : (x - y) • (C * F - F * C) = E * D - F * C)
    (hCB : (x - y) • (C * B - B * C) = A * D - B * C)
    (hAF : (x - y) • (A * F - F * A) = E * B - F * A)
    (hEB : (x - y) • (E * B - B * E) = A * F - B * E) :
    (x - y) •
        ((x • C - A * S) * (y • F - B * T) -
          (y • F - B * T) * (x • C - A * S)) =
      (x • E - A * T) * (y • D - B * S) -
        (y • F - B * T) * (x • C - A * S) := by
  have hSB' : S * B = B * S + D := by
    rw [← hSB]
    noncomm_ring
  have hTA' : T * A = A * T + E := by
    rw [← hTA]
    noncomm_ring
  have hTB' : T * B = B * T + F := by
    rw [← hTB]
    noncomm_ring
  have hCBT : C * (B * T) - (B * T) * C =
      (C * B - B * C) * T := by
    calc
      C * (B * T) - (B * T) * C =
          (C * B) * T - B * (T * C) := by noncomm_ring
      _ = (C * B - B * C) * T := by
            rw [hTC]
            simp only [mul_assoc, sub_mul]
  have hASF : (A * S) * F - F * (A * S) =
      (A * F - F * A) * S := by
    calc
      (A * S) * F - F * (A * S) =
          A * (S * F) - (F * A) * S := by noncomm_ring
      _ = (A * F - F * A) * S := by
            rw [hSF]
            simp only [mul_assoc, sub_mul]
  have hASBT :
      (A * S) * (B * T) - (B * T) * (A * S) =
        (A * D) * T - (B * E) * S := by
    calc
      (A * S) * (B * T) - (B * T) * (A * S) =
          (A * (S * B)) * T - (B * (T * A)) * S := by
            noncomm_ring
      _ = (A * (B * S + D)) * T -
            (B * (A * T + E)) * S := by rw [hSB', hTA']
      _ = (A * B) * (S * T) - (B * A) * (T * S) +
            (A * D) * T - (B * E) * S := by
              simp only [mul_assoc, mul_add, add_mul]
              module
      _ = (A * D) * T - (B * E) * S := by
            rw [hAB, hST]
            module
  have hATBS :
      (A * T) * (B * S) - (B * T) * (A * S) =
        (A * F - B * E) * S := by
    calc
      (A * T) * (B * S) - (B * T) * (A * S) =
          (A * (T * B)) * S - (B * (T * A)) * S := by
            noncomm_ring
      _ = (A * (B * T + F)) * S -
            (B * (A * T + E)) * S := by rw [hTB', hTA']
      _ = ((A * B - B * A) * T + A * F - B * E) * S := by
            simp only [mul_assoc, mul_add, add_mul, sub_mul]
            module
      _ = (A * F - B * E) * S := by simp [hAB]
  have hATD : (A * T) * D = (A * D) * T := by
    calc
      (A * T) * D = A * (T * D) := by noncomm_ring
      _ = (A * D) * T := by rw [hTD]; noncomm_ring
  have hBTC : (B * T) * C = (B * C) * T := by
    calc
      (B * T) * C = B * (T * C) := by noncomm_ring
      _ = (B * C) * T := by rw [hTC]; noncomm_ring
  have hleft :
      (x • C - A * S) * (y • F - B * T) -
          (y • F - B * T) * (x • C - A * S) =
        (x * y) • (C * F - F * C) +
          (-x • (C * B - B * C) + A * D) * T +
          (-y • (A * F - F * A) - B * E) * S := by
    calc
      (x • C - A * S) * (y • F - B * T) -
          (y • F - B * T) * (x • C - A * S) =
        (x * y) • (C * F - F * C) -
          x • (C * (B * T) - (B * T) * C) -
          y • ((A * S) * F - F * (A * S)) +
          ((A * S) * (B * T) - (B * T) * (A * S)) := by
            simp only [mul_sub, sub_mul,
              Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              smul_smul, smul_sub]
            module
      _ = (x * y) • (C * F - F * C) +
          (-x • (C * B - B * C) + A * D) * T +
          (-y • (A * F - F * A) - B * E) * S := by
            rw [hCBT, hASF, hASBT]
            simp only [add_mul, sub_mul, Algebra.smul_mul_assoc]
            module
  have hright :
      (x • E - A * T) * (y • D - B * S) -
          (y • F - B * T) * (x • C - A * S) =
        (x * y) • (E * D - F * C) +
          (-x • (E * B) + y • (F * A) + A * F - B * E) * S +
          (-y • (A * D) + x • (B * C)) * T := by
    calc
      (x • E - A * T) * (y • D - B * S) -
          (y • F - B * T) * (x • C - A * S) =
        (x * y) • (E * D - F * C) -
          x • ((E * B) * S) - y • ((A * D) * T) +
          y • ((F * A) * S) + x • ((B * C) * T) +
          ((A * T) * (B * S) - (B * T) * (A * S)) := by
            simp only [mul_sub, sub_mul,
              Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              smul_smul, smul_sub]
            rw [hATD, hBTC]
            module
      _ = (x * y) • (E * D - F * C) +
          (-x • (E * B) + y • (F * A) + A * F - B * E) * S +
          (-y • (A * D) + x • (B * C)) * T := by
            rw [hATBS]
            simp only [add_mul, sub_mul, Algebra.smul_mul_assoc]
            module
  rw [hleft, hright]
  have ht :
      (x - y) • (-x • (C * B - B * C) + A * D) =
        -y • (A * D) + x • (B * C) := by
    rw [smul_add, smul_smul]
    have hscaled := congrArg (fun Z => (-x) • Z) hCB
    simp only [smul_smul] at hscaled
    rw [mul_comm (x - y) (-x), hscaled]
    simp only [smul_sub]
    module
  have hs :
      (x - y) • (-y • (A * F - F * A) - B * E) =
        -x • (E * B) + y • (F * A) + A * F - B * E := by
    rw [smul_sub, smul_smul]
    have hscaled := congrArg (fun Z => (-y) • Z) hAF
    simp only [smul_smul] at hscaled
    rw [mul_comm (x - y) (-y), hscaled]
    calc
      -y • (E * B - F * A) - (x - y) • (B * E) =
          -x • (E * B) + y • (F * A) +
            (x - y) • (E * B - B * E) := by
              simp only [smul_sub]
              module
      _ = -x • (E * B) + y • (F * A) + A * F - B * E := by
            rw [hEB]
            module
  simp only [smul_add]
  rw [smul_comm (x - y) (x * y), hcross]
  rw [← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ht, hs]
  module

end ArbitraryRowSameAxisDiamondSpectralAbstractRTT

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondSpectralRTTStep

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralRootTransport
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralAbstractRTT

theorem spectralPathOperator_succ_rtt_of
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (a : Fin r) (s t : Fin (r + 1))
    (hs : a.succ ≤ s) (ht : a.succ ≤ t)
    (k : Fin n) (u v : ℝ)
    (hself : ∀ w z : ℝ,
      (spectralPathOperator lam a.castSucc a.castSucc k w).comp
          (spectralPathOperator lam a.castSucc a.castSucc k z) =
        (spectralPathOperator lam a.castSucc a.castSucc k z).comp
          (spectralPathOperator lam a.castSucc a.castSucc k w))
    (hrtt : ∀ (i j : Fin (r + 1)),
      a.castSucc ≤ i → a.castSucc ≤ j → ∀ w z : ℝ,
        (w - z) •
            ((spectralPathOperator lam a.castSucc i k w).comp
                (spectralPathOperator lam a.castSucc j k z) -
              (spectralPathOperator lam a.castSucc j k z).comp
                (spectralPathOperator lam a.castSucc i k w)) =
          (spectralPathOperator lam a.castSucc j k w).comp
              (spectralPathOperator lam a.castSucc i k z) -
            (spectralPathOperator lam a.castSucc j k z).comp
              (spectralPathOperator lam a.castSucc i k w)) :
    (u - v) •
        ((spectralPathOperator lam a.succ s k u).comp
            (spectralPathOperator lam a.succ t k v) -
          (spectralPathOperator lam a.succ t k v).comp
            (spectralPathOperator lam a.succ s k u)) =
      (spectralPathOperator lam a.succ t k u).comp
          (spectralPathOperator lam a.succ s k v) -
        (spectralPathOperator lam a.succ t k v).comp
          (spectralPathOperator lam a.succ s k u) := by
  let g : ℝ := shiftedRowGap lam a.succ a.castSucc
  let x : ℝ := g + u
  let y : ℝ := g + v
  let w : ℝ := u + g + 1
  let z : ℝ := v + g + 1
  let A := spectralPathOperator lam a.castSucc a.castSucc k w
  let B := spectralPathOperator lam a.castSucc a.castSucc k z
  let C := spectralPathOperator lam a.castSucc s k w
  let D := spectralPathOperator lam a.castSucc s k z
  let E := spectralPathOperator lam a.castSucc t k w
  let F := spectralPathOperator lam a.castSucc t k z
  let S := polarization r n s a.castSucc
  let T := polarization r n t a.castSucc
  have has : a.castSucc < s := Fin.castSucc_lt_iff_succ_le.mpr hs
  have hat : a.castSucc < t := Fin.castSucc_lt_iff_succ_le.mpr ht
  have hdelta : x - y = w - z := by
    dsimp [x, y, w, z]
    ring
  have hdelta' : x - y = u - v := by
    dsimp [x, y]
    ring
  have hAB : A * B = B * A := hself w z
  have hSB : S * B - B * S = D :=
    polarization_comp_spectralPathOperator_self_sub
      lam a.castSucc s has k z
  have hTA : T * A - A * T = E :=
    polarization_comp_spectralPathOperator_self_sub
      lam a.castSucc t hat k w
  have hTB : T * B - B * T = F :=
    polarization_comp_spectralPathOperator_self_sub
      lam a.castSucc t hat k z
  have hSF : S * F = F * S :=
    polarization_comp_spectralPathOperator_later_target_commute
      lam a.castSucc s t has hat k z
  have hTC : T * C = C * T :=
    polarization_comp_spectralPathOperator_later_target_commute
      lam a.castSucc t s hat has k w
  have hTD : T * D = D * T :=
    polarization_comp_spectralPathOperator_later_target_commute
      lam a.castSucc t s hat has k z
  have hST : S * T = T * S := by
    apply LinearMap.ext
    intro p
    change polarization r n s a.castSucc
        (polarization r n t a.castSucc p) =
      polarization r n t a.castSucc
        (polarization r n s a.castSucc p)
    rw [polarization_polarization_commutator]
    simp [ne_of_lt hat, ne_of_lt has]
  have hcross : (x - y) • (C * F - F * C) = E * D - F * C := by
    rw [hdelta]
    exact hrtt s t has.le hat.le w z
  have hCB : (x - y) • (C * B - B * C) = A * D - B * C := by
    rw [hdelta]
    exact hrtt s a.castSucc has.le le_rfl w z
  have hAF : (x - y) • (A * F - F * A) = E * B - F * A := by
    rw [hdelta]
    exact hrtt a.castSucc t le_rfl hat.le w z
  have hEB : (x - y) • (E * B - B * E) = A * F - B * E := by
    rw [hdelta]
    exact hrtt t a.castSucc hat.le le_rfl w z
  have hstep := spectralStep_rtt A B C D E F S T x y
    hAB hSB hTA hTB hSF hTC hTD hST hcross hCB hAF hEB
  rw [hdelta'] at hstep
  rw [spectralPathOperator_succ lam hdom a s k u,
    spectralPathOperator_succ lam hdom a t k v,
    spectralPathOperator_succ lam hdom a t k u,
    spectralPathOperator_succ lam hdom a s k v]
  change
    (u - v) •
        ((x • C - A.comp S).comp (y • F - B.comp T) -
          (y • F - B.comp T).comp (x • C - A.comp S)) =
      (x • E - A.comp T).comp (y • D - B.comp S) -
        (y • F - B.comp T).comp (x • C - A.comp S)
  exact hstep

end ArbitraryRowSameAxisDiamondSpectralRTTStep

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondSpectralAbstractSelfCommute

open MetricCodes.Spherical.HigherHarmonicYoung

theorem spectralStep_same_target_commute
    {r n : ℕ}
    (A B C D R : PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
    (x y : ℝ)
    (hAB : A * B = B * A)
    (hCD : C * D = D * C)
    (hRA : R * A - A * R = C)
    (hRB : R * B - B * R = D)
    (hRC : R * C = C * R)
    (hRD : R * D = D * R)
    (hcross : (x - y) • (C * B - B * C) = A * D - B * C) :
    (x • C - A * R) * (y • D - B * R) =
      (y • D - B * R) * (x • C - A * R) := by
  have hRA' : R * A = A * R + C := by
    rw [← hRA]
    noncomm_ring
  have hRB' : R * B = B * R + D := by
    rw [← hRB]
    noncomm_ring
  have hjacobi : C * B + A * D = D * A + B * C := by
    calc
      C * B + A * D =
          (R * A - A * R) * B + A * (R * B - B * R) := by
            rw [hRA, hRB]
      _ = R * (A * B) - (A * B) * R := by
            simp only [mul_sub, sub_mul, mul_assoc]
            module
      _ = R * (B * A) - (B * A) * R := by rw [hAB]
      _ = (R * B - B * R) * A + B * (R * A - A * R) := by
            simp only [mul_sub, sub_mul, mul_assoc]
            module
      _ = D * A + B * C := by rw [hRB, hRA]
  have hcbr :
      C * (B * R) - (B * R) * C = (C * B - B * C) * R := by
    calc
      C * (B * R) - (B * R) * C =
          (C * B) * R - B * (R * C) := by noncomm_ring
      _ = (C * B - B * C) * R := by
            rw [hRC]
            simp only [sub_mul, mul_assoc]
  have hard :
      (A * R) * D - D * (A * R) = (A * D - D * A) * R := by
    calc
      (A * R) * D - D * (A * R) =
          A * (R * D) - (D * A) * R := by noncomm_ring
      _ = (A * D - D * A) * R := by
            rw [hRD]
            simp only [sub_mul, mul_assoc]
  have hroots :
      (A * R) * (B * R) - (B * R) * (A * R) =
        (A * D - B * C) * R := by
    calc
      (A * R) * (B * R) - (B * R) * (A * R) =
          (A * (R * B)) * R - (B * (R * A)) * R := by
            noncomm_ring
      _ = (A * (B * R + D)) * R -
            (B * (A * R + C)) * R := by rw [hRB', hRA']
      _ = ((A * B - B * A) * R + (A * D - B * C)) * R := by
            simp only [sub_mul, mul_add, add_mul, mul_assoc]
            module
      _ = (A * D - B * C) * R := by rw [hAB]; simp
  apply sub_eq_zero.mp
  calc
    (x • C - A * R) * (y • D - B * R) -
        (y • D - B * R) * (x • C - A * R) =
      (x * y) • (C * D - D * C) -
        x • (C * (B * R) - (B * R) * C) -
        y • ((A * R) * D - D * (A * R)) +
        ((A * R) * (B * R) - (B * R) * (A * R)) := by
          simp only [mul_sub, sub_mul, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul, smul_sub]
          module
    _ = -(x • ((C * B - B * C) * R)) -
          y • ((A * D - D * A) * R) +
          (A * D - B * C) * R := by
            rw [hCD, sub_self, smul_zero, zero_sub,
              hcbr, hard, hroots]
    _ = (-((x - y) • (C * B - B * C)) +
          (A * D - B * C)) * R := by
            have hrel : A * D - D * A = -(C * B - B * C) := by
              calc
                A * D - D * A =
                    (C * B + A * D) - (D * A + B * C) -
                      (C * B - B * C) := by module
                _ = -(C * B - B * C) := by rw [hjacobi]; module
            rw [hrel]
            apply LinearMap.ext
            intro p
            simp only [LinearMap.add_apply, LinearMap.sub_apply,
              LinearMap.neg_apply, LinearMap.smul_apply,
              Module.End.mul_apply]
            module
    _ = 0 := by rw [hcross]; simp

end ArbitraryRowSameAxisDiamondSpectralAbstractSelfCommute

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondSpectralSelfCommuteStep

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralRootTransport
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralAbstractSelfCommute

theorem spectralPathOperator_succ_same_target_commute_of
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (a : Fin r) (target : Fin (r + 1))
    (htarget : a.succ ≤ target)
    (k : Fin n) (u v : ℝ)
    (hcomm : ∀ (i : Fin (r + 1)), a.castSucc ≤ i → ∀ w z : ℝ,
      (spectralPathOperator lam a.castSucc i k w).comp
          (spectralPathOperator lam a.castSucc i k z) =
        (spectralPathOperator lam a.castSucc i k z).comp
          (spectralPathOperator lam a.castSucc i k w))
    (hrtt : ∀ (i j : Fin (r + 1)),
      a.castSucc ≤ i → a.castSucc ≤ j → ∀ w z : ℝ,
        (w - z) •
            ((spectralPathOperator lam a.castSucc i k w).comp
                (spectralPathOperator lam a.castSucc j k z) -
              (spectralPathOperator lam a.castSucc j k z).comp
                (spectralPathOperator lam a.castSucc i k w)) =
          (spectralPathOperator lam a.castSucc j k w).comp
              (spectralPathOperator lam a.castSucc i k z) -
            (spectralPathOperator lam a.castSucc j k z).comp
              (spectralPathOperator lam a.castSucc i k w)) :
    (spectralPathOperator lam a.succ target k u).comp
        (spectralPathOperator lam a.succ target k v) =
      (spectralPathOperator lam a.succ target k v).comp
        (spectralPathOperator lam a.succ target k u) := by
  let g : ℝ := shiftedRowGap lam a.succ a.castSucc
  let x : ℝ := g + u
  let y : ℝ := g + v
  let w : ℝ := u + g + 1
  let z : ℝ := v + g + 1
  let A := spectralPathOperator lam a.castSucc a.castSucc k w
  let B := spectralPathOperator lam a.castSucc a.castSucc k z
  let C := spectralPathOperator lam a.castSucc target k w
  let D := spectralPathOperator lam a.castSucc target k z
  let R := polarization r n target a.castSucc
  have hpos : a.castSucc < target :=
    Fin.castSucc_lt_iff_succ_le.mpr htarget
  have hdelta : x - y = w - z := by
    dsimp [x, y, w, z]
    ring
  have hAB : A * B = B * A := hcomm a.castSucc le_rfl w z
  have hCD : C * D = D * C := hcomm target hpos.le w z
  have hRA : R * A - A * R = C :=
    polarization_comp_spectralPathOperator_self_sub
      lam a.castSucc target hpos k w
  have hRB : R * B - B * R = D :=
    polarization_comp_spectralPathOperator_self_sub
      lam a.castSucc target hpos k z
  have hRC : R * C = C * R :=
    polarization_comp_spectralPathOperator_later_target_commute
      lam a.castSucc target target hpos hpos k w
  have hRD : R * D = D * R :=
    polarization_comp_spectralPathOperator_later_target_commute
      lam a.castSucc target target hpos hpos k z
  have hcross : (x - y) • (C * B - B * C) = A * D - B * C := by
    rw [hdelta]
    exact hrtt target a.castSucc hpos.le le_rfl w z
  have hstep := spectralStep_same_target_commute A B C D R x y
    hAB hCD hRA hRB hRC hRD hcross
  rw [spectralPathOperator_succ lam hdom a target k u,
    spectralPathOperator_succ lam hdom a target k v]
  change
    (x • C - A.comp R).comp (y • D - B.comp R) =
      (y • D - B.comp R).comp (x • C - A.comp R)
  exact hstep

end ArbitraryRowSameAxisDiamondSpectralSelfCommuteStep

namespace ArbitraryRowSameAxisDiamondSpectralRTT

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralRootTransport
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralAbstractRTT
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralRTTStep
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralSelfCommuteStep

theorem spectralPathOperator_zero_pivot_rtt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (s t : Fin (r + 1)) (k : Fin n) (u v : ℝ) :
    (u - v) •
        ((spectralPathOperator lam 0 s k u).comp
            (spectralPathOperator lam 0 t k v) -
          (spectralPathOperator lam 0 t k v).comp
            (spectralPathOperator lam 0 s k u)) =
      (spectralPathOperator lam 0 t k u).comp
          (spectralPathOperator lam 0 s k v) -
        (spectralPathOperator lam 0 t k v).comp
          (spectralPathOperator lam 0 s k u) := by
  apply LinearMap.ext
  intro p
  simp only [spectralPathOperator_zero_pivot, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [MvPolynomial.smul_eq_C_mul]
  ring

theorem spectralPathOperator_zero_pivot_same_target_commute
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target : Fin (r + 1)) (k : Fin n) (u v : ℝ) :
    (spectralPathOperator lam 0 target k u).comp
        (spectralPathOperator lam 0 target k v) =
      (spectralPathOperator lam 0 target k v).comp
        (spectralPathOperator lam 0 target k u) := by
  simp

theorem spectralPathOperator_rtt_and_same_target_commute
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (pivot : Fin (r + 1)) :
    (∀ (s t : Fin (r + 1)), pivot ≤ s → pivot ≤ t →
      ∀ (k : Fin n) (u v : ℝ),
        (u - v) •
            ((spectralPathOperator lam pivot s k u).comp
                (spectralPathOperator lam pivot t k v) -
              (spectralPathOperator lam pivot t k v).comp
                (spectralPathOperator lam pivot s k u)) =
          (spectralPathOperator lam pivot t k u).comp
              (spectralPathOperator lam pivot s k v) -
            (spectralPathOperator lam pivot t k v).comp
              (spectralPathOperator lam pivot s k u)) ∧
    (∀ (target : Fin (r + 1)), pivot ≤ target →
      ∀ (k : Fin n) (u v : ℝ),
        (spectralPathOperator lam pivot target k u).comp
            (spectralPathOperator lam pivot target k v) =
          (spectralPathOperator lam pivot target k v).comp
            (spectralPathOperator lam pivot target k u)) := by
  induction pivot using Fin.induction with
  | zero =>
      constructor
      · intro s t _ _ k u v
        exact spectralPathOperator_zero_pivot_rtt lam s t k u v
      · intro target _ k u v
        exact spectralPathOperator_zero_pivot_same_target_commute
          lam target k u v
  | succ a ih =>
      rcases ih with ⟨ihrtt, ihcomm⟩
      constructor
      · intro s t hs ht k u v
        exact spectralPathOperator_succ_rtt_of lam hdom a s t hs ht k u v
          (fun w z => ihcomm a.castSucc le_rfl k w z)
          (fun i j hi hj w z => ihrtt i j hi hj k w z)
      · intro target ht k u v
        exact spectralPathOperator_succ_same_target_commute_of
          lam hdom a target ht k u v
          (fun i hi w z => ihcomm i hi k w z)
          (fun i j hi hj w z => ihrtt i j hi hj k w z)

theorem spectralPathOperator_rtt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (pivot s t : Fin (r + 1))
    (hs : pivot ≤ s) (ht : pivot ≤ t)
    (k : Fin n) (u v : ℝ) :
    (u - v) •
        ((spectralPathOperator lam pivot s k u).comp
            (spectralPathOperator lam pivot t k v) -
          (spectralPathOperator lam pivot t k v).comp
            (spectralPathOperator lam pivot s k u)) =
      (spectralPathOperator lam pivot t k u).comp
          (spectralPathOperator lam pivot s k v) -
        (spectralPathOperator lam pivot t k v).comp
          (spectralPathOperator lam pivot s k u) :=
  (spectralPathOperator_rtt_and_same_target_commute
    (n := n) lam hdom pivot).1 s t hs ht k u v

theorem spectralPathOperator_same_target_commute
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (pivot target : Fin (r + 1)) (htarget : pivot ≤ target)
    (k : Fin n) (u v : ℝ) :
    (spectralPathOperator lam pivot target k u).comp
        (spectralPathOperator lam pivot target k v) =
      (spectralPathOperator lam pivot target k v).comp
        (spectralPathOperator lam pivot target k u) :=
  (spectralPathOperator_rtt_and_same_target_commute
    (n := n) lam hdom pivot).2 target htarget k u v

end ArbitraryRowSameAxisDiamondSpectralRTT

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000

open scoped BigOperators

namespace ArbitraryRowSameAxisDiamondSpectralSuffixClosure

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondFullCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralPath
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralRTT
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSuffixCoefficientFactor
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSuffixSummation
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondUniversalPluckerCancellation

theorem spectralDiamondPrefixResidual_eq_zero_of_spectral_rtt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (target pivot next : Fin (r + 1)) (hnext : pivot < next)
    (k : Fin n)
    (hself : ∀ u v : ℝ,
      (spectralPathOperator lam pivot pivot k u).comp
          (spectralPathOperator lam pivot pivot k v) =
        (spectralPathOperator lam pivot pivot k v).comp
          (spectralPathOperator lam pivot pivot k u))
    (hrtt : ∀ (s t : Fin (r + 1)),
      pivot ≤ s → pivot ≤ t → ∀ u v : ℝ,
        (u - v) •
            ((spectralPathOperator lam pivot s k u).comp
                (spectralPathOperator lam pivot t k v) -
              (spectralPathOperator lam pivot t k v).comp
                (spectralPathOperator lam pivot s k u)) =
          (spectralPathOperator lam pivot t k u).comp
              (spectralPathOperator lam pivot s k v) -
            (spectralPathOperator lam pivot t k v).comp
              (spectralPathOperator lam pivot s k u)) :
    spectralDiamondPrefixResidual lam target pivot next k = 0 := by
  let h : ℝ := shiftedRowGap lam target pivot
  have hcomm :
      (spectralPathOperator lam pivot pivot k (h + 1)).comp
          (arbitraryRowAxialRaise lam pivot k) =
        (arbitraryRowAxialRaise lam pivot k).comp
          (spectralPathOperator lam pivot pivot k (h + 1)) := by
    simpa only [spectralPathOperator_self_zero] using hself (h + 1) 0
  have hcross :
      (h + 1) •
          ((spectralPathOperator lam pivot next k (h + 1)).comp
              (arbitraryRowAxialRaise lam pivot k) -
            (arbitraryRowAxialRaise lam pivot k).comp
              (spectralPathOperator lam pivot next k (h + 1))) =
        (spectralPathOperator lam pivot pivot k (h + 1)).comp
            (spectralPathOperator lam pivot next k 0) -
          (arbitraryRowAxialRaise lam pivot k).comp
            (spectralPathOperator lam pivot next k (h + 1)) := by
    simpa only [sub_zero, spectralPathOperator_self_zero] using
      hrtt next pivot hnext.le le_rfl (h + 1) 0
  exact spectralPathPrefixResidual_eq_zero_of_rtt
    lam pivot next hnext k h hcomm hcross

theorem sum_weightedDiamondPairResidual_eq_zero_of_spectral_rtt
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (k : Fin n)
    (hself : ∀ u v : ℝ,
      (spectralPathOperator lam pivot pivot k u).comp
          (spectralPathOperator lam pivot pivot k v) =
        (spectralPathOperator lam pivot pivot k v).comp
          (spectralPathOperator lam pivot pivot k u))
    (hrtt : ∀ (s t : Fin (r + 1)),
      pivot ≤ s → pivot ≤ t → ∀ u v : ℝ,
        (u - v) •
            ((spectralPathOperator lam pivot s k u).comp
                (spectralPathOperator lam pivot t k v) -
              (spectralPathOperator lam pivot t k v).comp
                (spectralPathOperator lam pivot s k u)) =
          (spectralPathOperator lam pivot t k u).comp
              (spectralPathOperator lam pivot s k v) -
            (spectralPathOperator lam pivot t k v).comp
              (spectralPathOperator lam pivot s k u)) :
    (∑ S ∈ ((precedingRows target).erase pivot).powerset,
      polarizationPathCoefficient lam target (insert pivot S) •
        diamondPairResidual lam target pivot k S) = 0 := by
  rw [sum_weightedDiamondPairResidual_eq_sum_spectralPrefix_suffix
    lam hdom target pivot hpivot k]
  simp only [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro U hU
  rw [spectralDiamondPrefixResidual_eq_zero_of_spectral_rtt
    lam target pivot (diamondUpperSuffixNext target U)
      (pivot_lt_diamondUpperSuffixNext target pivot hpivot U
        (Finset.mem_powerset.mp hU)) k hself hrtt]
  simp

theorem sum_weightedDiamondPairResidual_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (target pivot : Fin (r + 1)) (hpivot : pivot < target)
    (k : Fin n) :
    (∑ S ∈ ((precedingRows target).erase pivot).powerset,
      polarizationPathCoefficient lam target (insert pivot S) •
        diamondPairResidual lam target pivot k S) = 0 := by
  apply sum_weightedDiamondPairResidual_eq_zero_of_spectral_rtt
    lam hdom target pivot hpivot k
  · intro u v
    exact spectralPathOperator_same_target_commute
      lam hdom pivot pivot le_rfl k u v
  · intro s t hs ht u v
    exact spectralPathOperator_rtt lam hdom pivot s t hs ht k u v

theorem arbitraryRowAxialRaise_sameAxis_commutator
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (pivot target : Fin (r + 1)) (hpivot : pivot < target)
    (k : Fin n) :
    (arbitraryRowAxialRaise lam target k).comp
          (arbitraryRowAxialRaise lam pivot k) -
        (arbitraryRowAxialRaise lam pivot k).comp
          (arbitraryRowAxialRaise lam target k) =
      (diamondOmittedRowOperator lam target pivot k).comp
        (arbitraryRowAxialRaise lam pivot k) := by
  exact (arbitraryRowAxialRaise_commutator_iff_sum_residual_eq_zero
    lam target pivot hpivot k).mpr
      (sum_weightedDiamondPairResidual_eq_zero
        lam hdom target pivot hpivot k)

theorem arbitraryRowAxialRaise_sameAxis_diamond
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (i j : Fin (r + 1)) (hij : i < j)
    (k : Fin n) (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise (raiseWeight lam i) j k
        (arbitraryRowAxialRaise lam i k p) =
      arbitraryRowAxialRaise (raiseWeight lam j) i k
        (arbitraryRowAxialRaise lam j k p) := by
  apply LinearMap.congr_fun
    ((arbitraryRowAxialRaise_sameAxis_diamond_iff_commutator
      lam i j hij (hdom hij.le) k).mpr ?_) p
  exact arbitraryRowAxialRaise_sameAxis_commutator
    lam hdom i j hij k

end ArbitraryRowSameAxisDiamondSpectralSuffixClosure

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

open scoped BigOperators InnerProductSpace

namespace AllRankCanonicalBoxActualForward

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxProjectedAxisWitness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinAdjacentFibrePhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinAdjacentProjectedCoefficient
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingAdjacentPathExchange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamond
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralSuffixClosure
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonHighest
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungMovingFibres
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching
open SpherePacking.HarmonicCoordinateOperators

theorem boxAxis_succ_val_eq_basisFun (n : ℕ) :
    (boxAxis (n + 1) (by omega)).val =
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n) := by
  simp [boxAxis, EuclideanSpace.basisFun_apply]

theorem dominantSameAxisDiamond_allRows (r n : ℕ) :
    DominantSameAxisDiamond r n := by
  intro lam hdom i j hij k p
  exact arbitraryRowAxialRaise_sameAxis_diamond lam hdom i j hij k p

theorem projectedCoordinateRaise_canonicalGelfandTsetlinFibre_eq_of_adjacentSignature
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hrow : high = raiseWeight low row)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdom : Antitone low)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram (n := n) high mu hhigh)
    (hexchange : ∀ p : HarmonicYoungSpace (n := n) mu,
      arbitraryRowAxialRaise low row (Fin.last n)
          (reverseInterlacingPolynomialSeed low mu p) -
        reverseInterlacingPolynomialSeed high mu p ∈
        youngGramRadialIdeal (r + 1) (n + 1))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateRaise high low
        (by rw [hrow]; exact sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (canonicalGelfandTsetlinFibre low mu hlow hlowGram p) =
      adjacentNormalizedAxisCoefficient
        (canonicalGelfandTsetlinFischerGram low mu hlow hlowGram)
        (canonicalGelfandTsetlinFischerGram high mu hhigh hhighGram)
        (arbitraryRowAxialLowerScalar low row)⁻¹ •
        canonicalGelfandTsetlinFibre high mu hhigh hhighGram p := by
  subst high
  exact projectedCoordinateRaise_canonicalGelfandTsetlinFibre_eq_of_pathExchange
    low mu row hlow hhigh hdom hlowGram hhighGram hexchange p

theorem canonicalAdjacentProjectedRaiseCoefficient_sq_of_adjacentSignature
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hrow : high = raiseWeight low row)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram (n := n) high mu hhigh)
    (hgram : canonicalGelfandTsetlinFischerGram high mu hhigh hhighGram =
      arbitraryRowAxialLowerScalar low row ^ 2 *
        internalRowLowerGramScalar high row *
        canonicalGelfandTsetlinFischerGram low mu hlow hlowGram *
        plusProbability (n + 1) low mu row) :
    adjacentNormalizedAxisCoefficient
        (canonicalGelfandTsetlinFischerGram low mu hlow hlowGram)
        (canonicalGelfandTsetlinFischerGram high mu hhigh hhighGram)
        (arbitraryRowAxialLowerScalar low row)⁻¹ ^ 2 =
      internalRowLowerGramScalar high row *
        plusProbability (n + 1) low mu row := by
  subst high
  exact canonicalAdjacentProjectedRaiseCoefficient_sq_of_fischerGram
    low mu row hlow hhigh hlowGram hhighGram hgram

structure CanonicalBoxForwardPolynomialData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row) where
  path_exchange : ∀ p : HarmonicYoungSpace
      (n := n) (Weyl.flooredWeight b (n + 1)),
    arbitraryRowAxialRaise (boxSignature (m := m) a (n + 1) low)
        row (Fin.last n)
        (reverseInterlacingPolynomialSeed
          (boxSignature (m := m) a (n + 1) low)
          (Weyl.flooredWeight b (n + 1)) p) -
      reverseInterlacingPolynomialSeed
        (boxSignature (m := m) a (n + 1) high)
        (Weyl.flooredWeight b (n + 1)) p ∈
      youngGramRadialIdeal (r + 1) (n + 1)
  fischer_recurrence :
    canonicalGelfandTsetlinFischerGram
      (boxSignature (m := m) a (n + 1) high)
      (Weyl.flooredWeight b (n + 1))
      (boxSignature_interlaces a b hstable high)
      (hgram high) =
    arbitraryRowAxialLowerScalar
        (boxSignature (m := m) a (n + 1) low) row ^ 2 *
      internalRowLowerGramScalar
        (boxSignature (m := m) a (n + 1) high) row *
      canonicalGelfandTsetlinFischerGram
        (boxSignature (m := m) a (n + 1) low)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable low)
        (hgram low) *
      plusProbability (n + 1)
        (boxSignature (m := m) a (n + 1) low)
        (Weyl.flooredWeight b (n + 1)) row

def CanonicalBoxAdjacentFischerRecurrence {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2)) : Prop :=
  canonicalGelfandTsetlinFischerGram
      (boxSignature (m := m) a (n + 1) high)
      (Weyl.flooredWeight b (n + 1))
      (boxSignature_interlaces a b hstable high)
      (hgram high) =
    arbitraryRowAxialLowerScalar
        (boxSignature (m := m) a (n + 1) low) row ^ 2 *
      internalRowLowerGramScalar
        (boxSignature (m := m) a (n + 1) high) row *
      canonicalGelfandTsetlinFischerGram
        (boxSignature (m := m) a (n + 1) low)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable low)
        (hgram low) *
      plusProbability (n + 1)
        (boxSignature (m := m) a (n + 1) low)
        (Weyl.flooredWeight b (n + 1)) row

def canonicalBoxGenuineForwardAxisData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row)
    (D : CanonicalBoxForwardPolynomialData
      a b hstable hgram low high row hrow) :
    GenuineLoweringFibreAxisData a b
      (boxAxis (n + 1) (by omega))
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      low high row
      (by rw [hrow]; exact sum_raiseWeight _ row) := by
  let lowSig := boxSignature (m := m) a (n + 1) low
  let highSig := boxSignature (m := m) a (n + 1) high
  let mu := Weyl.flooredWeight b (n + 1)
  have hlow : Interlaces lowSig mu :=
    boxSignature_interlaces a b hstable low
  have hhigh : Interlaces highSig mu :=
    boxSignature_interlaces a b hstable high
  have hlowGram : PositiveGelfandTsetlinFischerGram
      (n := n) lowSig mu hlow := hgram low
  have hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) highSig mu hhigh := hgram high
  let c := adjacentNormalizedAxisCoefficient
    (canonicalGelfandTsetlinFischerGram lowSig mu hlow hlowGram)
    (canonicalGelfandTsetlinFischerGram highSig mu hhigh hhighGram)
    (arbitraryRowAxialLowerScalar lowSig row)⁻¹
  refine ⟨c, ?_, ?_⟩
  · exact canonicalAdjacentProjectedRaiseCoefficient_sq_of_adjacentSignature
      lowSig highSig mu row hrow hlow hhigh hlowGram hhighGram
      D.fischer_recurrence
  · intro p
    have hdom : Antitone lowSig := hlow.antitone_ambient
    have hpath : ∀ q : HarmonicYoungSpace (n := n) mu,
        arbitraryRowAxialRaise lowSig row (Fin.last n)
            (reverseInterlacingPolynomialSeed lowSig mu q) -
          reverseInterlacingPolynomialSeed highSig mu q ∈
            youngGramRadialIdeal (r + 1) (n + 1) := by
      intro q
      exact D.path_exchange q
    have hforward :=
      projectedCoordinateRaise_canonicalGelfandTsetlinFibre_eq_of_adjacentSignature
        lowSig highSig mu row hrow hlow hhigh hdom
        hlowGram hhighGram hpath p
    change projectedCoordinateRaise highSig lowSig
        (by
          dsimp [highSig, lowSig]
          rw [hrow]
          exact sum_raiseWeight _ row) row
        (boxAxis (n + 1) (by omega)).val
        (canonicalGelfandTsetlinFibre lowSig mu hlow hlowGram p) =
      c • canonicalGelfandTsetlinFibre highSig mu
        (boxSignature_interlaces a b hstable high) (hgram high) p
    rw [boxAxis_succ_val_eq_basisFun]
    exact hforward

theorem canonicalBoxForwardPolynomialData_pathExchange_of_diamond
    {r m n : ℕ}
    (hdiamond : DominantSameAxisDiamond (r + 1) (n + 1))
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row)
    (p : HarmonicYoungSpace (n := n)
      (Weyl.flooredWeight b (n + 1))) :
    arbitraryRowAxialRaise (boxSignature (m := m) a (n + 1) low)
        row (Fin.last n)
        (reverseInterlacingPolynomialSeed
          (boxSignature (m := m) a (n + 1) low)
          (Weyl.flooredWeight b (n + 1)) p) -
      reverseInterlacingPolynomialSeed
        (boxSignature (m := m) a (n + 1) high)
        (Weyl.flooredWeight b (n + 1)) p ∈
      youngGramRadialIdeal (r + 1) (n + 1) := by
  rw [hrow,
    reverseInterlacingPolynomialSeed_adjacent_raise_of_diamond
      hdiamond (boxSignature_interlaces a b hstable low) row p,
    sub_self]
  exact (youngGramRadialIdeal (r + 1) (n + 1)).zero_mem

theorem canonicalBoxForwardPolynomialData_pathExchange_allRows
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row)
    (p : HarmonicYoungSpace (n := n)
      (Weyl.flooredWeight b (n + 1))) :
    arbitraryRowAxialRaise (boxSignature (m := m) a (n + 1) low)
        row (Fin.last n)
        (reverseInterlacingPolynomialSeed
          (boxSignature (m := m) a (n + 1) low)
          (Weyl.flooredWeight b (n + 1)) p) -
      reverseInterlacingPolynomialSeed
        (boxSignature (m := m) a (n + 1) high)
        (Weyl.flooredWeight b (n + 1)) p ∈
      youngGramRadialIdeal (r + 1) (n + 1) := by
  exact canonicalBoxForwardPolynomialData_pathExchange_of_diamond
    (dominantSameAxisDiamond_allRows (r + 1) (n + 1))
    a b hstable low high row hrow p

theorem canonicalBoxForwardPolynomialData_of_recurrence
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row)
    (hrecurrence : CanonicalBoxAdjacentFischerRecurrence
      a b hstable hgram low high row) :
    CanonicalBoxForwardPolynomialData
      a b hstable hgram low high row hrow where
  path_exchange p := canonicalBoxForwardPolynomialData_pathExchange_allRows
    a b hstable low high row hrow p
  fischer_recurrence := hrecurrence

end AllRankCanonicalBoxActualForward

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace BideterminantHighestLine

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.TwoRowYoungBidegreeDecomposition

abbrev SourceMatrix (m : ℕ) := MvPolynomial (Fin m × Fin m) ℂ

def sourceRowRoot {m : ℕ} (i j : Fin m) :
    Derivation ℂ (SourceMatrix m) (SourceMatrix m) :=
  ∑ k : Fin m,
    (MvPolynomial.X (i, k) : SourceMatrix m) •
      (MvPolynomial.pderiv (j, k) :
        Derivation ℂ (SourceMatrix m) (SourceMatrix m))

def sourceColumnRoot {m : ℕ} (i j : Fin m) :
    Derivation ℂ (SourceMatrix m) (SourceMatrix m) :=
  ∑ k : Fin m,
    (MvPolynomial.X (k, i) : SourceMatrix m) •
      (MvPolynomial.pderiv (k, j) :
        Derivation ℂ (SourceMatrix m) (SourceMatrix m))

@[simp] theorem sourceRowRoot_apply {m : ℕ}
    (i j : Fin m) (p : SourceMatrix m) :
    sourceRowRoot i j p =
      ∑ k : Fin m,
        MvPolynomial.X (i, k) * MvPolynomial.pderiv (j, k) p := by
  change
    (Derivation.coeFnAddMonoidHom
      (∑ k : Fin m,
        (MvPolynomial.X (i, k) : SourceMatrix m) •
          (MvPolynomial.pderiv (j, k) :
            Derivation ℂ (SourceMatrix m) (SourceMatrix m)))) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

@[simp] theorem sourceColumnRoot_apply {m : ℕ}
    (i j : Fin m) (p : SourceMatrix m) :
    sourceColumnRoot i j p =
      ∑ k : Fin m,
        MvPolynomial.X (k, i) * MvPolynomial.pderiv (k, j) p := by
  change
    (Derivation.coeFnAddMonoidHom
      (∑ k : Fin m,
        (MvPolynomial.X (k, i) : SourceMatrix m) •
          (MvPolynomial.pderiv (k, j) :
            Derivation ℂ (SourceMatrix m) (SourceMatrix m)))) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

def sourceRowDegree {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin m, d (i, j)

def sourceColumnDegree {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (j : Fin m) : ℕ :=
  ∑ i : Fin m, d (i, j)

theorem coeff_sourceRowRoot_self {m : ℕ}
    (p : SourceMatrix m) (i : Fin m)
    (d : Fin m × Fin m →₀ ℕ) :
    (sourceRowRoot i i p).coeff d =
      sourceRowDegree d i • p.coeff d := by
  rw [sourceRowRoot_apply, MvPolynomial.coeff_sum]
  simp_rw [coeff_X_mul_pderiv]
  rw [Finset.sum_nsmul_assoc]
  rfl

theorem coeff_sourceColumnRoot_self {m : ℕ}
    (p : SourceMatrix m) (i : Fin m)
    (d : Fin m × Fin m →₀ ℕ) :
    (sourceColumnRoot i i p).coeff d =
      sourceColumnDegree d i • p.coeff d := by
  rw [sourceColumnRoot_apply, MvPolynomial.coeff_sum]
  simp_rw [coeff_X_mul_pderiv]
  rw [Finset.sum_nsmul_assoc]
  rfl

theorem sourceRowDegree_eq_of_coeff_ne_zero {m : ℕ}
    (p : SourceMatrix m) (lam : Fin m → ℕ)
    (hp : ∀ i, sourceRowRoot i i p = (lam i : ℂ) • p)
    (d : Fin m × Fin m →₀ ℕ) (hd : p.coeff d ≠ 0)
    (i : Fin m) : sourceRowDegree d i = lam i := by
  have hcoeff := congrArg ((fun p => AddMonoidAlgebra.coeff p d)) (hp i)
  rw [coeff_sourceRowRoot_self, MvPolynomial.coeff_smul] at hcoeff
  have hmul :
      (sourceRowDegree d i : ℂ) * p.coeff d =
        (lam i : ℂ) * p.coeff d := by
    simpa [nsmul_eq_mul] using hcoeff
  exact_mod_cast mul_right_cancel₀ hd hmul

theorem sourceColumnDegree_eq_of_coeff_ne_zero {m : ℕ}
    (p : SourceMatrix m) (lam : Fin m → ℕ)
    (hp : ∀ i, sourceColumnRoot i i p = (lam i : ℂ) • p)
    (d : Fin m × Fin m →₀ ℕ) (hd : p.coeff d ≠ 0)
    (i : Fin m) : sourceColumnDegree d i = lam i := by
  have hcoeff := congrArg ((fun p => AddMonoidAlgebra.coeff p d)) (hp i)
  rw [coeff_sourceColumnRoot_self, MvPolynomial.coeff_smul] at hcoeff
  have hmul :
      (sourceColumnDegree d i : ℂ) * p.coeff d =
        (lam i : ℂ) * p.coeff d := by
    simpa [nsmul_eq_mul] using hcoeff
  exact_mod_cast mul_right_cancel₀ hd hmul

theorem coeff_X_mul_pderiv_ne {σ : Type*}
    (p : MvPolynomial σ ℂ) (a b : σ) (hab : a ≠ b)
    (d : σ →₀ ℕ) :
    (MvPolynomial.X a * MvPolynomial.pderiv b p).coeff d =
      if d a = 0 then 0 else
        (d b + 1 : ℕ) •
          p.coeff (d - Finsupp.single a 1 + Finsupp.single b 1) := by
  classical
  rw [MvPolynomial.coeff_X_mul']
  by_cases ha : d a = 0
  · have hna : a ∉ d.support :=
      Finsupp.notMem_support_iff.mpr ha
    simp [ha, hna]
  · have hma : a ∈ d.support :=
      Finsupp.mem_support_iff.mpr ha
    rw [if_pos hma, MvPolynomial.coeff_pderiv, if_neg ha]
    have hneq : a ≠ b := hab
    have hsub :
        (d - (Finsupp.single a 1 : σ →₀ ℕ)) b = d b := by
      simp [Finsupp.sub_apply, Finsupp.single_eq_of_ne hab.symm]
    rw [hsub]
    simp [nsmul_eq_mul, mul_comm]

@[simp] theorem sourceRowRoot_X {m : ℕ}
    (i j a b : Fin m) :
    sourceRowRoot i j (MvPolynomial.X (a, b) : SourceMatrix m) =
      if j = a then MvPolynomial.X (i, b) else 0 := by
  classical
  rw [sourceRowRoot_apply]
  by_cases h : j = a
  · subst a
    simp [MvPolynomial.pderiv_X, Pi.single_apply]
  · simp [MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm h]

@[simp] theorem sourceColumnRoot_X {m : ℕ}
    (i j a b : Fin m) :
    sourceColumnRoot i j (MvPolynomial.X (a, b) : SourceMatrix m) =
      if j = b then MvPolynomial.X (a, i) else 0 := by
  classical
  rw [sourceColumnRoot_apply]
  by_cases h : j = b
  · subst b
    simp [MvPolynomial.pderiv_X, Pi.single_apply]
  · simp [MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm h]

theorem sourceRowRoot_sourceLeadingMinor_self {r : ℕ}
    (i k : Fin (r + 1)) :
    sourceRowRoot i i (sourceLeadingMinor k) =
      if i ≤ k then sourceLeadingMinor k else 0 := by
  classical
  unfold sourceLeadingMinor
  by_cases hi : i.val ≤ k.val
  · let ii : Fin (k.val + 1) := ⟨i.val, by omega⟩
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [if_pos (show i ≤ k from hi), derivation_det_singleRow
      (sourceRowRoot i i)
      (fun a b : Fin (k.val + 1) =>
        MvPolynomial.X (minorIndex k a, minorIndex k b)) ii]
    · have hrow :
          (fun b : Fin (k.val + 1) =>
            sourceRowRoot i i
              (MvPolynomial.X (minorIndex k ii, minorIndex k b))) =
          (fun b : Fin (k.val + 1) =>
            MvPolynomial.X (minorIndex k ii, minorIndex k b)) := by
        funext b
        rw [sourceRowRoot_X, hii, if_pos rfl]
      erw [hrow, Matrix.updateRow_eq_self]
    · intro a b hab
      rw [sourceRowRoot_X]
      have hne : i ≠ minorIndex k a := by
        intro heq
        apply hab
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change i.val = a.val at hv
        exact hv.symm
      simp [hne]
  · rw [if_neg (show ¬ i ≤ k from hi)]
    apply derivation_det_eq_zero
    intro a b
    rw [sourceRowRoot_X]
    have hne : i ≠ minorIndex k a := by
      intro heq
      have hv := congrArg Fin.val heq
      change i.val = a.val at hv
      have ha := a.isLt
      omega
    simp [hne]

theorem sourceColumnRoot_sourceLeadingMinor_self {r : ℕ}
    (i k : Fin (r + 1)) :
    sourceColumnRoot i i (sourceLeadingMinor k) =
      if i ≤ k then sourceLeadingMinor k else 0 := by
  classical
  unfold sourceLeadingMinor
  by_cases hi : i.val ≤ k.val
  · let ii : Fin (k.val + 1) := ⟨i.val, by omega⟩
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [if_pos (show i ≤ k from hi), derivation_det_singleColumn
      (sourceColumnRoot i i)
      (fun a b : Fin (k.val + 1) =>
        MvPolynomial.X (minorIndex k a, minorIndex k b)) ii]
    · have hcol :
          (fun a : Fin (k.val + 1) =>
            sourceColumnRoot i i
              (MvPolynomial.X (minorIndex k a, minorIndex k ii))) =
          (fun a : Fin (k.val + 1) =>
            MvPolynomial.X (minorIndex k a, minorIndex k ii)) := by
        funext a
        rw [sourceColumnRoot_X, hii, if_pos rfl]
      erw [hcol, Matrix.updateCol_eq_self]
    · intro a b hab
      rw [sourceColumnRoot_X]
      have hne : i ≠ minorIndex k b := by
        intro heq
        apply hab
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change i.val = b.val at hv
        exact hv.symm
      simp [hne]
  · rw [if_neg (show ¬ i ≤ k from hi)]
    apply derivation_det_eq_zero
    intro a b
    rw [sourceColumnRoot_X]
    have hne : i ≠ minorIndex k b := by
      intro heq
      have hv := congrArg Fin.val heq
      change i.val = b.val at hv
      have hb := b.isLt
      omega
    simp [hne]

theorem sourceRowRoot_sourceLeadingMinor_upper {r : ℕ}
    (i j : Fin (r + 1)) (hij : i < j) (k : Fin (r + 1)) :
    sourceRowRoot i j (sourceLeadingMinor k) = 0 := by
  classical
  unfold sourceLeadingMinor
  by_cases hj : j.val ≤ k.val
  · let jj : Fin (k.val + 1) := ⟨j.val, by omega⟩
    let ii : Fin (k.val + 1) := ⟨i.val, by
      have hijv : i.val < j.val := hij
      omega⟩
    have hjj : minorIndex k jj = j := Fin.ext rfl
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [derivation_det_singleRow (sourceRowRoot i j)
      (fun a b : Fin (k.val + 1) =>
        MvPolynomial.X (minorIndex k a, minorIndex k b)) jj]
    · have hrow :
          (fun b : Fin (k.val + 1) =>
            sourceRowRoot i j
              (MvPolynomial.X (minorIndex k jj, minorIndex k b))) =
          (fun b : Fin (k.val + 1) =>
            MvPolynomial.X (minorIndex k ii, minorIndex k b)) := by
        funext b
        rw [sourceRowRoot_X, hjj, hii, if_pos rfl]
      rw [hrow]
      apply Matrix.det_updateRow_eq_zero
      intro heq
      have hv := congrArg Fin.val heq
      have hijv : i.val < j.val := hij
      change i.val = j.val at hv
      omega
    · intro a b hab
      rw [sourceRowRoot_X]
      have hne : j ≠ minorIndex k a := by
        intro heq
        apply hab
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change j.val = a.val at hv
        exact hv.symm
      simp [hne]
  · apply derivation_det_eq_zero
    intro a b
    rw [sourceRowRoot_X]
    have hne : j ≠ minorIndex k a := by
      intro heq
      have hv := congrArg Fin.val heq
      change j.val = a.val at hv
      have ha := a.isLt
      omega
    simp [hne]

theorem sourceRowRoot_sourceHighestWeightPolynomial_self {r : ℕ}
    (e : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    sourceRowRoot i i (sourceHighestWeightPolynomial e) =
      (determinantWeight e i : ℂ) • sourceHighestWeightPolynomial e := by
  classical
  unfold sourceHighestWeightPolynomial determinantWeight
  rw [Nat.cast_sum]
  apply derivation_prod_eigen (sourceRowRoot i i) Finset.univ
    (fun k : Fin (r + 1) => sourceLeadingMinor k ^ e k)
    (fun k => if i ≤ k then e k else 0)
  intro k _
  rw [(sourceRowRoot i i).leibniz_pow,
    sourceRowRoot_sourceLeadingMinor_self]
  by_cases hik : i ≤ k
  · simp only [hik, if_true]
    cases e k with
    | zero => simp
    | succ m =>
        simp [Algebra.smul_def, pow_succ, smul_eq_mul]
  · simp [hik]

theorem sourceColumnRoot_sourceHighestWeightPolynomial_self {r : ℕ}
    (e : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    sourceColumnRoot i i (sourceHighestWeightPolynomial e) =
      (determinantWeight e i : ℂ) • sourceHighestWeightPolynomial e := by
  classical
  unfold sourceHighestWeightPolynomial determinantWeight
  rw [Nat.cast_sum]
  apply derivation_prod_eigen (sourceColumnRoot i i) Finset.univ
    (fun k : Fin (r + 1) => sourceLeadingMinor k ^ e k)
    (fun k => if i ≤ k then e k else 0)
  intro k _
  rw [(sourceColumnRoot i i).leibniz_pow,
    sourceColumnRoot_sourceLeadingMinor_self]
  by_cases hik : i ≤ k
  · simp only [hik, if_true]
    cases e k with
    | zero => simp
    | succ m =>
        simp [Algebra.smul_def, pow_succ, smul_eq_mul]
  · simp [hik]

theorem sourceRowRoot_sourceHighestWeightPolynomial_upper {r : ℕ}
    (e : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) (hij : i < j) :
    sourceRowRoot i j (sourceHighestWeightPolynomial e) = 0 := by
  classical
  unfold sourceHighestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(sourceRowRoot i j).leibniz_pow,
    sourceRowRoot_sourceLeadingMinor_upper i j hij k]
  simp

def sourceDiagonalEvaluation {m : ℕ} : Fin m × Fin m → ℂ :=
  fun z => if z.1 = z.2 then 1 else 0

theorem eval_sourceLeadingMinor {r : ℕ} (k : Fin (r + 1)) :
    MvPolynomial.eval sourceDiagonalEvaluation
      (sourceLeadingMinor k) = 1 := by
  unfold sourceLeadingMinor
  erw [(MvPolynomial.eval sourceDiagonalEvaluation).map_det]
  have hmatrix :
      (fun i j : Fin (k.val + 1) =>
        MvPolynomial.eval sourceDiagonalEvaluation
          (MvPolynomial.X (minorIndex k i, minorIndex k j))) =
      (1 : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) ℂ) := by
    ext i j
    simp [sourceDiagonalEvaluation, Matrix.one_apply,
      minorIndex, Fin.ext_iff]
  change
    Matrix.det (fun i j : Fin (k.val + 1) =>
      MvPolynomial.eval sourceDiagonalEvaluation
        (MvPolynomial.X (minorIndex k i, minorIndex k j))) = 1
  rw [hmatrix, Matrix.det_one]

theorem eval_sourceHighestWeightPolynomial {r : ℕ}
    (e : Fin (r + 1) → ℕ) :
    MvPolynomial.eval sourceDiagonalEvaluation
      (sourceHighestWeightPolynomial e) = 1 := by
  simp [sourceHighestWeightPolynomial, eval_sourceLeadingMinor]

end BideterminantHighestLine

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungTwoRowLieIrreducibility

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungMixedGapLieGram

def polynomialComplexification {r n : ℕ} :
    PolynomialSpace r n →ₗ[ℝ]
      MvPolynomial (Fin ((r + 1) * n)) ℂ where
  toFun := MvPolynomial.map Complex.ofRealHom
  map_add' p q := map_add (MvPolynomial.map Complex.ofRealHom) p q
  map_smul' c p := by
    apply MvPolynomial.ext
    intro d
    simp [MvPolynomial.coeff_map, MvPolynomial.coeff_smul]

@[simp] theorem polynomialComplexification_apply
    {r n : ℕ} (p : PolynomialSpace r n) :
    polynomialComplexification p =
      MvPolynomial.map Complex.ofRealHom p := rfl

@[simp] theorem polynomialRealPart_complexification
    {r n : ℕ} (p : PolynomialSpace r n) :
    polynomialRealPart (polynomialComplexification p) = p := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_polynomialRealPart, MvPolynomial.coeff_map]

@[simp] theorem polynomialImaginaryPart_complexification
    {r n : ℕ} (p : PolynomialSpace r n) :
    polynomialImaginaryPart (polynomialComplexification p) = 0 := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_polynomialImaginaryPart, MvPolynomial.coeff_map]

theorem polynomialRealPart_complex_smul {r n : ℕ} (c : ℂ)
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialRealPart (c • p) =
      c.re • polynomialRealPart p -
        c.im • polynomialImaginaryPart p := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_polynomialRealPart, coeff_polynomialImaginaryPart,
    MvPolynomial.coeff_smul, Complex.mul_re]

theorem polynomialImaginaryPart_complex_smul {r n : ℕ} (c : ℂ)
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialImaginaryPart (c • p) =
      c.re • polynomialImaginaryPart p +
        c.im • polynomialRealPart p := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_polynomialRealPart, coeff_polynomialImaginaryPart,
    MvPolynomial.coeff_smul, Complex.mul_im]

def polynomialComplexSpan {r n : ℕ}
    (W : Submodule ℝ (PolynomialSpace r n)) :
    Submodule ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  Submodule.span ℂ (polynomialComplexification '' (W : Set (PolynomialSpace r n)))

theorem realPart_imaginaryPart_mem_of_mem_polynomialComplexSpan
    {r n : ℕ} (W : Submodule ℝ (PolynomialSpace r n))
    (z : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hz : z ∈ polynomialComplexSpan W) :
    polynomialRealPart z ∈ W ∧ polynomialImaginaryPart z ∈ W := by
  change z ∈ Submodule.span ℂ
    (polynomialComplexification '' (W : Set (PolynomialSpace r n))) at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := hz
    have hreal : polynomialRealPart
        (MvPolynomial.map Complex.ofRealHom p) = p := by
      simpa only [polynomialComplexification_apply] using
        polynomialRealPart_complexification p
    have himag : polynomialImaginaryPart
        (MvPolynomial.map Complex.ofRealHom p) = 0 := by
      simpa only [polynomialComplexification_apply] using
        polynomialImaginaryPart_complexification p
    exact ⟨hreal.symm ▸ hp, himag.symm ▸ W.zero_mem⟩
  · simp
  · intro z w _ _ ihz ihw
    rw [map_add, map_add]
    exact ⟨W.add_mem ihz.1 ihw.1,
      W.add_mem ihz.2 ihw.2⟩
  · intro c z _ ih
    rw [polynomialRealPart_complex_smul,
      polynomialImaginaryPart_complex_smul]
    exact ⟨W.sub_mem (W.smul_mem c.re ih.1)
      (W.smul_mem c.im ih.2),
      W.add_mem (W.smul_mem c.re ih.2)
        (W.smul_mem c.im ih.1)⟩

theorem polynomialComplexSpan_inf_eq_bot_of_inf_eq_bot
    {r n : ℕ}
    (W U : Submodule ℝ (PolynomialSpace r n))
    (hdisjoint : W ⊓ U = ⊥) :
    polynomialComplexSpan W ⊓ polynomialComplexSpan U = ⊥ := by
  apply bot_unique
  intro z hz
  obtain ⟨hzW, hzU⟩ := Submodule.mem_inf.mp hz
  have hW := realPart_imaginaryPart_mem_of_mem_polynomialComplexSpan W z hzW
  have hU := realPart_imaginaryPart_mem_of_mem_polynomialComplexSpan U z hzU
  have hreal : polynomialRealPart z = 0 := by
    have hmem : polynomialRealPart z ∈ W ⊓ U :=
      Submodule.mem_inf.mpr ⟨hW.1, hU.1⟩
    rw [hdisjoint] at hmem
    simpa using hmem
  have himag : polynomialImaginaryPart z = 0 := by
    have hmem : polynomialImaginaryPart z ∈ W ⊓ U :=
      Submodule.mem_inf.mpr ⟨hW.2, hU.2⟩
    rw [hdisjoint] at hmem
    simpa using hmem
  have hz0 : z = 0 := by
    apply MvPolynomial.ext
    intro d
    apply Complex.ext
    · simpa [coeff_polynomialRealPart] using
        congrArg (fun p : PolynomialSpace r n => p.coeff d) hreal
    · simpa [coeff_polynomialImaginaryPart] using
        congrArg (fun p : PolynomialSpace r n => p.coeff d) himag
  simp [hz0]

theorem polynomialComplexSpan_ne_bot_of_ne_bot
    {r n : ℕ} (W : Submodule ℝ (PolynomialSpace r n))
    (hW : W ≠ ⊥) :
    polynomialComplexSpan W ≠ ⊥ := by
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  intro hbot
  have hmem : polynomialComplexification p ∈ polynomialComplexSpan W :=
    Submodule.subset_span ⟨p, hp, rfl⟩
  rw [hbot] at hmem
  have hzero : polynomialComplexification p = 0 := by
    simpa using hmem
  apply hp0
  calc
    p = polynomialRealPart (polynomialComplexification p) :=
      (polynomialRealPart_complexification p).symm
    _ = polynomialRealPart 0 := congrArg polynomialRealPart hzero
    _ = 0 := map_zero polynomialRealPart

theorem complexSpan_invariant
    {V Z I : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℂ Z] [Module ℝ Z]
    [IsScalarTower ℝ ℂ Z]
    (e : V →ₗ[ℝ] Z)
    (R : I → V →ₗ[ℝ] V)
    (RC : I → Z →ₗ[ℂ] Z)
    (hcomm : ∀ (i : I) (v : V), RC i (e v) = e (R i v))
    (W : Submodule ℝ V)
    (hW : ∀ (i : I) (v : V), v ∈ W → R i v ∈ W)
    (i : I) (z : Z)
    (hz : z ∈ Submodule.span ℂ (e '' (W : Set V))) :
    RC i z ∈ Submodule.span ℂ (e '' (W : Set V)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · intro z hz
    rcases hz with ⟨v, hv, rfl⟩
    rw [hcomm]
    exact Submodule.subset_span ⟨R i v, hW i v hv, rfl⟩
  · simp
  · intro z w _ _ ihz ihw
    rw [map_add]
    exact (Submodule.span ℂ (e '' (W : Set V))).add_mem ihz ihw
  · intro c z _ ih
    rw [map_smul]
    exact (Submodule.span ℂ (e '' (W : Set V))).smul_mem c ih

def complexAmbientCoordinateDerivation {r n : ℕ} (a b : Fin n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ i : Fin (r + 1),
    (MvPolynomial.X (variableIndex i a) :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      (MvPolynomial.pderiv (variableIndex i b) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ))

@[simp] theorem complexAmbientCoordinateDerivation_apply
    {r n : ℕ} (a b : Fin n)
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexAmbientCoordinateDerivation (r := r) a b p =
      ∑ i : Fin (r + 1),
        MvPolynomial.X (variableIndex i a) *
          MvPolynomial.pderiv (variableIndex i b) p := by
  change
    (Derivation.coeFnAddMonoidHom
      (∑ i : Fin (r + 1),
        (MvPolynomial.X (variableIndex i a) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          (MvPolynomial.pderiv (variableIndex i b) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem complexAmbientCoordinateDerivation_complexification
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    complexAmbientCoordinateDerivation (r := r) a b
        (polynomialComplexification p) =
      polynomialComplexification (ambientCoordinateDerivation a b p) := by
  rw [complexAmbientCoordinateDerivation_apply,
    ambientCoordinateDerivation_apply]
  change
    (∑ i : Fin (r + 1),
      MvPolynomial.X (variableIndex i a) *
        MvPolynomial.pderiv (variableIndex i b)
          (MvPolynomial.map Complex.ofRealHom p)) =
      MvPolynomial.map Complex.ofRealHom
        (∑ i : Fin (r + 1), MvPolynomial.X (variableIndex i a) *
          MvPolynomial.pderiv (variableIndex i b) p)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]

def complexAmbientRotation {r n : ℕ} (a b : Fin n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  complexAmbientCoordinateDerivation (r := r) a b -
    complexAmbientCoordinateDerivation (r := r) b a

theorem complexAmbientRotation_complexification
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    complexAmbientRotation (r := r) a b
        (polynomialComplexification p) =
      polynomialComplexification (ambientRotation a b p) := by
  change
    complexAmbientCoordinateDerivation (r := r) a b
          (polynomialComplexification p) -
        complexAmbientCoordinateDerivation (r := r) b a
          (polynomialComplexification p) =
      polynomialComplexification
        (ambientCoordinateDerivation a b p -
          ambientCoordinateDerivation b a p)
  rw [complexAmbientCoordinateDerivation_complexification,
    complexAmbientCoordinateDerivation_complexification, map_sub]

def youngRealPolynomialImage {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) :
    Submodule ℝ (PolynomialSpace r n) :=
  Submodule.map (harmonicYoungSubmodule lam).subtype W

theorem youngRealPolynomialImage_le {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) :
    youngRealPolynomialImage lam W ≤ harmonicYoungSubmodule lam := by
  rintro _ ⟨p, _, rfl⟩
  exact p.property

theorem youngRealPolynomialImage_ne_bot_of_ne_bot {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : W ≠ ⊥) : youngRealPolynomialImage lam W ≠ ⊥ := by
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  intro hbot
  have hmem : (p : PolynomialSpace r n) ∈
      youngRealPolynomialImage lam W :=
    ⟨p, hp, rfl⟩
  rw [hbot] at hmem
  apply hp0
  apply Subtype.ext
  simpa using hmem

theorem youngRealPolynomialImage_inf_orthogonal_eq_bot {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) :
    youngRealPolynomialImage lam W ⊓
      youngRealPolynomialImage lam Wᗮ = ⊥ := by
  apply bot_unique
  intro z hz
  obtain ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ :=
    Submodule.mem_inf.mp hz
  have hpq : p = q := by
    apply Subtype.ext
    exact hpz.trans hqz.symm
  have hinner := (Submodule.mem_orthogonal W q).mp hq p hp
  rw [hpq] at hinner
  have hqzero : q = 0 := by
    by_contra hne
    have hpos := real_inner_self_pos.mpr hne
    linarith
  have hzzero : z = 0 := by
    rw [← hpz, hpq, hqzero]
    rfl
  simp [hzzero]

def youngComplexPolynomialSpan {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) :
    Submodule ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  polynomialComplexSpan (youngRealPolynomialImage lam W)

def fullYoungComplexPolynomialSpan {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Submodule ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  polynomialComplexSpan (harmonicYoungSubmodule lam)

theorem youngComplexPolynomialSpan_le_full {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) :
    youngComplexPolynomialSpan lam W ≤
      fullYoungComplexPolynomialSpan lam := by
  apply Submodule.span_mono
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, youngRealPolynomialImage_le lam W hp, rfl⟩

theorem youngComplexPolynomialSpan_ne_bot_of_ne_bot {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : W ≠ ⊥) : youngComplexPolynomialSpan lam W ≠ ⊥ :=
  polynomialComplexSpan_ne_bot_of_ne_bot _
    (youngRealPolynomialImage_ne_bot_of_ne_bot lam W hW)

theorem youngComplexPolynomialSpan_inf_orthogonal_eq_bot {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) :
    youngComplexPolynomialSpan lam W ⊓
      youngComplexPolynomialSpan lam Wᗮ = ⊥ :=
  polynomialComplexSpan_inf_eq_bot_of_inf_eq_bot _ _
    (youngRealPolynomialImage_inf_orthogonal_eq_bot lam W)

def rootOperatorWord {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (E : I → V →ₗ[K] V) : List I → V →ₗ[K] V
  | [] => LinearMap.id
  | i :: w => (rootOperatorWord E w).comp (E i)

@[simp] theorem rootOperatorWord_nil {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (E : I → V →ₗ[K] V) :
    rootOperatorWord E [] = LinearMap.id := rfl

@[simp] theorem rootOperatorWord_cons_apply {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (E : I → V →ₗ[K] V) (i : I) (w : List I) (v : V) :
    rootOperatorWord E (i :: w) v = rootOperatorWord E w (E i v) := rfl

end HigherYoungTwoRowLieIrreducibility

namespace HigherYoungCyclicHighestSchur

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem commute_rootOperatorWord
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (R : I → V →ₗ[K] V) (A : V →ₗ[K] V)
    (hcomm : ∀ i, A.comp (R i) = (R i).comp A)
    (w : List I) :
    A.comp (rootOperatorWord R w) = (rootOperatorWord R w).comp A := by
  induction w with
  | nil => simp [rootOperatorWord]
  | cons i w ih =>
      change A.comp ((rootOperatorWord R w).comp (R i)) =
        ((rootOperatorWord R w).comp (R i)).comp A
      rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc,
        hcomm i, ← LinearMap.comp_assoc]

def operatorWordSpan
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (R : I → V →ₗ[K] V) (v : V) : Submodule K V :=
  Submodule.span K (Set.range (fun w : List I => rootOperatorWord R w v))

def operatorWordPairSpan
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (R : I → V →ₗ[K] V) (v w : V) : Submodule K V :=
  operatorWordSpan R v ⊔ operatorWordSpan R w

theorem eq_smul_id_of_cyclic_eigenpair
    {K V I : Type*} [CommRing K]
    [AddCommGroup V] [Module K V]
    (R : I → V →ₗ[K] V) (A : V →ₗ[K] V)
    (hcomm : ∀ i, A.comp (R i) = (R i).comp A)
    (v w : V) (c : K)
    (hv : A v = c • v) (hw : A w = c • w)
    (hcyclic : operatorWordPairSpan R v w = ⊤) :
    A = c • LinearMap.id := by
  let E : Submodule K V := LinearMap.ker (A - c • LinearMap.id)
  have hvE : v ∈ E := by
    change A v - c • v = 0
    rw [hv, sub_self]
  have hwE : w ∈ E := by
    change A w - c • w = 0
    rw [hw, sub_self]
  have hword : ∀ (u : V), u ∈ E → operatorWordSpan R u ≤ E := by
    intro u hu
    rw [operatorWordSpan, Submodule.span_le]
    rintro _ ⟨word, rfl⟩
    change A (rootOperatorWord R word u) -
      c • rootOperatorWord R word u = 0
    have h := LinearMap.congr_fun
      (commute_rootOperatorWord R A hcomm word) u
    change A (rootOperatorWord R word u) =
      rootOperatorWord R word (A u) at h
    have hAu : A u = c • u := sub_eq_zero.mp hu
    rw [h, hAu, map_smul, sub_self]
  have htop : E = ⊤ := by
    apply top_unique
    rw [← hcyclic]
    exact sup_le (hword v hvE) (hword w hwE)
  have hzero : A - c • LinearMap.id = 0 :=
    LinearMap.ker_eq_top.mp htop
  exact sub_eq_zero.mp hzero

theorem complex_eigenpair_im_eq_zero_of_symmetric
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric)
    (v w : V) (a b : ℝ)
    (hv : A v = a • v - b • w)
    (hw : A w = b • v + a • w)
    (hne : v ≠ 0 ∨ w ≠ 0) : b = 0 := by
  have hsym := hA v w
  rw [hv, hw, inner_sub_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right] at hsym
  have hsum : 0 < ⟪v, v⟫_ℝ + ⟪w, w⟫_ℝ := by
    rcases hne with hvne | hwne
    · exact add_pos_of_pos_of_nonneg
        (real_inner_self_pos.mpr hvne) real_inner_self_nonneg
    · exact add_pos_of_nonneg_of_pos
        real_inner_self_nonneg (real_inner_self_pos.mpr hwne)
  nlinarith

theorem symmetric_eq_smul_id_of_complex_cyclic_eigenvector
    {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : I → V →ₗ[ℝ] V) (A : V →ₗ[ℝ] V)
    (hA : A.IsSymmetric)
    (hcomm : ∀ i, A.comp (R i) = (R i).comp A)
    (v w : V) (c : ℂ)
    (hv : A v = c.re • v - c.im • w)
    (hw : A w = c.im • v + c.re • w)
    (hne : v ≠ 0 ∨ w ≠ 0)
    (hcyclic : operatorWordPairSpan R v w = ⊤) :
    A = c.re • LinearMap.id := by
  have him : c.im = 0 :=
    complex_eigenpair_im_eq_zero_of_symmetric A hA v w
      c.re c.im hv hw hne
  apply eq_smul_id_of_cyclic_eigenpair R A hcomm v w c.re
    (by simpa [him] using hv)
    (by simpa [him] using hw)
    hcyclic

def dominantHighestRealVector {r n : ℕ}
    (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    HarmonicYoungSpace (n := n) lam :=
  ⟨polynomialRealPart
      (dominantHighestWeightWitness hn lam hdom).polynomial,
    (dominantHighestWeightWitness hn lam hdom).realPart_mem⟩

def dominantHighestImaginaryVector {r n : ℕ}
    (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    HarmonicYoungSpace (n := n) lam :=
  ⟨polynomialImaginaryPart
      (dominantHighestWeightWitness hn lam hdom).polynomial,
    (dominantHighestWeightWitness hn lam hdom).imaginaryPart_mem⟩

theorem dominantHighestRealVector_ne_zero_or_imaginary_ne_zero
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    dominantHighestRealVector hn lam hdom ≠ 0 ∨
      dominantHighestImaginaryVector hn lam hdom ≠ 0 := by
  rcases polynomialRealPart_ne_zero_or_polynomialImaginaryPart_ne_zero
    (dominantHighestWeightWitness hn lam hdom).nonzero with hreal | himag
  · left
    intro hzero
    apply hreal
    exact congrArg Subtype.val hzero
  · right
    intro hzero
    apply himag
    exact congrArg Subtype.val hzero

def dominantHighestRotationWordSpan {r n : ℕ}
    (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Submodule ℝ (HarmonicYoungSpace (n := n) lam) :=
  operatorWordPairSpan (youngRotationFamily lam)
    (dominantHighestRealVector hn lam hdom)
    (dominantHighestImaginaryVector hn lam hdom)

theorem youngSymmetricRotationIntertwiner_eq_smul_id_of_dominantCyclicHighest
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hA : A.IsSymmetric)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation lam a b) =
        (youngAmbientRotation lam a b).comp A)
    (c : ℂ)
    (hreal : A (dominantHighestRealVector hn lam hdom) =
      c.re • dominantHighestRealVector hn lam hdom -
        c.im • dominantHighestImaginaryVector hn lam hdom)
    (himaginary : A (dominantHighestImaginaryVector hn lam hdom) =
      c.im • dominantHighestRealVector hn lam hdom +
        c.re • dominantHighestImaginaryVector hn lam hdom)
    (hcyclic : dominantHighestRotationWordSpan hn lam hdom = ⊤) :
    A = c.re • LinearMap.id := by
  apply symmetric_eq_smul_id_of_complex_cyclic_eigenvector
    (youngRotationFamily lam) A hA
    (fun ab => hcomm ab.1 ab.2)
    (dominantHighestRealVector hn lam hdom)
    (dominantHighestImaginaryVector hn lam hdom)
    c hreal himaginary
    (dominantHighestRealVector_ne_zero_or_imaginary_ne_zero
      hn lam hdom)
  exact hcyclic

#print axioms youngSymmetricRotationIntertwiner_eq_smul_id_of_dominantCyclicHighest

end HigherYoungCyclicHighestSchur

end

end Spherical

end MetricCodes

/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 92977–98317.
-/
import OpenMetric15

set_option maxHeartbeats 800000


noncomputable section

set_option autoImplicit false

namespace MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedChevalleyEilenberg_exact
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) :
    LinearMap.range
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
      LinearMap.ker
        (weightedChevalleyEilenbergDifferential n lam k) := by
  exact weightedChevalleyEilenberg_exact_of_hodge_root_identities lam hdom
    (weightedExteriorActionHodge_eq_diagonal_add_offDiagonal lam)
    (rootJointHarmonicActionBracketMixed_add_upperStructure_eq_zero lam)
    (rootJointHarmonicBracketActionMixed_add_lowerStructure_eq_zero lam)

end MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

namespace MetricCodes.Spherical.HigherHarmonicYoung

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

theorem weyl_dimension_eq_finrank_harmonicYoung
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) := by
  apply weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExactness hn lam
  intro k _
  exact weightedChevalleyEilenberg_exact lam hdom

end MetricCodes.Spherical.HigherHarmonicYoung

end

namespace MetricCodes

namespace Spherical

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherHarmonicYoung.AllRankFischerGramWeylRecurrence

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaiseLowerTensorTrace
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

@[simp] theorem loweredInternalYoungWeight_raiseWeight
    {r : ℕ} (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    loweredInternalYoungWeight (raiseWeight low row) row = low := by
  funext j
  by_cases hj : j = row
  · subst j
    simp [loweredInternalYoungWeight, raiseWeight]
  · simp [loweredInternalYoungWeight, raiseWeight, hj]

theorem finrank_raiseWeight_eq_finrank_mul_weylEdgeRatio
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (hlow : FiniteInterlacing n low mu)
    (hhigh : FiniteInterlacing n (raiseWeight low row) mu) :
    (Module.finrank ℝ
      (HarmonicYoungSpace (n := n) (raiseWeight low row)) : ℝ) =
      (Module.finrank ℝ
        (HarmonicYoungSpace (n := n) low) : ℝ) *
        weylEdgeRatio n low row := by
  calc
    (Module.finrank ℝ
      (HarmonicYoungSpace (n := n) (raiseWeight low row)) : ℝ) =
        HigherHierarchy.Weyl.dimension n (raiseWeight low row) :=
      (weyl_dimension_eq_finrank_harmonicYoung
        hhigh.1 (raiseWeight low row) hhigh.antitone_ambient).symm
    _ = HigherHierarchy.Weyl.dimension n low *
          weylEdgeRatio n low row :=
      weylDimension_raiseWeight row hlow
    _ = (Module.finrank ℝ
          (HarmonicYoungSpace (n := n) low) : ℝ) *
          weylEdgeRatio n low row := by
      rw [weyl_dimension_eq_finrank_harmonicYoung
        hlow.1 low hlow.antitone_ambient]

theorem arbitraryRowRaiseTensorGramScalar_eq_lowerGram_mul_weylEdgeRatio
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (hlow : FiniteInterlacing n low mu)
    (hhigh : FiniteInterlacing n (raiseWeight low row) mu) :
    arbitraryRowRaiseTensorGramScalar (n := n)
        (raiseWeight low row) row =
      internalRowLowerGramScalar (raiseWeight low row) row *
        weylEdgeRatio n low row := by
  unfold arbitraryRowRaiseTensorGramScalar
  rw [loweredInternalYoungWeight_raiseWeight,
    finrank_raiseWeight_eq_finrank_mul_weylEdgeRatio
      low mu row hlow hhigh]
  have hstable : 2 * r + 4 ≤ n := hlow.1
  have hdimension :
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) low) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (finrank_harmonicYoung_pos_of_antitone
        (by omega : 2 * (r + 1) ≤ n) low hlow.antitone_ambient)
  field_simp [hdimension]

end HigherHarmonicYoung.AllRankFischerGramWeylRecurrence

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators

namespace HigherYoungArbitraryRankColumnHighestCoefficientDescent

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherYoungAllRankSourceCoefficientStraightening

def sourceMatrixTranspose (m : ℕ) :
    SourceMatrix m ≃ₐ[ℂ] SourceMatrix m :=
  MvPolynomial.renameEquiv ℂ (Equiv.prodComm (Fin m) (Fin m))

def sourceExponentTranspose {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) : Fin m × Fin m →₀ ℕ :=
  Finsupp.mapDomain (Equiv.prodComm (Fin m) (Fin m)) d

@[simp] theorem sourceMatrixTranspose_X {m : ℕ}
    (i j : Fin m) :
    sourceMatrixTranspose m (MvPolynomial.X (i, j)) =
      MvPolynomial.X (j, i) := by
  simp [sourceMatrixTranspose]

theorem sourceMatrixTranspose_pderiv {m : ℕ}
    (i j : Fin m) (p : SourceMatrix m) :
    sourceMatrixTranspose m (MvPolynomial.pderiv (i, j) p) =
      MvPolynomial.pderiv (j, i) (sourceMatrixTranspose m p) := by
  simpa [sourceMatrixTranspose] using
    (MvPolynomial.pderiv_rename
      (Equiv.prodComm (Fin m) (Fin m)).injective (i, j) p).symm

theorem sourceMatrixTranspose_columnRoot {m : ℕ}
    (i j : Fin m) (p : SourceMatrix m) :
    sourceMatrixTranspose m (sourceColumnRoot i j p) =
      sourceRowRoot i j (sourceMatrixTranspose m p) := by
  rw [sourceColumnRoot_apply, sourceRowRoot_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul, sourceMatrixTranspose_X,
    sourceMatrixTranspose_pderiv]

@[simp] theorem sourceExponentTranspose_apply {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m) :
    sourceExponentTranspose d (i, j) = d (j, i) := by
  have h := Finsupp.mapDomain_apply_of_injective
    (Equiv.prodComm (Fin m) (Fin m)).injective d (j, i)
  simpa [sourceExponentTranspose] using h

@[simp] theorem sourceExponentTranspose_transpose {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) :
    sourceExponentTranspose (sourceExponentTranspose d) = d := by
  ext ⟨i, j⟩
  simp

theorem sourceMatrixTranspose_coeff {m : ℕ}
    (p : SourceMatrix m) (d : Fin m × Fin m →₀ ℕ) :
    (sourceMatrixTranspose m p).coeff (sourceExponentTranspose d) =
      p.coeff d := by
  exact MvPolynomial.coeff_rename_mapDomain
    (Equiv.prodComm (Fin m) (Fin m))
    (Equiv.prodComm (Fin m) (Fin m)).injective p d

theorem exists_lowerTriangular_coeff_ne_zero_of_columnHighest
    {m : ℕ} (p : SourceMatrix m) (hp : p ≠ 0)
    (hhighest : ∀ i j : Fin m, i < j → sourceColumnRoot i j p = 0) :
    ∃ d : Fin m × Fin m →₀ ℕ,
      p.coeff d ≠ 0 ∧
        ∀ i j : Fin m, i < j → d (i, j) = 0 := by
  classical
  let q := sourceMatrixTranspose m p
  have hq : q ≠ 0 := by
    intro hzero
    apply hp
    exact (sourceMatrixTranspose m).injective
      (by simpa [q] using hzero)
  have hrow : ∀ i j : Fin m, i < j → sourceRowRoot i j q = 0 := by
    intro i j hij
    dsimp [q]
    rw [← sourceMatrixTranspose_columnRoot,
      hhighest i j hij, map_zero]
  have hex : ∃ e : Fin m × Fin m →₀ ℕ,
      belowDiagonalMass e = 0 ∧ q.coeff e ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hq
      (eq_zero_of_upperRoots_of_massZero_coeff q hrow hnone)
  obtain ⟨e, he, hcoeff⟩ := hex
  refine ⟨sourceExponentTranspose e, ?_, ?_⟩
  · intro hzero
    apply hcoeff
    dsimp [q]
    rw [← sourceMatrixTranspose_coeff p
      (sourceExponentTranspose e),
      sourceExponentTranspose_transpose] at hzero
    exact hzero
  · intro i j hij
    rw [sourceExponentTranspose_apply]
    exact belowDiagonal_entry_eq_zero_of_mass_eq_zero e he j i hij

end HigherYoungArbitraryRankColumnHighestCoefficientDescent

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRankTriangularMarginDominance

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine

def sourceMarginPrefix {m : ℕ} (f : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if i.val < k then f i else 0

theorem sourceColumnPrefix_le_sourceRowPrefix_of_upper
    {m : ℕ} (d : Fin m × Fin m →₀ ℕ)
    (hupper : ∀ i j : Fin m, j < i → d (i, j) = 0)
    (k : ℕ) :
    sourceMarginPrefix (sourceColumnDegree d) k ≤
      sourceMarginPrefix (sourceRowDegree d) k := by
  classical
  unfold sourceMarginPrefix sourceColumnDegree sourceRowDegree
  have hleft :
      (∑ j : Fin m, if j.val < k then ∑ i : Fin m, d (i, j) else 0) =
        ∑ j : Fin m, ∑ i : Fin m,
          if j.val < k then d (i, j) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < k <;> simp [hj]
  rw [hleft, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < k
  · simp only [hi, ite_true]
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega
  · simp only [hi, ite_false]
    apply Nat.le_zero.mpr
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val < k
    · simp [hj, hupper i j (show j < i by
        change j.val < i.val
        omega)]
    · simp [hj]

theorem sourceRowPrefix_le_sourceColumnPrefix_of_lower
    {m : ℕ} (d : Fin m × Fin m →₀ ℕ)
    (hlower : ∀ i j : Fin m, i < j → d (i, j) = 0)
    (k : ℕ) :
    sourceMarginPrefix (sourceRowDegree d) k ≤
      sourceMarginPrefix (sourceColumnDegree d) k := by
  classical
  unfold sourceMarginPrefix sourceRowDegree sourceColumnDegree
  have hleft :
      (∑ i : Fin m, if i.val < k then ∑ j : Fin m, d (i, j) else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i.val < k then d (i, j) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k <;> simp [hi]
  rw [hleft, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j.val < k
  · simp only [hj, ite_true]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  · simp only [hj, ite_false]
    apply Nat.le_zero.mpr
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < k
    · simp [hi, hlower i j (show i < j by
        change i.val < j.val
        omega)]
    · simp [hi]

theorem sourceMarginPrefix_succ
    {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    sourceMarginPrefix f (i.val + 1) =
      sourceMarginPrefix f i.val + f i := by
  classical
  unfold sourceMarginPrefix
  have hterm (j : Fin m) :
      (if j.val < i.val + 1 then f j else 0) =
        (if j.val < i.val then f j else 0) +
          if i = j then f j else 0 := by
    by_cases hlt : j.val < i.val
    · have hne : i ≠ j := by
        intro h
        subst j
        omega
      simp [hlt, hne, show j.val < i.val + 1 by omega]
    · by_cases heq : i = j
      · subst j
        simp
      · have hge : i.val + 1 ≤ j.val := by
          have hneq : i.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, show ¬j.val < i.val + 1 by omega]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem sourceMargins_eq_of_upper_and_lower
    {m : ℕ} (lam nu : Fin m → ℕ)
    (dUpper dLower : Fin m × Fin m →₀ ℕ)
    (hupper : ∀ i j : Fin m, j < i → dUpper (i, j) = 0)
    (hlower : ∀ i j : Fin m, i < j → dLower (i, j) = 0)
    (hupperRow : ∀ i : Fin m, sourceRowDegree dUpper i = lam i)
    (hupperColumn : ∀ i : Fin m, sourceColumnDegree dUpper i = nu i)
    (hlowerRow : ∀ i : Fin m, sourceRowDegree dLower i = lam i)
    (hlowerColumn : ∀ i : Fin m, sourceColumnDegree dLower i = nu i) :
    lam = nu := by
  have hprefix (k : ℕ) :
      sourceMarginPrefix lam k = sourceMarginPrefix nu k := by
    apply le_antisymm
    · simpa [sourceMarginPrefix, hlowerRow, hlowerColumn] using
        sourceRowPrefix_le_sourceColumnPrefix_of_lower dLower hlower k
    · simpa [sourceMarginPrefix, hupperRow, hupperColumn] using
        sourceColumnPrefix_le_sourceRowPrefix_of_upper dUpper hupper k
  funext i
  have hprev := hprefix i.val
  have hnext := hprefix (i.val + 1)
  rw [sourceMarginPrefix_succ, sourceMarginPrefix_succ] at hnext
  omega

end HigherYoungArbitraryRankTriangularMarginDominance

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRankColumnWeightProjection

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine

def columnVariableWeight (m : ℕ) :
    (Fin m × Fin m) → (Fin m → ℕ) :=
  fun z => Pi.single z.2 1

theorem columnVariableWeight_weight {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) :
    Finsupp.weight (columnVariableWeight m) d =
      fun j : Fin m => sourceColumnDegree d j := by
  classical
  ext j
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype d
      (fun z a => a • columnVariableWeight m z)
      (by intro z; simp)]
  simp [Fintype.sum_prod_type, columnVariableWeight,
    sourceColumnDegree, Pi.single_apply]

def columnWeightComponent {m : ℕ} (ν : Fin m → ℕ)
    (p : SourceMatrix m) : SourceMatrix m :=
  MvPolynomial.weightedHomogeneousComponent
    (columnVariableWeight m) ν p

@[simp] theorem coeff_columnWeightComponent {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (d : Fin m × Fin m →₀ ℕ) :
    (columnWeightComponent ν p).coeff d =
      if (fun j : Fin m => sourceColumnDegree d j) = ν
      then p.coeff d else 0 := by
  classical
  rw [columnWeightComponent,
    MvPolynomial.coeff_weightedHomogeneousComponent,
    columnVariableWeight_weight]

theorem columnWeightComponent_ne_zero_of_coeff_ne_zero {m : ℕ}
    (p : SourceMatrix m) (d : Fin m × Fin m →₀ ℕ)
    (hd : p.coeff d ≠ 0) :
    columnWeightComponent
      (fun j : Fin m => sourceColumnDegree d j) p ≠ 0 := by
  intro hzero
  have hcoeff := congrArg ((fun p => AddMonoidAlgebra.coeff p d)) hzero
  exact hd (by simpa using hcoeff)

end ArbitraryRankColumnWeightProjection

end

noncomputable section

set_option autoImplicit false

namespace ArbitraryRankColumnWeightCartan

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection

theorem sourceColumnRoot_self_columnWeightComponent {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m) (i : Fin m) :
    sourceColumnRoot i i (columnWeightComponent ν p) =
      (ν i : ℂ) • columnWeightComponent ν p := by
  classical
  ext d
  rw [coeff_sourceColumnRoot_self, MvPolynomial.coeff_smul,
    coeff_columnWeightComponent]
  by_cases hd : (fun j : Fin m => sourceColumnDegree d j) = ν
  · have hi : sourceColumnDegree d i = ν i := congrFun hd i
    simp [hd, hi, nsmul_eq_mul]
  · simp [hd]

end ArbitraryRankColumnWeightCartan

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators

namespace ArbitraryRankColumnWeightRowRoot

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection
open MetricCodes.Spherical.TwoRowYoungBidegreeDecomposition

theorem sourceColumnDegree_add {m : ℕ}
    (d e : Fin m × Fin m →₀ ℕ) (column : Fin m) :
    sourceColumnDegree (d + e) column =
      sourceColumnDegree d column + sourceColumnDegree e column := by
  simp [sourceColumnDegree, Finset.sum_add_distrib]

theorem sourceColumnDegree_single {m : ℕ}
    (row column target : Fin m) (degree : ℕ) :
    sourceColumnDegree (Finsupp.single (row, column) degree) target =
      if column = target then degree else 0 := by
  classical
  by_cases h : column = target
  · subst target
    simp [sourceColumnDegree, Finsupp.single_apply]
  · simp [sourceColumnDegree, h]

theorem sourceColumnDegree_rowTransfer {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ)
    (source target column test : Fin m)
    (hoccupied : 0 < d (source, column)) :
    sourceColumnDegree
        (d - Finsupp.single (source, column) 1 +
          Finsupp.single (target, column) 1) test =
      sourceColumnDegree d test := by
  have hle : (Finsupp.single (source, column) 1 :
      Fin m × Fin m →₀ ℕ) ≤ d :=
    Finsupp.single_le_iff.mpr hoccupied
  have hcancel :
      d - Finsupp.single (source, column) 1 +
          Finsupp.single (source, column) 1 = d :=
    tsub_add_cancel_of_le hle
  have hbalance :
      (d - Finsupp.single (source, column) 1 +
          Finsupp.single (target, column) 1) +
        Finsupp.single (source, column) 1 =
      d + Finsupp.single (target, column) 1 := by
    calc
      (d - Finsupp.single (source, column) 1 +
          Finsupp.single (target, column) 1) +
          Finsupp.single (source, column) 1 =
        (d - Finsupp.single (source, column) 1 +
          Finsupp.single (source, column) 1) +
          Finsupp.single (target, column) 1 := by ac_rfl
      _ = d + Finsupp.single (target, column) 1 := by rw [hcancel]
  have hdegree := congrArg (fun e => sourceColumnDegree e test) hbalance
  rw [sourceColumnDegree_add
    (d - Finsupp.single (source, column) 1 +
      Finsupp.single (target, column) 1)
    (Finsupp.single (source, column) 1) test,
    sourceColumnDegree_add d
      (Finsupp.single (target, column) 1) test,
    sourceColumnDegree_single, sourceColumnDegree_single] at hdegree
  exact Nat.add_right_cancel hdegree

theorem columnWeightComponent_X_mul_pderiv_row {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (source target column : Fin m) :
    MvPolynomial.X (target, column) *
        MvPolynomial.pderiv (source, column)
          (columnWeightComponent ν p) =
      columnWeightComponent ν
        (MvPolynomial.X (target, column) *
          MvPolynomial.pderiv (source, column) p) := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases hrows : target = source
  · subst target
    rw [coeff_columnWeightComponent, coeff_X_mul_pderiv,
      coeff_X_mul_pderiv, coeff_columnWeightComponent]
    split <;> simp
  · have hne : (target, column) ≠ (source, column) := by
      intro heq
      exact hrows (Prod.mk.inj heq).1
    rw [coeff_columnWeightComponent,
      coeff_X_mul_pderiv_ne _ _ _ hne,
      coeff_X_mul_pderiv_ne _ _ _ hne]
    by_cases hoccupied : d (target, column) = 0
    · simp [hoccupied]
    · simp only [hoccupied, ↓reduceIte]
      have hweight :
          (fun test : Fin m =>
            sourceColumnDegree
              (d - Finsupp.single (target, column) 1 +
                Finsupp.single (source, column) 1) test) =
          fun test : Fin m => sourceColumnDegree d test := by
        funext test
        exact sourceColumnDegree_rowTransfer d target source column test
          (Nat.pos_of_ne_zero hoccupied)
      rw [coeff_columnWeightComponent, hweight]
      split <;> simp

theorem sourceRowRoot_columnWeightComponent {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (source target : Fin m) :
    sourceRowRoot target source (columnWeightComponent ν p) =
      columnWeightComponent ν (sourceRowRoot target source p) := by
  rw [sourceRowRoot_apply, sourceRowRoot_apply]
  simp_rw [columnWeightComponent_X_mul_pderiv_row]
  change
    (∑ column : Fin m,
      MvPolynomial.weightedHomogeneousComponent
        (columnVariableWeight m) ν
        (MvPolynomial.X (target, column) *
          MvPolynomial.pderiv (source, column) p)) =
      MvPolynomial.weightedHomogeneousComponent
        (columnVariableWeight m) ν
        (∑ column : Fin m,
          MvPolynomial.X (target, column) *
            MvPolynomial.pderiv (source, column) p)
  rw [map_sum]

theorem columnWeightComponent_rowHighest {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (hhighest : ∀ i j : Fin m, i < j → sourceRowRoot i j p = 0) :
    ∀ i j : Fin m, i < j →
      sourceRowRoot i j (columnWeightComponent ν p) = 0 := by
  intro i j hij
  rw [sourceRowRoot_columnWeightComponent,
    hhighest i j hij]
  change MvPolynomial.weightedHomogeneousComponent
      (columnVariableWeight m) ν 0 = 0
  exact map_zero _

theorem columnWeightComponent_rowCartan {m : ℕ}
    (ν lam : Fin m → ℕ) (p : SourceMatrix m)
    (hcartan : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p) :
    ∀ i : Fin m,
      sourceRowRoot i i (columnWeightComponent ν p) =
        (lam i : ℂ) • columnWeightComponent ν p := by
  intro i
  rw [sourceRowRoot_columnWeightComponent, hcartan i]
  change MvPolynomial.weightedHomogeneousComponent
      (columnVariableWeight m) ν ((lam i : ℂ) • p) = _
  rw [map_smul]
  rfl

end ArbitraryRankColumnWeightRowRoot

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators

namespace ArbitraryRankColumnWeightRootShift

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection

theorem columnWeight_shift_sub_single_add
    {m : ℕ} (d : Fin m × Fin m →₀ ℕ)
    (k i j : Fin m) (hd : d (k, i) ≠ 0) :
    (fun t : Fin m =>
      sourceColumnDegree
        (d - Finsupp.single (k, i) 1 + Finsupp.single (k, j) 1) t) +
      Pi.single i 1 =
        (fun t : Fin m => sourceColumnDegree d t) +
          Pi.single j 1 := by
  classical
  rw [← columnVariableWeight_weight, ← columnVariableWeight_weight,
    map_add, Finsupp.weight_single]
  simp only [one_smul, columnVariableWeight]
  have hsub := Finsupp.weight_sub_single_add
    (w := columnVariableWeight m) hd
  change
    (Finsupp.weight (columnVariableWeight m)
        (d - Finsupp.single (k, i) 1) + Pi.single j 1) +
      Pi.single i 1 =
        Finsupp.weight (columnVariableWeight m) d + Pi.single j 1
  calc
    _ = (Finsupp.weight (columnVariableWeight m)
          (d - Finsupp.single (k, i) 1) + Pi.single i 1) +
            Pi.single j 1 := by abel
    _ = _ := by
      simpa [columnVariableWeight] using hsub

theorem coeff_sourceColumnRoot_columnWeightComponent
    {m : ℕ} (ν : Fin m → ℕ) (p : SourceMatrix m)
    (i j : Fin m) (hij : i ≠ j)
    (d : Fin m × Fin m →₀ ℕ) :
    (sourceColumnRoot i j (columnWeightComponent ν p)).coeff d =
      if ν + Pi.single i 1 =
          (fun t : Fin m => sourceColumnDegree d t) + Pi.single j 1
      then (sourceColumnRoot i j p).coeff d else 0 := by
  classical
  by_cases hweight : ν + Pi.single i 1 =
      (fun t : Fin m => sourceColumnDegree d t) + Pi.single j 1
  · rw [if_pos hweight, sourceColumnRoot_apply, sourceColumnRoot_apply,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hne : (k, i) ≠ (k, j) := by
      intro heq
      exact hij (congrArg Prod.snd heq)
    rw [coeff_X_mul_pderiv_ne (columnWeightComponent ν p)
      (k, i) (k, j) hne d,
      coeff_X_mul_pderiv_ne p (k, i) (k, j) hne d]
    by_cases hk : d (k, i) = 0
    · simp [hk]
    · rw [if_neg hk, if_neg hk,
        coeff_columnWeightComponent]
      have hshift := columnWeight_shift_sub_single_add d k i j hk
      have hdegree :
          (fun t : Fin m =>
            sourceColumnDegree
              (d - Finsupp.single (k, i) 1 +
                Finsupp.single (k, j) 1) t) = ν := by
        apply add_right_cancel
        exact hshift.trans hweight.symm
      simp [hdegree]
  · rw [if_neg hweight, sourceColumnRoot_apply,
      MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hne : (k, i) ≠ (k, j) := by
      intro heq
      exact hij (congrArg Prod.snd heq)
    rw [coeff_X_mul_pderiv_ne (columnWeightComponent ν p)
      (k, i) (k, j) hne d]
    by_cases hk : d (k, i) = 0
    · simp [hk]
    · rw [if_neg hk, coeff_columnWeightComponent]
      have hshift := columnWeight_shift_sub_single_add d k i j hk
      have hdegree :
          (fun t : Fin m =>
            sourceColumnDegree
              (d - Finsupp.single (k, i) 1 +
                Finsupp.single (k, j) 1) t) ≠ ν := by
        intro heq
        apply hweight
        rw [← heq]
        exact hshift
      simp [hdegree]

theorem columnWeightComponent_columnHighest
    {m : ℕ} (ν : Fin m → ℕ) (p : SourceMatrix m)
    (i j : Fin m) (hij : i < j)
    (hhighest : sourceColumnRoot i j p = 0) :
    sourceColumnRoot i j (columnWeightComponent ν p) = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_sourceColumnRoot_columnWeightComponent ν p i j
    (ne_of_lt hij) d, hhighest]
  simp

theorem columnWeightComponent_columnHighest_all
    {m : ℕ} (ν : Fin m → ℕ) (p : SourceMatrix m)
    (hhighest : ∀ i j : Fin m, i < j → sourceColumnRoot i j p = 0)
    (i j : Fin m) (hij : i < j) :
    sourceColumnRoot i j (columnWeightComponent ν p) = 0 :=
  columnWeightComponent_columnHighest ν p i j hij (hhighest i j hij)

end ArbitraryRankColumnWeightRootShift

namespace ArbitraryRankIsotropicSupportCartanWeight

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherYoungAllRankSourceCoefficientStraightening
open MetricCodes.Spherical.HigherYoungArbitraryRankColumnHighestCoefficientDescent
open MetricCodes.Spherical.HigherYoungArbitraryRankTriangularMarginDominance
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightCartan
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightRowRoot
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightRootShift

theorem exists_upperTriangular_coeff_ne_zero_of_rowHighest
    {m : ℕ} (p : SourceMatrix m) (hp : p ≠ 0)
    (hhighest : ∀ i j : Fin m, i < j → sourceRowRoot i j p = 0) :
    ∃ d : Fin m × Fin m →₀ ℕ,
      p.coeff d ≠ 0 ∧
        ∀ i j : Fin m, j < i → d (i, j) = 0 := by
  classical
  by_contra hnone
  apply hp
  apply eq_zero_of_upperRoots_of_massZero_coeff p hhighest
  intro d hmass
  by_contra hd
  apply hnone
  exact ⟨d, hd, fun i j hji =>
    belowDiagonal_entry_eq_zero_of_mass_eq_zero d hmass i j hji⟩

theorem source_rowWeight_eq_columnWeight_of_biHighest
    {m : ℕ} (lam nu : Fin m → ℕ)
    (p : SourceMatrix m) (hp : p ≠ 0)
    (hrow : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hcolumn : ∀ i : Fin m,
      sourceColumnRoot i i p = (nu i : ℂ) • p)
    (hrowHighest : ∀ i j : Fin m,
      i < j → sourceRowRoot i j p = 0)
    (hcolumnHighest : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j p = 0) :
    lam = nu := by
  obtain ⟨dUpper, hdUpper, hupper⟩ :=
    exists_upperTriangular_coeff_ne_zero_of_rowHighest p hp hrowHighest
  obtain ⟨dLower, hdLower, hlower⟩ :=
    exists_lowerTriangular_coeff_ne_zero_of_columnHighest
      p hp hcolumnHighest
  exact sourceMargins_eq_of_upper_and_lower lam nu dUpper dLower
    hupper hlower
    (sourceRowDegree_eq_of_coeff_ne_zero p lam hrow dUpper hdUpper)
    (sourceColumnDegree_eq_of_coeff_ne_zero p nu hcolumn dUpper hdUpper)
    (sourceRowDegree_eq_of_coeff_ne_zero p lam hrow dLower hdLower)
    (sourceColumnDegree_eq_of_coeff_ne_zero p nu hcolumn dLower hdLower)

theorem sourceColumnDegree_eq_rowWeight_of_coeff_ne_zero_of_biHighest
    {m : ℕ} (lam : Fin m → ℕ)
    (p : SourceMatrix m)
    (hrow : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hrowHighest : ∀ i j : Fin m,
      i < j → sourceRowRoot i j p = 0)
    (hcolumnHighest : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j p = 0)
    (d : Fin m × Fin m →₀ ℕ)
    (hd : p.coeff d ≠ 0) :
    (fun i : Fin m => sourceColumnDegree d i) = lam := by
  let nu : Fin m → ℕ := fun i => sourceColumnDegree d i
  let q : SourceMatrix m := columnWeightComponent nu p
  have hq : q ≠ 0 :=
    columnWeightComponent_ne_zero_of_coeff_ne_zero p d hd
  have hrowq : ∀ i : Fin m,
      sourceRowRoot i i q = (lam i : ℂ) • q :=
    columnWeightComponent_rowCartan nu lam p hrow
  have hcolumnq : ∀ i : Fin m,
      sourceColumnRoot i i q = (nu i : ℂ) • q :=
    sourceColumnRoot_self_columnWeightComponent nu p
  have hrowHighestq : ∀ i j : Fin m,
      i < j → sourceRowRoot i j q = 0 :=
    columnWeightComponent_rowHighest nu p hrowHighest
  have hcolumnHighestq : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j q = 0 :=
    columnWeightComponent_columnHighest_all nu p hcolumnHighest
  exact (source_rowWeight_eq_columnWeight_of_biHighest lam nu q hq
    hrowq hcolumnq hrowHighestq hcolumnHighestq).symm

theorem sourceColumnRoot_self_eq_rowWeight_of_biHighest
    {m : ℕ} (lam : Fin m → ℕ)
    (p : SourceMatrix m)
    (hrow : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hrowHighest : ∀ i j : Fin m,
      i < j → sourceRowRoot i j p = 0)
    (hcolumnHighest : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j p = 0)
    (i : Fin m) :
    sourceColumnRoot i i p = (lam i : ℂ) • p := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_sourceColumnRoot_self, MvPolynomial.coeff_smul]
  by_cases hd : p.coeff d = 0
  · simp [hd]
  · have hdegree := congrFun
      (sourceColumnDegree_eq_rowWeight_of_coeff_ne_zero_of_biHighest
        lam p hrow hrowHighest hcolumnHighest d hd) i
    simp [hdegree, nsmul_eq_mul]

end ArbitraryRankIsotropicSupportCartanWeight

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HigherYoungFullComplexSpanRowEquations

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem rowDerivation_polynomialComplexification
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowDerivation i j (polynomialComplexification p) =
      polynomialComplexification (polarization r n i j p) := by
  rw [rowDerivation_apply, polarization_apply]
  change
    (∑ k : Fin n,
      MvPolynomial.X (variableIndex i k) *
        MvPolynomial.pderiv (variableIndex j k)
          (MvPolynomial.map Complex.ofRealHom p)) =
      MvPolynomial.map Complex.ofRealHom
        (∑ k : Fin n,
          MvPolynomial.X (variableIndex i k) *
            MvPolynomial.pderiv (variableIndex j k) p)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]

theorem rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (i : Fin (r + 1)) :
    rowDerivation i i f = (lam i : ℂ) • f := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases hf with ⟨p, hp, rfl⟩
    rw [rowDerivation_polynomialComplexification, polarization_self]
    have hweight := ((mem_harmonicYoungSubmodule lam p).mp hp).2.1 i
    rw [hweight, map_smul]
    apply MvPolynomial.ext
    intro d
    simp [MvPolynomial.coeff_smul]
  · simp
  · intro p q _ _ hp hq
    rw [map_add, hp, hq, smul_add]
  · intro c p _ hp
    rw [(rowDerivation i i).map_smul, hp]
    module

theorem rowDerivation_upper_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (i j : Fin (r + 1)) (hij : i < j) :
    rowDerivation i j f = 0 := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases hf with ⟨p, hp, rfl⟩
    rw [rowDerivation_polynomialComplexification,
      ((mem_harmonicYoungSubmodule lam p).mp hp).2.2.2 i j hij,
      map_zero]
  · simp
  · intro p q _ _ hp hq
    rw [map_add, hp, hq, add_zero]
  · intro c p _ hp
    rw [(rowDerivation i j).map_smul, hp, smul_zero]

end HigherYoungFullComplexSpanRowEquations

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungFullComplexSpanTraceFree

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem complexTraceOperator_polynomialComplexification
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    complexTraceOperator i j (polynomialComplexification p) =
      polynomialComplexification (traceOperator r n i j p) := by
  rw [traceOperator_apply]
  change
    (∑ k : Fin n,
      MvPolynomial.pderiv (variableIndex i k)
        (MvPolynomial.pderiv (variableIndex j k)
          (MvPolynomial.map Complex.ofRealHom p))) =
      MvPolynomial.map Complex.ofRealHom
        (∑ k : Fin n,
          MvPolynomial.pderiv (variableIndex i k)
            (MvPolynomial.pderiv (variableIndex j k) p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]

theorem complexTraceOperator_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (i j : Fin (r + 1)) :
    complexTraceOperator i j f = 0 := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases hf with ⟨p, hp, rfl⟩
    rw [complexTraceOperator_polynomialComplexification,
      ((mem_harmonicYoungSubmodule lam p).mp hp).2.2.1 i j,
      map_zero]
  · simp [complexTraceOperator]
  · intro p q _ _ hp hq
    simp only [complexTraceOperator, map_add,
      Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq, add_zero]
  · intro c p _ hp
    simp only [complexTraceOperator,
      (MvPolynomial.pderiv _).map_smul] at hp ⊢
    rw [← Finset.smul_sum, hp, smul_zero]

end HigherYoungFullComplexSpanTraceFree

namespace HigherYoungFullComplexSpanHomogeneity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem isHomogeneous_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam) :
    f.IsHomogeneous (∑ i, lam i) := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := hf
    exact (((mem_harmonicYoungSubmodule lam p).mp hp).1).map
      Complex.ofRealHom
  · exact MvPolynomial.isHomogeneous_zero
      (Fin ((r + 1) * n)) ℂ (∑ i, lam i)
  · intro f g _ _ hf hg
    exact hf.add hg
  · intro c f _ hf
    exact (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℂ (∑ i, lam i)).smul_mem c hf

end HigherYoungFullComplexSpanHomogeneity

namespace HigherYoungOrthogonalPositiveRootKernelIsotropicSupport

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungFullComplexSpanHomogeneity
open MetricCodes.Spherical.HigherYoungMaximalCartanNullSubstitutionRange

theorem exists_nullSubstitution_of_mem_fullYoungComplexPolynomialSpan_maximalCartan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hcartan : totalAmbientCartan h f =
      ((2 * (∑ i, lam i) : ℕ) : ℂ) • f) :
    ∃ q : MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ,
      nullSubstitution h q = f :=
  maximalTotalAmbientCartan_mem_nullSubstitution_range h f
    (∑ i, lam i)
    (isHomogeneous_of_mem_fullYoungComplexPolynomialSpan lam hf)
    hcartan

end HigherYoungOrthogonalPositiveRootKernelIsotropicSupport

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherYoungArbitraryRankHarmonicHoweHighestRigidity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankIsotropicSupportCartanWeight
open MetricCodes.Spherical.HigherYoungAllRankIsotropicHighestMultiplicityOne
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungFullComplexSpanRowEquations
open MetricCodes.Spherical.HigherYoungOrthogonalPositiveRootKernelIsotropicSupport
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem sourceColumnRoot_upper_of_positiveRootKernel
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (p : SourceMatrix (r + 1))
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α (nullSubstitution hn p) = 0)
    (i j : Fin (r + 1)) (hij : i < j) :
    sourceColumnRoot i j p = 0 := by
  have hroot := hroots (.difference i j hij)
  change ambientPositiveRoot hn i j (nullSubstitution hn p) = 0 at hroot
  rw [ambientPositiveRoot_nullSubstitution_sourceColumnRoot] at hroot
  have himage : nullSubstitution hn (sourceColumnRoot i j p) = 0 := by
    exact (smul_eq_zero.mp hroot).resolve_left (by norm_num)
  apply nullSubstitution_injective hn
  simpa using himage

theorem sourceRowRoot_self_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (p : SourceMatrix (r + 1))
    (hp : nullSubstitution hn p ∈ fullYoungComplexPolynomialSpan lam)
    (i : Fin (r + 1)) :
    sourceRowRoot i i p = (lam i : ℂ) • p := by
  apply nullSubstitution_injective hn
  rw [map_smul, ← rowDerivation_nullSubstitution_sourceRowRoot,
    rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan lam hp i]

theorem sourceRowRoot_upper_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (p : SourceMatrix (r + 1))
    (hp : nullSubstitution hn p ∈ fullYoungComplexPolynomialSpan lam)
    (i j : Fin (r + 1)) (hij : i < j) :
    sourceRowRoot i j p = 0 := by
  apply nullSubstitution_injective hn
  rw [map_zero, ← rowDerivation_nullSubstitution_sourceRowRoot,
    rowDerivation_upper_of_mem_fullYoungComplexPolynomialSpan lam hp i j hij]

theorem mem_ambientIsotropicHighestSubmodule_of_isotropic_positiveRootKernel
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hsupport : ∃ p : SourceMatrix (r + 1), nullSubstitution hn p = f)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hsourceCartan : ∀ (p : SourceMatrix (r + 1)),
      (∀ i : Fin (r + 1),
        sourceRowRoot i i p = (lam i : ℂ) • p) →
      (∀ i j : Fin (r + 1), i < j → sourceRowRoot i j p = 0) →
      (∀ i j : Fin (r + 1), i < j → sourceColumnRoot i j p = 0) →
      ∀ i : Fin (r + 1), sourceColumnRoot i i p = (lam i : ℂ) • p) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  obtain ⟨p, rfl⟩ := hsupport
  have hrow : ∀ i : Fin (r + 1),
      sourceRowRoot i i p = (lam i : ℂ) • p :=
    sourceRowRoot_self_of_mem_fullYoungComplexPolynomialSpan hn lam p hf
  have hrowUpper : ∀ i j : Fin (r + 1),
      i < j → sourceRowRoot i j p = 0 :=
    sourceRowRoot_upper_of_mem_fullYoungComplexPolynomialSpan hn lam p hf
  have hcolumnUpper : ∀ i j : Fin (r + 1),
      i < j → sourceColumnRoot i j p = 0 :=
    sourceColumnRoot_upper_of_positiveRootKernel hn p hroots
  have hcolumn : ∀ i : Fin (r + 1),
      sourceColumnRoot i i p = (lam i : ℂ) • p :=
    hsourceCartan p hrow hrowUpper hcolumnUpper
  rw [ambientIsotropicHighestSubmodule_eq_map_source]
  exact ⟨p, (mem_sourceMatrixHighestSubmodule lam p).mpr
    ⟨hrow, hcolumn, hrowUpper⟩, rfl⟩

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_and_support
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hsupport : ∃ p : SourceMatrix (r + 1), nullSubstitution hn p = f)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  apply mem_ambientIsotropicHighestSubmodule_of_isotropic_positiveRootKernel
    hn lam hf hsupport hroots
  intro p hrow hrowUpper hcolumnUpper i
  exact sourceColumnRoot_self_eq_rowWeight_of_biHighest
    lam p hrow hrowUpper hcolumnUpper i

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_maximalCartan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hcartan : totalAmbientCartan hn f =
      ((2 * (∑ i, lam i) : ℕ) : ℂ) • f) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_and_support
    hn lam hf
    (exists_nullSubstitution_of_mem_fullYoungComplexPolynomialSpan_maximalCartan
      hn lam hf hcartan)
    hroots

end HigherYoungArbitraryRankHarmonicHoweHighestRigidity

namespace HigherYoungAllRankHarmonicHighestCartanEulerIdentity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence

def totalYoungRowEuler {r n : ℕ} :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1), rowDerivation a a

def antiholomorphicEulerDefect {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1), ∑ p : Fin (r + 1),
    conjugateIsotropicVariable h a p • antiholomorphicDerivative h a p

def unusedCoordinateEulerDefect {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1),
    ∑ t ∈ Finset.univ.filter
      (fun t : Fin n => 2 * (r + 1) ≤ t.val),
        (MvPolynomial.X (variableIndex a t) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          (MvPolynomial.pderiv (variableIndex a t) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ))

@[simp] theorem totalYoungRowEuler_apply {r n : ℕ}
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    totalYoungRowEuler f = ∑ a : Fin (r + 1), rowDerivation a a f := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1), rowDerivation a a)) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem totalYoungRowEuler_of_rowCartan {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hrow : ∀ a : Fin (r + 1),
      rowDerivation a a f = (lam a : ℂ) • f) :
    totalYoungRowEuler f = ((∑ a : Fin (r + 1), lam a : ℕ) : ℂ) • f := by
  rw [totalYoungRowEuler_apply]
  simp_rw [hrow]
  rw [← Finset.sum_smul]
  norm_cast

theorem totalYoungRowEuler_X {r n : ℕ}
    (a : Fin (r + 1)) (t : Fin n) :
    totalYoungRowEuler
      (MvPolynomial.X (variableIndex a t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      MvPolynomial.X (variableIndex a t) := by
  classical
  rw [totalYoungRowEuler_apply]
  simp only [rowDerivation_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro u hu htu
      simp [htu, Ne.symm htu]
    · simp
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro u hu
    simp [hab, Ne.symm hab]
  · simp

@[simp] theorem antiholomorphicEulerDefect_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicEulerDefect h f =
      ∑ a : Fin (r + 1), ∑ p : Fin (r + 1),
        conjugateIsotropicVariable h a p *
          antiholomorphicDerivative h a p f := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1), ∑ p : Fin (r + 1),
      conjugateIsotropicVariable h a p •
        antiholomorphicDerivative h a p)) f = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  change (Derivation.coeFnAddMonoidHom
    (∑ p : Fin (r + 1), conjugateIsotropicVariable h a p •
      antiholomorphicDerivative h a p)) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem antiholomorphicDerivative_X_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1)) :
    antiholomorphicDerivative h a p
      (MvPolynomial.X (variableIndex b (evenCoordinate h q))) =
      if a = b ∧ p = q then 1 else 0 := by
  classical
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.X (variableIndex b (evenCoordinate h q))) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.X (variableIndex b (evenCoordinate h q))) = _
  by_cases hab : a = b
  · subst b
    by_cases hpq : p = q
    · subst q
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        evenCoordinate_ne_oddCoordinate,
        Ne.symm (evenCoordinate_ne_oddCoordinate h p p)]
    · simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        evenCoordinate_inj, hpq, Ne.symm hpq,
        evenCoordinate_ne_oddCoordinate,
        Ne.symm (evenCoordinate_ne_oddCoordinate h q p)]
  · simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff, hab, Ne.symm hab]

theorem antiholomorphicDerivative_X_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1)) :
    antiholomorphicDerivative h a p
      (MvPolynomial.X (variableIndex b (oddCoordinate h q))) =
      if a = b ∧ p = q then MvPolynomial.C Complex.I else 0 := by
  classical
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.X (variableIndex b (oddCoordinate h q))) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.X (variableIndex b (oddCoordinate h q))) = _
  by_cases hab : a = b
  · subst b
    by_cases hpq : p = q
    · subst q
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        evenCoordinate_ne_oddCoordinate]
    · simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        oddCoordinate_inj, hpq, Ne.symm hpq,
        evenCoordinate_ne_oddCoordinate]
  · simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff, hab, Ne.symm hab]

theorem antiholomorphicDerivative_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p b : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    antiholomorphicDerivative h a p
      (MvPolynomial.X (variableIndex b t)) = 0 := by
  have he : evenCoordinate h p ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    have hp := p.isLt
    simp only [evenCoordinate_val] at hv
    omega
  have ho : oddCoordinate h p ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    have hp := p.isLt
    simp only [oddCoordinate_val] at hv
    omega
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.X (variableIndex b t)) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.X (variableIndex b t)) = 0
  simp [MvPolynomial.pderiv_X, Pi.single_apply,
    DeterminantVectors.variableIndex_eq_iff,
    he, ho, Ne.symm he, Ne.symm ho]

@[simp] theorem unusedCoordinateEulerDefect_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    unusedCoordinateEulerDefect h f =
      ∑ a : Fin (r + 1),
        ∑ t ∈ Finset.univ.filter
          (fun t : Fin n => 2 * (r + 1) ≤ t.val),
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex a t) f := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1),
      ∑ t ∈ Finset.univ.filter
        (fun t : Fin n => 2 * (r + 1) ≤ t.val),
          (MvPolynomial.X (variableIndex a t) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
            (MvPolynomial.pderiv (variableIndex a t) :
              Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
                (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) f = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  change (Derivation.coeFnAddMonoidHom
    (∑ t ∈ Finset.univ.filter
      (fun t : Fin n => 2 * (r + 1) ≤ t.val),
        (MvPolynomial.X (variableIndex a t) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          (MvPolynomial.pderiv (variableIndex a t) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) f = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t ht
  change (Derivation.coeFnAddMonoidHom
    ((MvPolynomial.X (variableIndex a t) :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      (MvPolynomial.pderiv (variableIndex a t) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) f = _
  rfl

theorem antiholomorphicEulerDefect_X_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    antiholomorphicEulerDefect h
      (MvPolynomial.X (variableIndex a (evenCoordinate h p))) =
      conjugateIsotropicVariable h a p := by
  classical
  rw [antiholomorphicEulerDefect_apply]
  simp_rw [antiholomorphicDerivative_X_even]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hpq
      simp [hpq]
    · simp
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro q hq
    simp [hab]
  · simp

theorem antiholomorphicEulerDefect_X_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    antiholomorphicEulerDefect h
      (MvPolynomial.X (variableIndex a (oddCoordinate h p))) =
      conjugateIsotropicVariable h a p * MvPolynomial.C Complex.I := by
  classical
  rw [antiholomorphicEulerDefect_apply]
  simp_rw [antiholomorphicDerivative_X_odd]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hpq
      simp [hpq]
    · simp
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro q hq
    simp [hab]
  · simp

theorem antiholomorphicEulerDefect_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    antiholomorphicEulerDefect h
      (MvPolynomial.X (variableIndex a t)) = 0 := by
  rw [antiholomorphicEulerDefect_apply]
  simp [antiholomorphicDerivative_X_unused h _ _ _ t ht]

theorem unusedCoordinateEulerDefect_X {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n) :
    unusedCoordinateEulerDefect h
      (MvPolynomial.X (variableIndex a t)) =
      if 2 * (r + 1) ≤ t.val then
        MvPolynomial.X (variableIndex a t) else 0 := by
  classical
  rw [unusedCoordinateEulerDefect_apply]
  simp only [MvPolynomial.pderiv_X, Pi.single_apply,
    DeterminantVectors.variableIndex_eq_iff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · by_cases ht : 2 * (r + 1) ≤ t.val
    · rw [if_pos ht, Finset.sum_eq_single t]
      · simp
      · intro u hu htu
        simp [htu, Ne.symm htu]
      · simp [ht]
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      intro u hu
      have htu : t ≠ u := by
        intro heq
        subst u
        exact ht (Finset.mem_filter.mp hu).2
      simp [htu]
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro u hu
    simp [Ne.symm hab]
  · simp

theorem totalAmbientCartan_X_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    totalAmbientCartan h
      (MvPolynomial.X (variableIndex a (evenCoordinate h p))) =
      isotropicVariable h a p - conjugateIsotropicVariable h a p := by
  have hdecomp :
      (MvPolynomial.X (variableIndex a (evenCoordinate h p)) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      ((2 : ℂ)⁻¹) •
        (isotropicVariable h a p + conjugateIsotropicVariable h a p) := by
    simpa [isotropicVariable, conjugateIsotropicVariable,
      MvPolynomial.C_mul'] using
      (isotropic_inverse_even_identity
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ)
        (MvPolynomial.X (variableIndex a (oddCoordinate h p)))).symm
  rw [hdecomp, (totalAmbientCartan h).map_smul, map_add,
    totalAmbientCartan_isotropicVariable,
    totalAmbientCartan_conjugateIsotropicVariable]
  module

theorem totalAmbientCartan_X_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    totalAmbientCartan h
      (MvPolynomial.X (variableIndex a (oddCoordinate h p))) =
      (-Complex.I) •
        (isotropicVariable h a p + conjugateIsotropicVariable h a p) := by
  have hdecomp :
      (MvPolynomial.X (variableIndex a (oddCoordinate h p)) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      (-(Complex.I / 2)) • isotropicVariable h a p +
        (Complex.I / 2) • conjugateIsotropicVariable h a p := by
    simpa [isotropicVariable, conjugateIsotropicVariable,
      MvPolynomial.C_mul'] using
      (isotropic_inverse_odd_identity
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ)
        (MvPolynomial.X (variableIndex a (oddCoordinate h p)))).symm
  rw [hdecomp, map_add, (totalAmbientCartan h).map_smul,
    (totalAmbientCartan h).map_smul,
    totalAmbientCartan_isotropicVariable,
    totalAmbientCartan_conjugateIsotropicVariable]
  module

theorem antiholomorphicEulerDefect_eq_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0) :
    antiholomorphicEulerDefect h f = 0 := by
  rw [antiholomorphicEulerDefect_apply]
  simp [hanti]

theorem unusedCoordinateEulerDefect_eq_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hunused : ∀ a : Fin (r + 1), ∀ t : Fin n,
      2 * (r + 1) ≤ t.val →
        MvPolynomial.pderiv (variableIndex a t) f = 0) :
    unusedCoordinateEulerDefect h f = 0 := by
  rw [unusedCoordinateEulerDefect_apply]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro t ht
  rw [hunused a t (Finset.mem_filter.mp ht).2]
  simp

theorem totalYoungRowEuler_sub_totalAmbientCartan_eq_defects
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    (2 : ℂ) • (totalYoungRowEuler :
      Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
        (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
      totalAmbientCartan h =
      (2 : ℂ) • antiholomorphicEulerDefect h +
        (2 : ℂ) • unusedCoordinateEulerDefect h := by
  classical
  apply MvPolynomial.derivation_ext
  intro v
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change
    (2 : ℂ) • totalYoungRowEuler
        (MvPolynomial.X (variableIndex a t)) -
      totalAmbientCartan h (MvPolynomial.X (variableIndex a t)) =
      (2 : ℂ) • antiholomorphicEulerDefect h
        (MvPolynomial.X (variableIndex a t)) +
        (2 : ℂ) • unusedCoordinateEulerDefect h
          (MvPolynomial.X (variableIndex a t))
  by_cases ht : t.val < 2 * (r + 1)
  · let p := ambientPairIndex h t ht
    by_cases he : t.val % 2 = 0
    · have hpair : evenCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      have hnot : ¬ 2 * (r + 1) ≤ (evenCoordinate h p).val := by
        simp only [evenCoordinate_val]
        have hp := p.isLt
        omega
      rw [← hpair, totalYoungRowEuler_X, totalAmbientCartan_X_even,
        antiholomorphicEulerDefect_X_even,
        unusedCoordinateEulerDefect_X, if_neg hnot]
      simp only [smul_zero, add_zero]
      simp [isotropicVariable, conjugateIsotropicVariable,
        MvPolynomial.C_mul']
      module
    · have hpair : oddCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      have hnot : ¬ 2 * (r + 1) ≤ (oddCoordinate h p).val := by
        simp only [oddCoordinate_val]
        have hp := p.isLt
        omega
      rw [← hpair, totalYoungRowEuler_X, totalAmbientCartan_X_odd,
        antiholomorphicEulerDefect_X_odd,
        unusedCoordinateEulerDefect_X, if_neg hnot]
      simp only [smul_zero, add_zero]
      have hI :
          (MvPolynomial.C Complex.I :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
        rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
      simp only [isotropicVariable, conjugateIsotropicVariable,
        Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_ofNat]
      linear_combination
        (2 : MvPolynomial (Fin ((r + 1) * n)) ℂ) *
          MvPolynomial.X (variableIndex a (oddCoordinate h p)) * hI
  · have htge : 2 * (r + 1) ≤ t.val := Nat.le_of_not_gt ht
    rw [totalYoungRowEuler_X, totalAmbientCartan_X_unused h a t htge,
      antiholomorphicEulerDefect_X_unused h a t htge,
      unusedCoordinateEulerDefect_X, if_pos htge]
    simp

theorem totalAmbientCartan_eq_maximal_of_rowCartan_antiholomorphic_unused
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hrow : ∀ a : Fin (r + 1),
      rowDerivation a a f = (lam a : ℂ) • f)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (hunused : ∀ a : Fin (r + 1), ∀ t : Fin n,
      2 * (r + 1) ≤ t.val →
        MvPolynomial.pderiv (variableIndex a t) f = 0) :
    totalAmbientCartan h f =
      ((2 * (∑ a : Fin (r + 1), lam a) : ℕ) : ℂ) • f := by
  have hidentity := congrArg
    (fun D : Derivation ℂ
      (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) => D f)
      (totalYoungRowEuler_sub_totalAmbientCartan_eq_defects h)
  change
    (2 : ℂ) • totalYoungRowEuler f - totalAmbientCartan h f =
      (2 : ℂ) • antiholomorphicEulerDefect h f +
        (2 : ℂ) • unusedCoordinateEulerDefect h f at hidentity
  rw [totalYoungRowEuler_of_rowCartan lam f hrow,
    antiholomorphicEulerDefect_eq_zero h f hanti,
    unusedCoordinateEulerDefect_eq_zero h f hunused] at hidentity
  have heq : totalAmbientCartan h f =
      (2 : ℂ) • (((∑ a : Fin (r + 1), lam a : ℕ) : ℂ) • f) := by
    have hzero :
        (2 : ℂ) • (((∑ a : Fin (r + 1), lam a : ℕ) : ℂ) • f) -
          totalAmbientCartan h f = 0 := by
      simpa only [smul_zero, add_zero] using hidentity
    exact (sub_eq_zero.mp hzero).symm
  simpa only [smul_smul, Nat.cast_mul, Nat.cast_ofNat] using heq

end HigherYoungAllRankHarmonicHighestCartanEulerIdentity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankHarmonicHighestUnusedDerivativeVanishing

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel

theorem isotropicMatrix_det_ne_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    Matrix.det (fun a p : Fin (r + 1) => isotropicVariable h a p) ≠ 0 := by
  intro hzero
  have heval := congrArg (MvPolynomial.eval diagonalEvaluation) hzero
  erw [(MvPolynomial.eval diagonalEvaluation).map_det, map_zero] at heval
  have hmatrix :
      (fun a p : Fin (r + 1) =>
        MvPolynomial.eval diagonalEvaluation (isotropicVariable h a p)) =
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) := by
    ext a p
    simp [eval_isotropicVariable, Matrix.one_apply]
  change Matrix.det (fun a p : Fin (r + 1) =>
    MvPolynomial.eval diagonalEvaluation (isotropicVariable h a p)) = 0 at heval
  rw [hmatrix, Matrix.det_one] at heval
  exact one_ne_zero heval

theorem isotropicMatrix_transpose_mulVec_injective
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (v : Fin (r + 1) → MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hv : Matrix.mulVec
      (Matrix.transpose (fun a p : Fin (r + 1) => isotropicVariable h a p))
      v = 0) :
    v = 0 := by
  by_contra hne
  have hdet := (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hne, hv⟩
  erw [Matrix.det_transpose] at hdet
  exact isotropicMatrix_det_ne_zero h hdet

theorem isotropicMatrix_unusedDerivative_eq_zero_of_shortRoot
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hantiholomorphic : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (t : Fin n)
    (hshort : ∀ p : Fin (r + 1), ambientShortPositiveRoot h p t f = 0)
    (p : Fin (r + 1)) :
    (∑ a : Fin (r + 1),
      isotropicVariable h a p *
        MvPolynomial.pderiv (variableIndex a t) f) = 0 := by
  have hp := hshort p
  rw [ambientShortPositiveRoot_apply] at hp
  have hanti (a : Fin (r + 1)) :
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f = 0 :=
    hantiholomorphic a p
  simpa only [hanti, mul_zero, sub_zero] using hp

theorem unused_pderiv_eq_zero_of_antiholomorphic_and_shortRoot
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hantiholomorphic : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (hshort : ∀ (p : Fin (r + 1)) (t : Fin n),
      2 * (r + 1) ≤ t.val → ambientShortPositiveRoot h p t f = 0)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a t) f = 0 := by
  let v : Fin (r + 1) → MvPolynomial (Fin ((r + 1) * n)) ℂ :=
    fun b => MvPolynomial.pderiv (variableIndex b t) f
  have hv : Matrix.mulVec
      (Matrix.transpose (fun b p : Fin (r + 1) => isotropicVariable h b p))
      v = 0 := by
    funext p
    change (∑ b : Fin (r + 1),
      isotropicVariable h b p *
        MvPolynomial.pderiv (variableIndex b t) f) = 0
    exact isotropicMatrix_unusedDerivative_eq_zero_of_shortRoot
      h f hantiholomorphic t (fun p => hshort p t ht) p
  exact congrFun (isotropicMatrix_transpose_mulVec_injective h v hv) a

theorem unused_pderiv_eq_zero_of_antiholomorphic_and_positiveRootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hantiholomorphic : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (hroot : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a t) f = 0 :=
  unused_pderiv_eq_zero_of_antiholomorphic_and_shortRoot h f
    hantiholomorphic
    (fun p t ht => hroot (.short p t ht)) a t ht

end HigherYoungAllRankHarmonicHighestUnusedDerivativeVanishing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherYoungAllRankHarmonicHighestRootEnergyIdentity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition

def unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) : Finset (Fin n) :=
  Finset.univ.filter (fun t : Fin n => 2 * (r + 1) ≤ t.val)

@[simp] theorem mem_unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (t : Fin n) :
    t ∈ unusedAmbientCoordinates h ↔ 2 * (r + 1) ≤ t.val := by
  simp [unusedAmbientCoordinates]

theorem shortRoot_unusedDerivative
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (b p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.pderiv (variableIndex b t)
        (ambientShortPositiveRoot h p t f) =
      (∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          MvPolynomial.pderiv (variableIndex b t)
            (MvPolynomial.pderiv (variableIndex a t) f) -
        MvPolynomial.X (variableIndex a t) *
          MvPolynomial.pderiv (variableIndex b t)
            (antiholomorphicDerivative h a p f))) -
        antiholomorphicDerivative h b p f := by
  classical
  rw [ambientShortPositiveRoot_apply, map_sum]
  change
    (∑ a : Fin (r + 1),
      MvPolynomial.pderiv (variableIndex b t)
        (isotropicVariable h a p *
            MvPolynomial.pderiv (variableIndex a t) f -
          MvPolynomial.X (variableIndex a t) *
            antiholomorphicDerivative h a p f)) = _
  simp_rw [map_sub, MvPolynomial.pderiv_mul,
    pderiv_outside_isotropicVariable h b _ p t ht,
    zero_mul, zero_add, MvPolynomial.pderiv_X]
  simp only [Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    and_true, ite_mul, one_mul, zero_mul]
  calc
    _ = ∑ a : Fin (r + 1),
          ((isotropicVariable h a p *
            MvPolynomial.pderiv (variableIndex b t)
              (MvPolynomial.pderiv (variableIndex a t) f) -
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex b t)
                (antiholomorphicDerivative h a p f)) -
            if a = b then antiholomorphicDerivative h a p f else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp

theorem shortRoot_unusedDerivative_sum
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    (∑ t ∈ unusedAmbientCoordinates h,
      MvPolynomial.pderiv (variableIndex b t)
        (ambientShortPositiveRoot h p t f)) =
      (∑ t ∈ unusedAmbientCoordinates h,
        ∑ a : Fin (r + 1),
          (isotropicVariable h a p *
            MvPolynomial.pderiv (variableIndex b t)
              (MvPolynomial.pderiv (variableIndex a t) f) -
          MvPolynomial.X (variableIndex a t) *
            MvPolynomial.pderiv (variableIndex b t)
              (antiholomorphicDerivative h a p f))) -
        (unusedAmbientCoordinates h).card •
          antiholomorphicDerivative h b p f := by
  classical
  calc
    _ = ∑ t ∈ unusedAmbientCoordinates h,
          ((∑ a : Fin (r + 1),
            (isotropicVariable h a p *
              MvPolynomial.pderiv (variableIndex b t)
                (MvPolynomial.pderiv (variableIndex a t) f) -
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex b t)
                (antiholomorphicDerivative h a p f))) -
            antiholomorphicDerivative h b p f) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact shortRoot_unusedDerivative h b p t
        ((mem_unusedAmbientCoordinates h t).mp ht) f
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp

theorem shortRoot_unusedDerivative_sum_eq_card_smul_of_rootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroot : ∀ t : Fin n, 2 * (r + 1) ≤ t.val →
      ambientShortPositiveRoot h p t f = 0) :
    (∑ t ∈ unusedAmbientCoordinates h,
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          MvPolynomial.pderiv (variableIndex b t)
            (MvPolynomial.pderiv (variableIndex a t) f) -
        MvPolynomial.X (variableIndex a t) *
          MvPolynomial.pderiv (variableIndex b t)
            (antiholomorphicDerivative h a p f))) =
      (unusedAmbientCoordinates h).card •
        antiholomorphicDerivative h b p f := by
  have hzero :
      (∑ t ∈ unusedAmbientCoordinates h,
        MvPolynomial.pderiv (variableIndex b t)
          (ambientShortPositiveRoot h p t f)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [hroot t ((mem_unusedAmbientCoordinates h t).mp ht), map_zero]
  rw [shortRoot_unusedDerivative_sum h b p f] at hzero
  exact sub_eq_zero.mp hzero

end HigherYoungAllRankHarmonicHighestRootEnergyIdentity

end

namespace HigherYoungIsotropicComplexTraceDecomposition

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

def holomorphicDerivative {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
    (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))

@[simp] theorem holomorphicDerivative_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    holomorphicDerivative h a p f =
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f -
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f := by
  rfl

@[simp] theorem antiholomorphicDerivative_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p f =
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f := by
  rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungFullComplexSpanTraceFree
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem occupiedEven_disjoint_occupiedOdd
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    Disjoint
      (Finset.univ.image (evenCoordinate h))
      (Finset.univ.image (oddCoordinate h)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ht he
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ht
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp he
  exact evenCoordinate_ne_oddCoordinate h p q (hp.trans hq.symm)

theorem occupiedCoordinates_eq_even_union_odd
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    Finset.univ.filter (fun t : Fin n => t.val < 2 * (r + 1)) =
      Finset.univ.image (evenCoordinate h) ∪
        Finset.univ.image (oddCoordinate h) := by
  classical
  ext t
  constructor
  · intro ht
    have hlt : t.val < 2 * (r + 1) :=
      (Finset.mem_filter.mp ht).2
    let p : Fin (r + 1) := ⟨t.val / 2, by omega⟩
    by_cases he : t.val % 2 = 0
    · have hp : evenCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
    · have hp : oddCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
  · intro ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ t, ?_⟩
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
      have hp := p.isLt
      simp only [evenCoordinate_val]
      omega
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
      have hp := p.isLt
      simp only [oddCoordinate_val]
      omega

theorem sum_occupied_eq_even_odd
    {r n : ℕ} {A : Type*} [AddCommMonoid A]
    (h : 2 * (r + 1) ≤ n) (g : Fin n → A) :
    (∑ t ∈ Finset.univ.filter
      (fun t : Fin n => t.val < 2 * (r + 1)), g t) =
      ∑ p : Fin (r + 1),
        (g (evenCoordinate h p) + g (oddCoordinate h p)) := by
  classical
  rw [occupiedCoordinates_eq_even_union_odd h,
    Finset.sum_union (occupiedEven_disjoint_occupiedOdd h)]
  have heven : Set.InjOn (evenCoordinate h)
      (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))) := by
    intro p _ q _ hpq
    exact (evenCoordinate_inj h p q).mp hpq
  have hodd : Set.InjOn (oddCoordinate h)
      (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))) := by
    intro p _ q _ hpq
    exact (oddCoordinate_inj h p q).mp hpq
  rw [Finset.sum_image heven, Finset.sum_image hodd,
    ← Finset.sum_add_distrib]

theorem sum_univ_eq_even_odd_add_unused
    {r n : ℕ} {A : Type*} [AddCommMonoid A]
    (h : 2 * (r + 1) ≤ n) (g : Fin n → A) :
    (∑ t : Fin n, g t) =
      (∑ p : Fin (r + 1),
        (g (evenCoordinate h p) + g (oddCoordinate h p))) +
      ∑ t ∈ unusedAmbientCoordinates h, g t := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun t : Fin n => t.val < 2 * (r + 1)) g
  have hunused :
      Finset.univ.filter
        (fun t : Fin n => ¬t.val < 2 * (r + 1)) =
        unusedAmbientCoordinates h := by
    ext t
    simp [unusedAmbientCoordinates, Nat.not_lt]
  rw [hunused, sum_occupied_eq_even_odd h g] at hsplit
  exact hsplit.symm

theorem occupiedMixedTrace_eq_holomorphic_antiholomorphic
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f) +
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f) =
      ((2 : ℂ)⁻¹) •
        (holomorphicDerivative h a p (antiholomorphicDerivative h b p f) +
          antiholomorphicDerivative h a p (holomorphicDerivative h b p f)) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f) +
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f) = _
  simp only [holomorphicDerivative_apply, antiholomorphicDerivative_apply,
    map_add, map_sub, MvPolynomial.pderiv_C_mul,
    MvPolynomial.smul_eq_C_mul]
  have hI : (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
    rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hhalf :
      (MvPolynomial.C ((2 : ℂ)⁻¹) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) * 2 = 1 := by
    rw [← map_ofNat (MvPolynomial.C :
      ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2,
      ← map_mul]
    norm_num
  linear_combination
    -(MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f) +
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f)) * hhalf +
    (2 * MvPolynomial.C ((2 : ℂ)⁻¹) *
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f)) * hI

theorem complexTraceOperator_eq_isotropicDerivative_add_unused
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexTraceOperator a b f =
      ((2 : ℂ)⁻¹) •
        (∑ p : Fin (r + 1),
          (holomorphicDerivative h a p
            (antiholomorphicDerivative h b p f) +
            antiholomorphicDerivative h a p
              (holomorphicDerivative h b p f))) +
        ∑ t ∈ unusedAmbientCoordinates h,
          MvPolynomial.pderiv (variableIndex a t)
            (MvPolynomial.pderiv (variableIndex b t) f) := by
  unfold complexTraceOperator
  rw [sum_univ_eq_even_odd_add_unused h]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact occupiedMixedTrace_eq_holomorphic_antiholomorphic h a b p f

theorem unusedMixedHessian_eq_neg_isotropicDerivative_of_traceFree
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (htrace : complexTraceOperator a b f = 0) :
    (∑ t ∈ unusedAmbientCoordinates h,
      MvPolynomial.pderiv (variableIndex a t)
        (MvPolynomial.pderiv (variableIndex b t) f)) =
      -(((2 : ℂ)⁻¹) •
        (∑ p : Fin (r + 1),
          (holomorphicDerivative h a p
            (antiholomorphicDerivative h b p f) +
            antiholomorphicDerivative h a p
              (holomorphicDerivative h b p f)))) := by
  rw [complexTraceOperator_eq_isotropicDerivative_add_unused h a b f]
    at htrace
  exact eq_neg_of_add_eq_zero_right htrace

theorem unusedMixedHessian_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (a b : Fin (r + 1)) :
    (∑ t ∈ unusedAmbientCoordinates h,
      MvPolynomial.pderiv (variableIndex a t)
        (MvPolynomial.pderiv (variableIndex b t) f)) =
      -(((2 : ℂ)⁻¹) •
        (∑ p : Fin (r + 1),
          (holomorphicDerivative h a p
            (antiholomorphicDerivative h b p f) +
            antiholomorphicDerivative h a p
              (holomorphicDerivative h b p f)))) := by
  apply unusedMixedHessian_eq_neg_isotropicDerivative_of_traceFree
  exact complexTraceOperator_of_mem_fullYoungComplexPolynomialSpan
    lam hf a b

end

end HigherYoungIsotropicComplexTraceDecomposition

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HigherYoungAllRankAntiHolomorphicRootCommutators

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

theorem complex_pderiv_commute
    {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf =>
      simp [Pi.single_apply, hf]
      split <;> split <;> simp_all <;> ring

theorem pderiv_rowDerivation
    {r n : ℕ} (a i j : Fin (r + 1)) (k : Fin n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.pderiv (variableIndex a k) (rowDerivation i j f) =
      (if a = i then MvPolynomial.pderiv (variableIndex j k) f else 0) +
        rowDerivation i j (MvPolynomial.pderiv (variableIndex a k) f) := by
  classical
  simp only [rowDerivation_apply, map_sum, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib]
  apply congrArg₂ (fun x y : MvPolynomial (Fin ((r + 1) * n)) ℂ => x + y)
  · by_cases hai : a = i
    · subst a
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff]
    · simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff, hai]
  · apply Finset.sum_congr rfl
    intro l _
    rw [complex_pderiv_commute]

theorem rowDerivation_antiholomorphicDerivative_commutator
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b c p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation a b (antiholomorphicDerivative h c p f) -
        antiholomorphicDerivative h c p (rowDerivation a b f) =
      if a = c then -antiholomorphicDerivative h b p f else 0 := by
  classical
  change
    rowDerivation a b
        (MvPolynomial.pderiv (variableIndex c (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex c (oddCoordinate h p)) f) -
      (MvPolynomial.pderiv (variableIndex c (evenCoordinate h p))
          (rowDerivation a b f) +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex c (oddCoordinate h p))
            (rowDerivation a b f)) =
      if a = c then
        -(MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f)
      else 0
  rw [(rowDerivation a b).map_add, (rowDerivation a b).leibniz,
    pderiv_rowDerivation c a b (evenCoordinate h p) f,
    pderiv_rowDerivation c a b (oddCoordinate h p) f]
  have hconstant :
      rowDerivation a b (MvPolynomial.C Complex.I :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
    exact (rowDerivation a b).map_algebraMap Complex.I
  rw [hconstant]
  by_cases hac : a = c
  · subst c
    simp only [ite_true, smul_zero, add_zero, Algebra.smul_def,
      Algebra.algebraMap_self_apply]
    ring
  · have hca : c ≠ a := Ne.symm hac
    simp only [hac, hca, ite_false, smul_zero, add_zero, Algebra.smul_def,
      Algebra.algebraMap_self_apply]
    ring

theorem rowDerivation_antiholomorphicDerivative_matching
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation a b (antiholomorphicDerivative h a p f) -
        antiholomorphicDerivative h a p (rowDerivation a b f) =
      -antiholomorphicDerivative h b p f := by
  simpa using rowDerivation_antiholomorphicDerivative_commutator h a b a p f

end HigherYoungAllRankAntiHolomorphicRootCommutators

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators

namespace HigherYoungAllRankShortRootAntiHolomorphicMixedTraceCancellation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungAllRankAntiHolomorphicRootCommutators

theorem occupiedRowEuler_eq_isotropicDerivatives
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b q : Fin (r + 1))
    (g : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.X (variableIndex a (evenCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
        MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g =
      ((2 : ℂ)⁻¹) •
        (isotropicVariable h a q * holomorphicDerivative h b q g +
          conjugateIsotropicVariable h a q *
            antiholomorphicDerivative h b q g) := by
  simp only [holomorphicDerivative, antiholomorphicDerivative,
    isotropicVariable, conjugateIsotropicVariable,
    Derivation.add_apply, Derivation.sub_apply,
    Derivation.smul_apply, Algebra.smul_def]
  have hI : (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
    rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hhalf :
      (MvPolynomial.C ((2 : ℂ)⁻¹) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) * 2 = 1 := by
    rw [← map_ofNat (MvPolynomial.C :
      ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2,
      ← map_mul]
    norm_num
  change
    MvPolynomial.X (variableIndex a (evenCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
        MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g =
      MvPolynomial.C ((2 : ℂ)⁻¹) *
        ((MvPolynomial.X (variableIndex a (evenCoordinate h q)) +
            MvPolynomial.C Complex.I *
              MvPolynomial.X (variableIndex a (oddCoordinate h q))) *
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g) +
          (MvPolynomial.X (variableIndex a (evenCoordinate h q)) -
            MvPolynomial.C Complex.I *
              MvPolynomial.X (variableIndex a (oddCoordinate h q))) *
            (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g))
  linear_combination
    -(MvPolynomial.X (variableIndex a (evenCoordinate h q)) *
        MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
      MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
        MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g) * hhalf +
    (2 * MvPolynomial.C ((2 : ℂ)⁻¹) *
      MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
      MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g) * hI

theorem rowDerivation_eq_isotropicDerivatives_add_unused
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b : Fin (r + 1))
    (g : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation a b g =
      ((2 : ℂ)⁻¹) •
        (∑ q : Fin (r + 1),
          (isotropicVariable h a q * holomorphicDerivative h b q g +
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h b q g)) +
        ∑ t ∈ unusedAmbientCoordinates h,
          MvPolynomial.X (variableIndex a t) *
            MvPolynomial.pderiv (variableIndex b t) g := by
  rw [rowDerivation_apply, sum_univ_eq_even_odd_add_unused h]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact occupiedRowEuler_eq_isotropicDerivatives h a b q g

end HigherYoungAllRankShortRootAntiHolomorphicMixedTraceCancellation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace HigherYoungAllRankHarmonicRootEnergyTraceRowCancellation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungAllRankShortRootAntiHolomorphicMixedTraceCancellation
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

private theorem energy_trace_row_algebra_metriccodes2_0c475dba
    {ι κ τ S : Type*} [Fintype ι] [Fintype κ]
    [CommRing S]
    (U : Finset τ) (p : κ) (half : S)
    (z zbar : ι → κ → S)
    (H V : ι → τ → S)
    (HBA ABH : ι → κ → S)
    (HA AB : ι → κ → S)
    (row : ι → S)
    (hh : ∀ a : ι,
      (∑ t ∈ U, H a t) =
        -(half * ∑ q : κ, (HBA a q + ABH a q)))
    (hr : ∀ a : ι,
      row a = half * (∑ q : κ,
        (z a q * HA a q + zbar a q * AB a q)) +
          ∑ t ∈ U, V a t) :
    (∑ t ∈ U, ∑ a : ι, (z a p * H a t - V a t)) =
      -(∑ a : ι, row a) +
        half * (∑ q : κ, ∑ a : ι,
          (z a q * HA a q + zbar a q * AB a q -
            z a p * HBA a q - z a p * ABH a q)) := by
  classical
  calc
    (∑ t ∈ U, ∑ a : ι, (z a p * H a t - V a t)) =
        ∑ a : ι,
          (z a p * (∑ t ∈ U, H a t) - ∑ t ∈ U, V a t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ a : ι,
        (-row a + half * ∑ q : κ,
          (z a q * HA a q + zbar a q * AB a q -
            z a p * HBA a q - z a p * ABH a q)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hh a, hr a]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib]
      ring
    _ = -(∑ a : ι, row a) +
        half * (∑ q : κ, ∑ a : ι,
          (z a q * HA a q + zbar a q * AB a q -
            z a p * HBA a q - z a p * ABH a q)) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, Finset.sum_comm]

theorem shortRoot_mixedRemainder_eq_neg_rowDerivation_add_isotropic_traces
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (b p : Fin (r + 1)) :
    (∑ t ∈ unusedAmbientCoordinates h,
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          MvPolynomial.pderiv (variableIndex b t)
            (MvPolynomial.pderiv (variableIndex a t) f) -
          MvPolynomial.X (variableIndex a t) *
            MvPolynomial.pderiv (variableIndex b t)
              (antiholomorphicDerivative h a p f))) =
      -(∑ a : Fin (r + 1),
        rowDerivation a b (antiholomorphicDerivative h a p f)) +
        ((2 : ℂ)⁻¹) •
          (∑ q : Fin (r + 1), ∑ a : Fin (r + 1),
            (isotropicVariable h a q *
              holomorphicDerivative h b q
                (antiholomorphicDerivative h a p f) +
              conjugateIsotropicVariable h a q *
                antiholomorphicDerivative h b q
                  (antiholomorphicDerivative h a p f) -
              isotropicVariable h a p *
                holomorphicDerivative h b q
                  (antiholomorphicDerivative h a q f) -
              isotropicVariable h a p *
                antiholomorphicDerivative h b q
                  (holomorphicDerivative h a q f))) := by
  classical
  let P := MvPolynomial (Fin ((r + 1) * n)) ℂ
  let half : P := MvPolynomial.C ((2 : ℂ)⁻¹)
  have hh (a : Fin (r + 1)) :
      (∑ t ∈ unusedAmbientCoordinates h,
        MvPolynomial.pderiv (variableIndex b t)
          (MvPolynomial.pderiv (variableIndex a t) f)) =
        -(half * ∑ q : Fin (r + 1),
          (holomorphicDerivative h b q
            (antiholomorphicDerivative h a q f) +
            antiholomorphicDerivative h b q
              (holomorphicDerivative h a q f))) := by
    simpa [half, MvPolynomial.smul_eq_C_mul] using
      (unusedMixedHessian_of_mem_fullYoungComplexPolynomialSpan
        h lam hf b a)
  have hr (a : Fin (r + 1)) :
      rowDerivation a b (antiholomorphicDerivative h a p f) =
        half * (∑ q : Fin (r + 1),
          (isotropicVariable h a q *
            holomorphicDerivative h b q
              (antiholomorphicDerivative h a p f) +
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h b q
                (antiholomorphicDerivative h a p f))) +
          ∑ t ∈ unusedAmbientCoordinates h,
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex b t)
                (antiholomorphicDerivative h a p f) := by
    simpa [half, MvPolynomial.smul_eq_C_mul] using
      (rowDerivation_eq_isotropicDerivatives_add_unused h a b
        (antiholomorphicDerivative h a p f))
  have hidentity := energy_trace_row_algebra_metriccodes2_0c475dba
    (unusedAmbientCoordinates h) p half
    (fun a q => isotropicVariable h a q)
    (fun a q => conjugateIsotropicVariable h a q)
    (fun a t => MvPolynomial.pderiv (variableIndex b t)
      (MvPolynomial.pderiv (variableIndex a t) f))
    (fun a t => MvPolynomial.X (variableIndex a t) *
      MvPolynomial.pderiv (variableIndex b t)
        (antiholomorphicDerivative h a p f))
    (fun a q => holomorphicDerivative h b q
      (antiholomorphicDerivative h a q f))
    (fun a q => antiholomorphicDerivative h b q
      (holomorphicDerivative h a q f))
    (fun a q => holomorphicDerivative h b q
      (antiholomorphicDerivative h a p f))
    (fun a q => antiholomorphicDerivative h b q
      (antiholomorphicDerivative h a p f))
    (fun a => rowDerivation a b (antiholomorphicDerivative h a p f))
    hh hr
  simpa [half, MvPolynomial.smul_eq_C_mul] using hidentity

end HigherYoungAllRankHarmonicRootEnergyTraceRowCancellation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

private theorem complexPolynomial_pderiv_commute_metriccodes2_3f70f505
    {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf =>
      simp [Pi.single_apply, hf]
      split <;> split <;> simp_all <;> ring

private def differenceHolomorphicDerivative_metriccodes2_3f70f505 {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) -
    (MvPolynomial.C Complex.I : MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))

private theorem pderiv_even_conjugateIsotropicVariable_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then 1 else 0 := by
  classical
  simp [conjugateIsotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    evenCoordinate_inj, evenCoordinate_ne_oddCoordinate,
    Ne.symm (evenCoordinate_ne_oddCoordinate h p j), eq_comm]

private theorem pderiv_odd_conjugateIsotropicVariable_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then -MvPolynomial.C Complex.I else 0 := by
  classical
  simp [conjugateIsotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    oddCoordinate_inj, evenCoordinate_ne_oddCoordinate,
    Ne.symm (evenCoordinate_ne_oddCoordinate h j p), eq_comm]
  split_ifs <;> simp

private theorem antiholomorphicDerivative_conjugateIsotropicVariable_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    antiholomorphicDerivative h a p (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then 2 else 0 := by
  change MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
      (conjugateIsotropicVariable h i j) +
    MvPolynomial.C Complex.I *
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (conjugateIsotropicVariable h i j) = _
  rw [pderiv_even_conjugateIsotropicVariable_metriccodes2_3f70f505,
    pderiv_odd_conjugateIsotropicVariable_metriccodes2_3f70f505]
  split_ifs with hp
  · simp [← map_mul, Complex.I_mul_I]
    norm_num
  · simp

private theorem antiholomorphicDerivative_differenceHolomorphicDerivative_commute_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p (differenceHolomorphicDerivative_metriccodes2_3f70f505 h b q f) =
      differenceHolomorphicDerivative_metriccodes2_3f70f505 h b q (antiholomorphicDerivative h a p f) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) =
      MvPolynomial.pderiv (variableIndex b (evenCoordinate h q))
        (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f) -
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q))
            (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)
  simp only [map_sub, map_add, MvPolynomial.pderiv_C_mul]
  rw [complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f]
  ring

theorem antiholomorphicDerivative_antiholomorphicDerivative_commute
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p (antiholomorphicDerivative h b q f) =
      antiholomorphicDerivative h b q (antiholomorphicDerivative h a p f) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) =
      MvPolynomial.pderiv (variableIndex b (evenCoordinate h q))
        (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f) +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q))
            (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)
  simp only [map_add, MvPolynomial.pderiv_C_mul]
  rw [complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f]
  ring

private theorem ambientPositiveRoot_apply_holomorphic_antiholomorphic_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p * differenceHolomorphicDerivative_metriccodes2_3f70f505 h a q f -
          conjugateIsotropicVariable h a q *
            antiholomorphicDerivative h a p f) := by
  rw [ambientPositiveRoot_apply]
  rfl

theorem ambientPositiveRoot_antiholomorphicDerivative_commutator_apply
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b s : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q (antiholomorphicDerivative h b s f) -
      antiholomorphicDerivative h b s (ambientPositiveRoot h p q f) =
      if s = q then (2 : ℂ) • antiholomorphicDerivative h b p f else 0 := by
  classical
  rw [ambientPositiveRoot_apply_holomorphic_antiholomorphic_metriccodes2_3f70f505,
    ambientPositiveRoot_apply_holomorphic_antiholomorphic_metriccodes2_3f70f505, map_sum,
    ← Finset.sum_sub_distrib]
  have hterm (a : Fin (r + 1)) :
      (isotropicVariable h a p *
          differenceHolomorphicDerivative_metriccodes2_3f70f505 h a q
            (antiholomorphicDerivative h b s f) -
        conjugateIsotropicVariable h a q *
          antiholomorphicDerivative h a p
            (antiholomorphicDerivative h b s f)) -
        antiholomorphicDerivative h b s
          (isotropicVariable h a p * differenceHolomorphicDerivative_metriccodes2_3f70f505 h a q f -
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h a p f) =
      if a = b ∧ s = q then
        (2 : ℂ) • antiholomorphicDerivative h b p f
      else 0 := by
    rw [map_sub, (antiholomorphicDerivative h b s).leibniz,
      (antiholomorphicDerivative h b s).leibniz,
      antiholomorphicDerivative_isotropicVariable,
      antiholomorphicDerivative_conjugateIsotropicVariable_metriccodes2_3f70f505,
      antiholomorphicDerivative_differenceHolomorphicDerivative_commute_metriccodes2_3f70f505,
      antiholomorphicDerivative_antiholomorphicDerivative_commute]
    by_cases hab : a = b
    · subst a
      by_cases hsq : s = q
      · subst s
        simp [Algebra.smul_def]
        rw [map_ofNat (MvPolynomial.C :
          ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
        ring
      · simp [hsq]
    · simp [hab, Ne.symm hab]
  simp_rw [hterm]
  by_cases hsq : s = q <;> simp [hsq]

theorem ambientPositiveRoot_antiholomorphicDerivative_of_rootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b : Fin (r + 1)) (_hpq : p ≠ q)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : ambientPositiveRoot h p q f = 0) :
    ambientPositiveRoot h p q (antiholomorphicDerivative h b q f) =
      (2 : ℂ) • antiholomorphicDerivative h b p f := by
  have hcomm :=
    ambientPositiveRoot_antiholomorphicDerivative_commutator_apply
      h p q b q f
  simpa [hf] using hcomm

end HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator

namespace HigherYoungAmbientSumRootHolomorphicDerivativeCommutator

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAmbientPositiveRootGeneratorAction
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition

attribute [-simp] antiholomorphicDerivative_apply holomorphicDerivative_apply

@[simp] theorem holomorphicDerivative_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    holomorphicDerivative h a p (isotropicVariable h i j) =
      if a = i ∧ p = j then 2 else 0 := by
  rw [holomorphicDerivative_apply, pderiv_even_isotropicVariable,
    pderiv_odd_isotropicVariable]
  split_ifs with heq
  · simp [← map_mul, Complex.I_mul_I]
    norm_num
  · simp

theorem complexPolynomial_pderiv_commute {ι : Type*}
    (i j : ι) (f : MvPolynomial ι ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
      simp [Pi.single_apply, hp]
      split <;> split <;> simp_all <;> ring

theorem antiholomorphicDerivative_holomorphicDerivative_commute
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p (holomorphicDerivative h b q f) =
      holomorphicDerivative h b q (antiholomorphicDerivative h a p f) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) =
      MvPolynomial.pderiv (variableIndex b (evenCoordinate h q))
        (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f) -
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q))
            (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)
  simp only [map_sub, map_add, MvPolynomial.pderiv_C_mul]
  rw [complexPolynomial_pderiv_commute
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f,
    complexPolynomial_pderiv_commute
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f]
  ring

@[simp] theorem ambientSumPositiveRoot_self {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) :
    ambientSumPositiveRoot h p p = 0 := by
  simp [ambientSumPositiveRoot]

theorem ambientSumPositiveRoot_apply_antiholomorphic {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientSumPositiveRoot h p q f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p * antiholomorphicDerivative h a q f -
          isotropicVariable h a q * antiholomorphicDerivative h a p f) := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1),
      (isotropicVariable h a p • antiholomorphicDerivative h a q -
        isotropicVariable h a q • antiholomorphicDerivative h a p))) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem ambientSumPositiveRoot_holomorphicDerivative_commutator_apply
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b s : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b s f) -
      holomorphicDerivative h b s (ambientSumPositiveRoot h p q f) =
      (if s = q then (2 : ℂ) • antiholomorphicDerivative h b p f else 0) -
        (if s = p then (2 : ℂ) • antiholomorphicDerivative h b q f else 0) := by
  classical
  rw [ambientSumPositiveRoot_apply_antiholomorphic,
    ambientSumPositiveRoot_apply_antiholomorphic, map_sum]
  rw [← Finset.sum_sub_distrib]
  have hterm (a : Fin (r + 1)) :
      (isotropicVariable h a p *
          antiholomorphicDerivative h a q (holomorphicDerivative h b s f) -
        isotropicVariable h a q *
          antiholomorphicDerivative h a p (holomorphicDerivative h b s f)) -
        holomorphicDerivative h b s
          (isotropicVariable h a p * antiholomorphicDerivative h a q f -
            isotropicVariable h a q * antiholomorphicDerivative h a p f) =
      (if a = b ∧ s = q then
        (2 : ℂ) • antiholomorphicDerivative h b p f else 0) -
      (if a = b ∧ s = p then
        (2 : ℂ) • antiholomorphicDerivative h b q f else 0) := by
    rw [map_sub, (holomorphicDerivative h b s).leibniz,
      (holomorphicDerivative h b s).leibniz,
      antiholomorphicDerivative_holomorphicDerivative_commute,
      antiholomorphicDerivative_holomorphicDerivative_commute,
      holomorphicDerivative_isotropicVariable,
      holomorphicDerivative_isotropicVariable]
    by_cases hab : a = b
    · subst a
      by_cases hsq : s = q <;> by_cases hsp : s = p <;>
        simp_all [smul_eq_mul, Algebra.smul_def] <;>
        rw [map_ofNat (MvPolynomial.C :
          ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2] <;> ring
    · simp [hab, Ne.symm hab, smul_eq_mul]
  simp_rw [hterm]
  by_cases hsq : s = q <;> by_cases hsp : s = p <;>
    simp_all [Finset.sum_sub_distrib, eq_comm]

theorem ambientSumPositiveRoot_holomorphicDerivative_commutator
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b : Fin (r + 1)) (hpq : p ≠ q)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b q f) -
      holomorphicDerivative h b q (ambientSumPositiveRoot h p q f) =
      (2 : ℂ) • antiholomorphicDerivative h b p f := by
  rw [ambientSumPositiveRoot_holomorphicDerivative_commutator_apply]
  simp [Ne.symm hpq]

theorem ambientSumPositiveRoot_holomorphicDerivative_of_rootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b : Fin (r + 1)) (hpq : p ≠ q)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : ambientSumPositiveRoot h p q f = 0) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b q f) =
      (2 : ℂ) • antiholomorphicDerivative h b p f := by
  have hcomm := ambientSumPositiveRoot_holomorphicDerivative_commutator
    h p q b hpq f
  simpa [hf] using hcomm

end HigherYoungAmbientSumRootHolomorphicDerivativeCommutator

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAmbientSumRootAllHighestHolomorphicEvaluation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAmbientSumRootHolomorphicDerivativeCommutator

theorem ambientSumPositiveRoot_swap {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q = -ambientSumPositiveRoot h q p := by
  classical
  unfold ambientSumPositiveRoot
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  abel

theorem ambientSumPositiveRoot_eq_zero_of_all_positive_root_highest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q f = 0 := by
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · exact hroots (.sum p q hpq)
  · subst q
    simp [ambientSumPositiveRoot_self]
  · have hroot : ambientSumPositiveRoot h q p f = 0 :=
      hroots (.sum q p hqp)
    have hswap := DFunLike.congr_fun (ambientSumPositiveRoot_swap h p q) f
    simpa [hroot] using hswap

theorem ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (p q b : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b q f) =
      if p = q then 0 else
        (2 : ℂ) • antiholomorphicDerivative h b p f := by
  classical
  by_cases hpq : p = q
  · subst q
    simp [ambientSumPositiveRoot_self]
  · rw [if_neg hpq]
    exact ambientSumPositiveRoot_holomorphicDerivative_of_rootKernel
      h p q b hpq f
      (ambientSumPositiveRoot_eq_zero_of_all_positive_root_highest
        h f hroots p q)

theorem sum_ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (p b : Fin (r + 1)) :
    (∑ q : Fin (r + 1),
      ambientSumPositiveRoot h p q (holomorphicDerivative h b q f)) =
      ((2 * r : ℕ) : ℂ) • antiholomorphicDerivative h b p f := by
  classical
  simp_rw [ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
    h f hroots p _ b]
  have hcount :
      (∑ q : Fin (r + 1), if p = q then (0 : ℂ) else 2) =
        (r : ℂ) * 2 := by
    calc
      (∑ q : Fin (r + 1), if p = q then (0 : ℂ) else 2) =
          ∑ q ∈ Finset.univ.erase p,
            (if p = q then (0 : ℂ) else 2) := by
            simpa using
              (Finset.sum_erase_add (Finset.univ : Finset (Fin (r + 1)))
                (fun q => if p = q then (0 : ℂ) else 2)
                (Finset.mem_univ p)).symm
      _ = ∑ _q ∈ Finset.univ.erase p, (2 : ℂ) := by
            apply Finset.sum_congr rfl
            intro q hq
            have hneq : p ≠ q :=
              Ne.symm (Finset.ne_of_mem_erase hq)
            simp [hneq]
      _ = (r : ℂ) * 2 := by
            rw [Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ p)]
            simp [nsmul_eq_mul]
  calc
    (∑ q : Fin (r + 1),
        if p = q then 0 else
          (2 : ℂ) • antiholomorphicDerivative h b p f) =
      (∑ q : Fin (r + 1), if p = q then (0 : ℂ) else 2) •
        antiholomorphicDerivative h b p f := by
          rw [Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro q _
          split_ifs <;> simp
    _ = ((2 * r : ℕ) : ℂ) • antiholomorphicDerivative h b p f := by
          rw [hcount]
          congr 1
          push_cast
          ring

end HigherYoungAmbientSumRootAllHighestHolomorphicEvaluation

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankHarmonicHighestRootCoercivity

open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity

theorem card_unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    (unusedAmbientCoordinates h).card = n - 2 * (r + 1) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · let first : Fin n := ⟨2 * (r + 1), hlt⟩
    have hinterval : unusedAmbientCoordinates h = Finset.Ici first := by
      ext t
      simp only [mem_unusedAmbientCoordinates, Finset.mem_Ici]
      change 2 * (r + 1) ≤ t.val ↔ first.val ≤ t.val
      rfl
    rw [hinterval, Fin.card_Ici]
  · have hempty : unusedAmbientCoordinates h = ∅ := by
      ext t
      simp [unusedAmbientCoordinates]
      omega
    rw [hempty, Finset.card_empty]
    omega

theorem two_le_card_unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n) :
    2 ≤ (unusedAmbientCoordinates h).card := by
  rw [card_unusedAmbientCoordinates h]
  omega

theorem triangularResidual_eq_rowTail_add_columnTail {r : ℕ}
    (b p : Fin (r + 1)) :
    2 * (r + 1) - 2 - b.val - p.val =
      (r - b.val) + (r - p.val) := by
  have hb := b.isLt
  have hp := p.isLt
  omega

def harmonicHighestTriangularCoefficient {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) : ℕ :=
  (unusedAmbientCoordinates h).card + lam b + mu p +
    (2 * (r + 1) - 2 - b.val - p.val)

theorem harmonicHighestTriangularCoefficient_eq_tails {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    harmonicHighestTriangularCoefficient h lam mu b p =
      (unusedAmbientCoordinates h).card + lam b + mu p +
        (r - b.val) + (r - p.val) := by
  rw [harmonicHighestTriangularCoefficient,
    triangularResidual_eq_rowTail_add_columnTail]
  omega

theorem two_le_harmonicHighestTriangularCoefficient {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    2 ≤ harmonicHighestTriangularCoefficient h lam mu b p := by
  have hcard := two_le_card_unusedAmbientCoordinates h hstable
  unfold harmonicHighestTriangularCoefficient
  omega

theorem harmonicHighestTriangularCoefficient_ne_zero {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    harmonicHighestTriangularCoefficient h lam mu b p ≠ 0 := by
  have hpositive :=
    two_le_harmonicHighestTriangularCoefficient h hstable lam mu b p
  omega

theorem harmonicHighestTriangularCoefficient_complex_ne_zero {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    (harmonicHighestTriangularCoefficient h lam mu b p : ℂ) ≠ 0 := by
  exact_mod_cast
    harmonicHighestTriangularCoefficient_ne_zero h hstable lam mu b p

end HigherYoungAllRankHarmonicHighestRootCoercivity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootCoercivity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity

theorem sum_ite_lt_scalar {r : ℕ} (b : Fin (r + 1)) (c : ℂ) :
    (∑ a : Fin (r + 1), if a < b then c else 0) =
      (b.val : ℂ) * c := by
  classical
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun a : Fin (r + 1) => a < b) =
        Finset.Iio b := by
    ext a
    simp
  rw [hfilter, Finset.sum_const, Fin.card_Iio]
  simp [nsmul_eq_mul]

theorem sum_ite_gt_scalar {r : ℕ} (p : Fin (r + 1)) (c : ℂ) :
    (∑ q : Fin (r + 1), if p < q then c else 0) =
      ((r - p.val : ℕ) : ℂ) * c := by
  classical
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun q : Fin (r + 1) => p < q) =
        Finset.Ioi p := by
    ext q
    simp
  rw [hfilter, Finset.sum_const, Fin.card_Ioi]
  simp [nsmul_eq_mul]

theorem sum_rowHighest_scalar {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (b : Fin (r + 1)) :
    (∑ a : Fin (r + 1),
      if a < b then -(1 : ℂ)
      else if a = b then (lam b : ℂ) - 1 else 0) =
      (lam b : ℂ) - 1 - (b.val : ℂ) := by
  classical
  calc
    _ = (∑ a : Fin (r + 1), if a < b then -(1 : ℂ) else 0) +
          (∑ a : Fin (r + 1),
            if a = b then (lam b : ℂ) - 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hab : a < b
      · simp [hab, ne_of_lt hab]
      · simp [hab]
    _ = _ := by
      rw [sum_ite_lt_scalar]
      simp
      ring

theorem sum_differenceHighest_scalar {r : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : Fin (r + 1)) :
    (∑ q : Fin (r + 1),
      if q < p then 0
      else if q = p then (2 * mu p : ℕ) + (2 : ℂ)
      else (2 : ℂ)) =
      (2 * mu p : ℕ) + 2 + 2 * ((r - p.val : ℕ) : ℂ) := by
  classical
  calc
    _ = (∑ q : Fin (r + 1),
          if q = p then (2 * mu p : ℕ) + (2 : ℂ) else 0) +
        (∑ q : Fin (r + 1), if p < q then (2 : ℂ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      rcases lt_trichotomy q p with hlt | heq | hgt
      · simp [hlt, hlt.ne, not_lt_of_gt hlt]
      · subst q
        simp
      · simp [not_lt_of_gt hgt, hgt.ne', hgt]
    _ = _ := by
      rw [sum_ite_gt_scalar]
      simp
      ring

theorem harmonicHighestTriangularCoefficient_complex_eq
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam mu : Fin (r + 1) → ℕ) (b p : Fin (r + 1)) :
    ((harmonicHighestTriangularCoefficient h lam mu b p : ℕ) : ℂ) =
      ((unusedAmbientCoordinates h).card : ℂ) +
      ((lam b : ℂ) - 1 - (b.val : ℂ)) +
      ((2 : ℂ)⁻¹) *
        (((2 * mu p : ℕ) : ℂ) + 2 +
          2 * ((r - p.val : ℕ) : ℂ) + 2 * (r : ℂ)) := by
  rw [harmonicHighestTriangularCoefficient_eq_tails]
  have hb : b.val ≤ r := by omega
  have hp : p.val ≤ r := by omega
  push_cast
  rw [Nat.cast_sub hb, Nat.cast_sub hp]
  norm_num
  ring

end HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

namespace HigherYoungAllRankAntiHolomorphicTriangularSums

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungFullComplexSpanRowEquations
open MetricCodes.Spherical.HigherYoungAllRankAntiHolomorphicRootCommutators
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

theorem rowDerivation_antiholomorphic_sum_of_later_rows
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (b p : Fin (r + 1))
    (hrowLater : ∀ a : Fin (r + 1), b < a →
      antiholomorphicDerivative h a p f = 0) :
    (∑ a : Fin (r + 1),
      rowDerivation a b (antiholomorphicDerivative h a p f)) =
      ((lam b : ℂ) - 1 - (b.val : ℂ)) •
        antiholomorphicDerivative h b p f := by
  classical
  have hterm (a : Fin (r + 1)) :
      rowDerivation a b (antiholomorphicDerivative h a p f) =
        (if a < b then -(1 : ℂ)
          else if a = b then (lam b : ℂ) - 1 else 0) •
            antiholomorphicDerivative h b p f := by
    rcases lt_trichotomy a b with hab | hab | hab
    · have hupper :=
        rowDerivation_upper_of_mem_fullYoungComplexPolynomialSpan
          lam hf a b hab
      have hcomm :=
        rowDerivation_antiholomorphicDerivative_matching h a b p f
      rw [hupper, map_zero, sub_zero] at hcomm
      simpa [hab, add_comm] using hcomm
    · subst a
      have hrow :=
        rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan lam hf b
      have hcomm :=
        rowDerivation_antiholomorphicDerivative_matching h b b p f
      rw [hrow, (antiholomorphicDerivative h b p).map_smul] at hcomm
      simp only [lt_self_iff_false, ite_false, ite_true]
      calc
        _ = (lam b : ℂ) • antiholomorphicDerivative h b p f -
              antiholomorphicDerivative h b p f := by
          linear_combination hcomm
        _ = _ := by
          module
    · have hzero := hrowLater a hab
      rw [hzero, map_zero]
      simp [not_lt_of_gt hab, ne_of_gt hab]
  calc
    (∑ a : Fin (r + 1),
      rowDerivation a b (antiholomorphicDerivative h a p f)) =
        ∑ a : Fin (r + 1),
          (if a < b then -(1 : ℂ)
            else if a = b then (lam b : ℂ) - 1 else 0) •
              antiholomorphicDerivative h b p f := by
          apply Finset.sum_congr rfl
          intro a _
          exact hterm a
    _ = (∑ a : Fin (r + 1),
          if a < b then -(1 : ℂ)
          else if a = b then (lam b : ℂ) - 1 else 0) •
            antiholomorphicDerivative h b p f := by
          rw [Finset.sum_smul]
    _ = _ := by
          rw [sum_rowHighest_scalar]

end HigherYoungAllRankAntiHolomorphicTriangularSums

namespace HigherYoungAllRankActualHighestCasimirRigidity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

theorem ambientPositiveRoot_antiholomorphic_sum_of_earlier_columns
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℕ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan h p f = ((2 * mu p : ℕ) : ℂ) • f)
    (b p : Fin (r + 1))
    (hcolEarlier : ∀ q : Fin (r + 1), q < p →
      antiholomorphicDerivative h b q f = 0) :
    (∑ q : Fin (r + 1),
      ambientPositiveRoot h p q
        (antiholomorphicDerivative h b q f)) =
      (((2 * mu p : ℕ) : ℂ) + 2 +
        2 * ((r - p.val : ℕ) : ℂ)) •
          antiholomorphicDerivative h b p f := by
  classical
  have hterm (q : Fin (r + 1)) :
      ambientPositiveRoot h p q
          (antiholomorphicDerivative h b q f) =
        (if q < p then 0
          else if q = p then ((2 * mu p : ℕ) : ℂ) + 2
          else (2 : ℂ)) • antiholomorphicDerivative h b p f := by
    rcases lt_trichotomy q p with hqp | hqp | hqp
    · rw [hcolEarlier q hqp, map_zero]
      simp [hqp]
    · subst q
      have hcomm :
        ambientCartan h p (antiholomorphicDerivative h b p f) -
          antiholomorphicDerivative h b p (ambientCartan h p f) =
            (2 : ℂ) • antiholomorphicDerivative h b p f := by
        simpa [ambientCartan] using
          ambientPositiveRoot_antiholomorphicDerivative_commutator_apply
            h p p b p f
      rw [hcartan p, (antiholomorphicDerivative h b p).map_smul] at hcomm
      simp only [lt_self_iff_false, ite_false, ite_true]
      rw [add_smul]
      simpa [ambientCartan, add_comm] using (sub_eq_iff_eq_add.mp hcomm)
    · have hroot := hroots (.difference p q hqp)
      have hdiff := ambientPositiveRoot_antiholomorphicDerivative_of_rootKernel
        h p q b (ne_of_lt hqp) f hroot
      simpa [not_lt_of_gt hqp, ne_of_gt hqp] using hdiff
  calc
    (∑ q : Fin (r + 1),
      ambientPositiveRoot h p q
        (antiholomorphicDerivative h b q f)) =
        ∑ q : Fin (r + 1),
          (if q < p then 0
            else if q = p then ((2 * mu p : ℕ) : ℂ) + 2
            else (2 : ℂ)) • antiholomorphicDerivative h b p f := by
          apply Finset.sum_congr rfl
          intro q _
          exact hterm q
    _ = (∑ q : Fin (r + 1),
          if q < p then 0
          else if q = p then ((2 * mu p : ℕ) : ℂ) + 2
          else (2 : ℂ)) • antiholomorphicDerivative h b p f := by
          rw [Finset.sum_smul]
    _ = _ := by
          rw [sum_differenceHighest_scalar mu p]

end HigherYoungAllRankActualHighestCasimirRigidity

end

section

set_option autoImplicit false

namespace HigherYoungFiniteDescendingAscendingInduction

theorem fin_descending_ascending_induction
    {m : ℕ} {P : Fin m → Fin m → Prop}
    (hstep : ∀ b p : Fin m,
      (∀ a : Fin m, b < a → ∀ q : Fin m, P a q) →
      (∀ q : Fin m, q < p → P b q) → P b p) :
    ∀ b p : Fin m, P b p := by
  intro b
  induction hd : m - b.val using Nat.strong_induction_on generalizing b with
  | ind d ih =>
      intro p
      induction hp : p.val using Nat.strong_induction_on generalizing p with
      | ind e ihe =>
          apply hstep b p
          · intro a hba q
            apply ih (m - a.val) (by omega) a rfl q
          · intro q hqp
            apply ihe q.val (by omega) q rfl

end HigherYoungFiniteDescendingAscendingInduction

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators

namespace HigherYoungAllRankActualHighestAntiHolomorphicRecurrence

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAmbientSumRootHolomorphicDerivativeCommutator
open MetricCodes.Spherical.HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator
open MetricCodes.Spherical.HigherYoungAmbientSumRootAllHighestHolomorphicEvaluation
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootCoercivity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping
open MetricCodes.Spherical.HigherYoungAllRankHarmonicRootEnergyTraceRowCancellation
open MetricCodes.Spherical.HigherYoungAllRankAntiHolomorphicTriangularSums
open MetricCodes.Spherical.HigherYoungAllRankActualHighestCasimirRigidity
open MetricCodes.Spherical.HigherYoungFiniteDescendingAscendingInduction

private theorem ambientPositiveRoot_apply_isotropicDerivatives_metriccodes2_4c407e12
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q : Fin (r + 1))
    (g : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q g =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p * holomorphicDerivative h a q g -
          conjugateIsotropicVariable h a q *
            antiholomorphicDerivative h a p g) := by
  rw [ambientPositiveRoot_apply]
  rfl

private theorem mixedIsotropicRemainder_eq_negative_root_actions_metriccodes2_4c407e12
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (b p q : Fin (r + 1)) :
    (∑ a : Fin (r + 1),
      (isotropicVariable h a q *
          holomorphicDerivative h b q
            (antiholomorphicDerivative h a p f) +
        conjugateIsotropicVariable h a q *
          antiholomorphicDerivative h b q
            (antiholomorphicDerivative h a p f) -
        isotropicVariable h a p *
          holomorphicDerivative h b q
            (antiholomorphicDerivative h a q f) -
        isotropicVariable h a p *
          antiholomorphicDerivative h b q
            (holomorphicDerivative h a q f))) =
      -(ambientSumPositiveRoot h p q
          (holomorphicDerivative h b q f) +
        ambientPositiveRoot h p q
          (antiholomorphicDerivative h b q f)) := by
  classical
  rw [ambientSumPositiveRoot_apply_antiholomorphic,
    ambientPositiveRoot_apply_isotropicDerivatives_metriccodes2_4c407e12,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← antiholomorphicDerivative_holomorphicDerivative_commute
        h a p b q f,
      antiholomorphicDerivative_antiholomorphicDerivative_commute
        h b q a p f,
      ← antiholomorphicDerivative_holomorphicDerivative_commute
        h a q b q f,
      antiholomorphicDerivative_holomorphicDerivative_commute
        h b q a q f]
  ring

theorem harmonicHighestRoot_antiholomorphic_operator_recurrence
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (b p : Fin (r + 1)) :
    (((unusedAmbientCoordinates h).card + r : ℕ) : ℂ) •
          antiholomorphicDerivative h b p f +
        (∑ a : Fin (r + 1),
          rowDerivation a b (antiholomorphicDerivative h a p f)) +
        ((2 : ℂ)⁻¹) •
          (∑ q : Fin (r + 1),
            ambientPositiveRoot h p q
              (antiholomorphicDerivative h b q f)) = 0 := by
  classical
  have henergy :=
    shortRoot_unusedDerivative_sum_eq_card_smul_of_rootKernel
      h b p f (fun t ht => hroots (.short p t ht))
  rw [shortRoot_mixedRemainder_eq_neg_rowDerivation_add_isotropic_traces
        h lam hf b p] at henergy
  have hdouble :
      (∑ q : Fin (r + 1),
        ∑ a : Fin (r + 1),
          (isotropicVariable h a q *
              holomorphicDerivative h b q
                (antiholomorphicDerivative h a p f) +
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h b q
                (antiholomorphicDerivative h a p f) -
            isotropicVariable h a p *
              holomorphicDerivative h b q
                (antiholomorphicDerivative h a q f) -
            isotropicVariable h a p *
              antiholomorphicDerivative h b q
                (holomorphicDerivative h a q f))) =
        -((∑ q : Fin (r + 1),
            ambientSumPositiveRoot h p q
              (holomorphicDerivative h b q f)) +
          (∑ q : Fin (r + 1),
            ambientPositiveRoot h p q
              (antiholomorphicDerivative h b q f))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl
      (fun q _ => mixedIsotropicRemainder_eq_negative_root_actions_metriccodes2_4c407e12 h f b p q)
  rw [hdouble,
    sum_ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
      h f hroots p b,
    ← Nat.cast_smul_eq_nsmul ℂ] at henergy
  have hhalf :
      ((2 : ℂ)⁻¹) * (((2 * r : ℕ) : ℂ)) = (r : ℂ) := by
    push_cast
    ring
  rw [smul_neg, smul_add, smul_smul, hhalf] at henergy
  have hcard :
      (((unusedAmbientCoordinates h).card + r : ℕ) : ℂ) =
        ((unusedAmbientCoordinates h).card : ℂ) + (r : ℂ) := by
    push_cast
    rfl
  rw [hcard, add_smul]
  linear_combination -henergy

theorem antiholomorphicDerivative_eq_zero_of_positiveRootKernel_nonnegativeCartan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan h p f = ((2 * mu p : ℕ) : ℂ) • f) :
    ∀ b p : Fin (r + 1), antiholomorphicDerivative h b p f = 0 := by
  apply fin_descending_ascending_induction
  intro b p hrowLater hcolEarlier
  have hrec := harmonicHighestRoot_antiholomorphic_operator_recurrence
    h lam hf hroots b p
  rw [rowDerivation_antiholomorphic_sum_of_later_rows
        h lam hf b p (fun a ha => hrowLater a ha p),
      ambientPositiveRoot_antiholomorphic_sum_of_earlier_columns
        h mu f hroots hcartan b p hcolEarlier] at hrec
  have hcoefficient :
      (harmonicHighestTriangularCoefficient h lam mu b p : ℂ) •
        antiholomorphicDerivative h b p f = 0 := by
    have hcard :
        (((unusedAmbientCoordinates h).card + r : ℕ) : ℂ) =
          ((unusedAmbientCoordinates h).card : ℂ) + (r : ℂ) := by
      push_cast
      rfl
    rw [hcard] at hrec
    calc
      (harmonicHighestTriangularCoefficient h lam mu b p : ℂ) •
          antiholomorphicDerivative h b p f =
        (((unusedAmbientCoordinates h).card : ℂ) + (r : ℂ) +
          ((lam b : ℂ) - 1 - (b.val : ℂ)) +
          ((2 : ℂ)⁻¹) *
            (((2 * mu p : ℕ) : ℂ) + 2 +
              2 * ((r - p.val : ℕ) : ℂ))) •
            antiholomorphicDerivative h b p f := by
              congr 1
              rw [harmonicHighestTriangularCoefficient_complex_eq]
              field_simp
              ring
      _ = 0 := by
            rw [add_smul, add_smul, mul_smul]
            exact hrec
  exact (smul_eq_zero.mp hcoefficient).resolve_left
    (harmonicHighestTriangularCoefficient_complex_ne_zero
      h hstable lam mu b p)

end HigherYoungAllRankActualHighestAntiHolomorphicRecurrence

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankShortNegativeRootNilpotence

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

def ambientShortNegativeRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) (t : Fin n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  -complexAmbientRotation (r := r) (evenCoordinate h p) t +
    Complex.I • complexAmbientRotation (r := r) (oddCoordinate h p) t

end HigherYoungAllRankShortNegativeRootNilpotence

end

namespace HigherYoungAllRankHighestShortRootWeightNonnegative

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankDominantHighestLinePreservation
open MetricCodes.Spherical.HigherYoungAllRankShortNegativeRootNilpotence
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

@[simp] theorem complexAmbientCoordinateDerivation_X
    {r n : ℕ} (a b : Fin n) (i : Fin (r + 1)) (k : Fin n) :
    complexAmbientCoordinateDerivation (r := r) a b
        (MvPolynomial.X (variableIndex i k) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      if b = k then MvPolynomial.X (variableIndex i a) else 0 := by
  classical
  rw [complexAmbientCoordinateDerivation_apply]
  by_cases hbk : b = k
  · subst k
    simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff]
  · have hkb : k ≠ b := Ne.symm hbk
    simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff, hbk, hkb]

@[simp] theorem complexAmbientRotation_X
    {r n : ℕ} (a b : Fin n) (i : Fin (r + 1)) (k : Fin n) :
    complexAmbientRotation (r := r) a b
        (MvPolynomial.X (variableIndex i k) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      (if b = k then MvPolynomial.X (variableIndex i a) else 0) -
        (if a = k then MvPolynomial.X (variableIndex i b) else 0) := by
  change
    complexAmbientCoordinateDerivation (r := r) a b
        (MvPolynomial.X (variableIndex i k)) -
      complexAmbientCoordinateDerivation (r := r) b a
        (MvPolynomial.X (variableIndex i k)) = _
  rw [complexAmbientCoordinateDerivation_X,
    complexAmbientCoordinateDerivation_X]

theorem complexAmbientRotation_commutator_same_right
    {r n : ℕ} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ⁅complexAmbientRotation (r := r) a t,
      complexAmbientRotation (r := r) b t⁆ =
      complexAmbientRotation (r := r) b a := by
  classical
  have hcoordinate (i : Fin (r + 1)) (k : Fin n) :
      ⁅complexAmbientRotation (r := r) a t,
        complexAmbientRotation (r := r) b t⁆
          (MvPolynomial.X (variableIndex i k)) =
        complexAmbientRotation (r := r) b a
          (MvPolynomial.X (variableIndex i k)) := by
    simp only [Derivation.commutator_apply, complexAmbientRotation_X]
    split_ifs <;> simp_all [complexAmbientRotation_X, eq_comm]
  apply MvPolynomial.derivation_ext
  intro x
  let i := ((finProdFinEquiv (m := r + 1) (n := n)).symm x).1
  let k := ((finProdFinEquiv (m := r + 1) (n := n)).symm x).2
  have hx : variableIndex i k = x :=
    (finProdFinEquiv (m := r + 1) (n := n)).apply_symm_apply x
  simpa only [hx] using hcoordinate i k

theorem ambientShortPositiveRoot_negative_commutator
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ⁅ambientShortPositiveRoot hn p t,
      ambientShortNegativeRoot hn p t⁆ =
      ambientCartan hn p := by
  have heo : evenCoordinate hn p ≠ oddCoordinate hn p :=
    evenCoordinate_ne_oddCoordinate hn p p
  have het : evenCoordinate hn p ≠ t := by
    intro h
    have hx := congrArg Fin.val h
    simp only [evenCoordinate_val] at hx
    have hp := p.isLt
    omega
  have hot : oddCoordinate hn p ≠ t := by
    intro h
    have hx := congrArg Fin.val h
    simp only [oddCoordinate_val] at hx
    have hp := p.isLt
    omega
  rw [ambientShortPositiveRoot_eq_complexRotations,
    ambientShortNegativeRoot, ambientCartan_eq_twice_I_complexRotation]
  calc
    ⁅complexAmbientRotation (r := r) (evenCoordinate hn p) t +
        Complex.I • complexAmbientRotation (r := r) (oddCoordinate hn p) t,
      -complexAmbientRotation (r := r) (evenCoordinate hn p) t +
        Complex.I • complexAmbientRotation (r := r) (oddCoordinate hn p) t⁆ =
        ((2 : ℂ) * Complex.I) •
          ⁅complexAmbientRotation (r := r) (evenCoordinate hn p) t,
            complexAmbientRotation (r := r) (oddCoordinate hn p) t⁆ := by
      apply Derivation.ext
      intro f
      simp only [Derivation.commutator_apply, Derivation.add_apply,
        Derivation.neg_apply, Derivation.smul_apply,
        map_add, map_neg, Derivation.map_smul]
      module
    _ = _ := by
      rw [complexAmbientRotation_commutator_same_right
        (evenCoordinate hn p) (oddCoordinate hn p) t heo het hot]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankDominantHighestLinePreservation
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAllRankShortNegativeRootNilpotence
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem ambientShortPositiveRoot_youngComplexPair
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (u v : HarmonicYoungSpace (n := n) lam) :
    ambientShortPositiveRoot hn p t (youngComplexPair lam u v) =
      youngComplexPair lam
        (youngAmbientRotation lam (evenCoordinate hn p) t u -
          youngAmbientRotation lam (oddCoordinate hn p) t v)
        (youngAmbientRotation lam (evenCoordinate hn p) t v +
          youngAmbientRotation lam (oddCoordinate hn p) t u) := by
  rw [ambientShortPositiveRoot_eq_complexRotations]
  change
    complexAmbientRotation (r := r) (evenCoordinate hn p) t
        (youngComplexPair lam u v) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn p) t (youngComplexPair lam u v) = _
  rw [complexAmbientRotation_youngComplexPair,
    complexAmbientRotation_youngComplexPair,
    complex_smul_youngComplexPair]
  simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul,
    zero_sub, zero_add]
  rw [← youngComplexPair_add]
  simp [sub_eq_add_neg]

theorem ambientShortNegativeRoot_youngComplexPair
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (u v : HarmonicYoungSpace (n := n) lam) :
    ambientShortNegativeRoot hn p t (youngComplexPair lam u v) =
      youngComplexPair lam
        (-youngAmbientRotation lam (evenCoordinate hn p) t u -
          youngAmbientRotation lam (oddCoordinate hn p) t v)
        (-youngAmbientRotation lam (evenCoordinate hn p) t v +
          youngAmbientRotation lam (oddCoordinate hn p) t u) := by
  unfold ambientShortNegativeRoot
  change
    -complexAmbientRotation (r := r) (evenCoordinate hn p) t
        (youngComplexPair lam u v) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn p) t (youngComplexPair lam u v) = _
  rw [complexAmbientRotation_youngComplexPair,
    complexAmbientRotation_youngComplexPair]
  rw [← neg_one_smul ℂ]
  rw [complex_smul_youngComplexPair,
    complex_smul_youngComplexPair]
  simp only [Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, neg_zero, zero_smul, one_smul,
    neg_smul, sub_zero, zero_add, zero_sub]
  rw [← youngComplexPair_add]
  simp [sub_eq_add_neg]

theorem shortRootYoungPair_inner_adjoint
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (u v x y : HarmonicYoungSpace (n := n) lam) :
    ⟪youngAmbientRotation lam (evenCoordinate hn p) t u -
          youngAmbientRotation lam (oddCoordinate hn p) t v, x⟫_ℝ +
      ⟪youngAmbientRotation lam (evenCoordinate hn p) t v +
          youngAmbientRotation lam (oddCoordinate hn p) t u, y⟫_ℝ =
      ⟪u, -youngAmbientRotation lam (evenCoordinate hn p) t x -
          youngAmbientRotation lam (oddCoordinate hn p) t y⟫_ℝ +
        ⟪v, -youngAmbientRotation lam (evenCoordinate hn p) t y +
          youngAmbientRotation lam (oddCoordinate hn p) t x⟫_ℝ := by
  have hsubL (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a - b, c⟫_ℝ = ⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.fischer_polynomialInner_sub_left
      ((r + 1) * n) a b c
  have haddL (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a + b, c⟫_ℝ = ⟪a, c⟫_ℝ + ⟪b, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.Fischer.polynomialInner_add_left
      ((r + 1) * n) a b c
  have hsubR (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a, b - c⟫_ℝ = ⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact MetricCodes.Spherical.AssociatedOverlap.polynomialInner_sub_right
      ((r + 1) * n) a b c
  have haddR (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a, b + c⟫_ℝ = ⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.Fischer.polynomialInner_add_right
      ((r + 1) * n) a b c
  have hnegR (a b : HarmonicYoungSpace (n := n) lam) :
      ⟪a, -b⟫_ℝ = -⟪a, b⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    simpa using SpherePacking.Fischer.polynomialInner_smul_right
      ((r + 1) * n) (-1 : ℝ) a b
  rw [hsubL, haddL, hsubR, haddR, hnegR, hnegR,
    youngAmbientRotation_inner, youngAmbientRotation_inner,
    youngAmbientRotation_inner, youngAmbientRotation_inner]
  ring

theorem shortRootHighest_signedWeight_nonnegative
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hfzero : f ≠ 0)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val)
    (hroot : ambientShortPositiveRoot hn p t f = 0)
    (mu : ℤ)
    (hcartan : ambientCartan hn p f =
      ((2 : ℂ) * (mu : ℂ)) • f) :
    0 ≤ mu := by
  have hparts := realPart_imaginaryPart_mem_of_mem_polynomialComplexSpan
    (harmonicYoungSubmodule lam) f hf
  let u : HarmonicYoungSpace (n := n) lam :=
    ⟨polynomialRealPart f, hparts.1⟩
  let v : HarmonicYoungSpace (n := n) lam :=
    ⟨polynomialImaginaryPart f, hparts.2⟩
  have hfPair : f = youngComplexPair lam u v := by
    apply complexPolynomial_eq_of_real_imaginary
    · exact (polynomialRealPart_youngComplexPair lam u v).symm
    · exact (polynomialImaginaryPart_youngComplexPair lam u v).symm
  let x := -youngAmbientRotation lam (evenCoordinate hn p) t u -
    youngAmbientRotation lam (oddCoordinate hn p) t v
  let y := -youngAmbientRotation lam (evenCoordinate hn p) t v +
    youngAmbientRotation lam (oddCoordinate hn p) t u
  have hcomm := congrArg (fun D => D f)
    (ambientShortPositiveRoot_negative_commutator hn p t ht)
  simp only [Derivation.commutator_apply] at hcomm
  rw [hroot, map_zero, sub_zero, hcartan] at hcomm
  rw [hfPair, ambientShortNegativeRoot_youngComplexPair,
    ambientShortPositiveRoot_youngComplexPair] at hcomm
  change
    youngComplexPair lam
      (youngAmbientRotation lam (evenCoordinate hn p) t x -
        youngAmbientRotation lam (oddCoordinate hn p) t y)
      (youngAmbientRotation lam (evenCoordinate hn p) t y +
        youngAmbientRotation lam (oddCoordinate hn p) t x) =
      ((2 : ℂ) * (mu : ℂ)) • youngComplexPair lam u v at hcomm
  have hreal := congrArg polynomialRealPart hcomm
  have himag := congrArg polynomialImaginaryPart hcomm
  rw [polynomialRealPart_youngComplexPair,
    polynomialRealPart_complex_smul,
    polynomialRealPart_youngComplexPair,
    polynomialImaginaryPart_youngComplexPair] at hreal
  rw [polynomialImaginaryPart_youngComplexPair,
    polynomialImaginaryPart_complex_smul,
    polynomialImaginaryPart_youngComplexPair,
    polynomialRealPart_youngComplexPair] at himag
  have hrealVec :
      youngAmbientRotation lam (evenCoordinate hn p) t x -
        youngAmbientRotation lam (oddCoordinate hn p) t y =
        (2 * (mu : ℝ)) • u := by
    apply Subtype.ext
    simpa [u, Complex.mul_re] using hreal
  have himagVec :
      youngAmbientRotation lam (evenCoordinate hn p) t y +
        youngAmbientRotation lam (oddCoordinate hn p) t x =
        (2 * (mu : ℝ)) • v := by
    apply Subtype.ext
    simpa [v, Complex.mul_im] using himag
  have hadj := shortRootYoungPair_inner_adjoint hn lam p t x y u v
  change
    ⟪youngAmbientRotation lam (evenCoordinate hn p) t x -
        youngAmbientRotation lam (oddCoordinate hn p) t y, u⟫_ℝ +
      ⟪youngAmbientRotation lam (evenCoordinate hn p) t y +
        youngAmbientRotation lam (oddCoordinate hn p) t x, v⟫_ℝ =
      ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ at hadj
  have hsmulL (a b : HarmonicYoungSpace (n := n) lam) (c : ℝ) :
      ⟪c • a, b⟫_ℝ = c * ⟪a, b⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.Fischer.polynomialInner_smul_left
      ((r + 1) * n) c a b
  rw [hrealVec, himagVec, hsmulL, hsmulL] at hadj
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_cases hu : u = 0
    · right
      intro hv
      apply hfzero
      rw [hfPair]
      exact (youngComplexPair_eq_zero_iff lam u v).mpr ⟨hu, hv⟩
    · exact Or.inl hu
  have hnormpos : 0 < ⟪u, u⟫_ℝ + ⟪v, v⟫_ℝ := by
    rcases hnonzero with hu | hv
    · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu)
        (real_inner_self_nonneg : 0 ≤ ⟪v, v⟫_ℝ)
    · exact add_pos_of_nonneg_of_pos
        (real_inner_self_nonneg : 0 ≤ ⟪u, u⟫_ℝ)
        (real_inner_self_pos.mpr hv)
  have hnormnonneg : 0 ≤ ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ :=
    add_nonneg
      (real_inner_self_nonneg : 0 ≤ ⟪x, x⟫_ℝ)
      (real_inner_self_nonneg : 0 ≤ ⟪y, y⟫_ℝ)
  have hmureal : (0 : ℝ) ≤ (mu : ℝ) := by
    nlinarith
  exact_mod_cast hmureal

theorem positiveRootHighest_signedWeight_nonnegative
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstrict : 2 * (r + 1) < n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hfzero : f ≠ 0)
    (mu : Fin (r + 1) → ℤ)
    (hroot : ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn alpha f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan hn p f = ((2 : ℂ) * (mu p : ℂ)) • f)
    (p : Fin (r + 1)) :
    0 ≤ mu p := by
  let t : Fin n := ⟨2 * (r + 1), hstrict⟩
  have ht : 2 * (r + 1) ≤ t.val := le_rfl
  exact shortRootHighest_signedWeight_nonnegative hn lam hf hfzero p t ht
    (hroot (.short p t ht)) (mu p) (hcartan p)

theorem positiveRootHighest_exists_naturalCartanEigenvalues
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstrict : 2 * (r + 1) < n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (mu : Fin (r + 1) → ℤ)
    (hroot : ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn alpha f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan hn p f = ((2 : ℂ) * (mu p : ℂ)) • f) :
    ∃ nu : Fin (r + 1) → ℕ,
      ∀ p : Fin (r + 1),
        ambientCartan hn p f = ((2 * nu p : ℕ) : ℂ) • f := by
  by_cases hfzero : f = 0
  · refine ⟨fun _ => 0, ?_⟩
    intro p
    simp [hfzero]
  · have hnonneg (p : Fin (r + 1)) : 0 ≤ mu p :=
      positiveRootHighest_signedWeight_nonnegative hn hstrict lam hf hfzero
        mu hroot hcartan p
    refine ⟨fun p => (mu p).toNat, ?_⟩
    intro p
    rw [hcartan p]
    have hp : ((mu p).toNat : ℤ) = mu p :=
      Int.toNat_of_nonneg (hnonneg p)
    have hcast : ((mu p : ℤ) : ℂ) = (((mu p).toNat : ℕ) : ℂ) := by
      exact_mod_cast hp.symm
    simp [hcast]

end

end HigherYoungAllRankHighestShortRootWeightNonnegative

noncomputable section

set_option autoImplicit false

namespace HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence

def ambientSignedVariableWeight {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (v : Fin ((r + 1) * n)) : Fin (r + 1) → ℤ :=
  let t := ((finProdFinEquiv (m := r + 1) (n := n)).symm v).2
  if ht : t.val < 2 * (r + 1) then
    if t.val % 2 = 0 then
      Pi.single (ambientPairIndex h t ht) (1 : ℤ)
    else
      Pi.single (ambientPairIndex h t ht) (-1 : ℤ)
  else 0

@[simp] theorem ambientSignedVariableWeight_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    ambientSignedVariableWeight h
      (variableIndex a (evenCoordinate h p)) =
      Pi.single p (1 : ℤ) := by
  have hcut : (evenCoordinate h p).val < 2 * (r + 1) := by
    simp [evenCoordinate]
    have hp := p.isLt
    omega
  simp only [ambientSignedVariableWeight, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [evenCoordinate_val, ambientPairIndex_even]

@[simp] theorem ambientSignedVariableWeight_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    ambientSignedVariableWeight h
      (variableIndex a (oddCoordinate h p)) =
      Pi.single p (-1 : ℤ) := by
  have hcut : (oddCoordinate h p).val < 2 * (r + 1) := by
    simp [oddCoordinate]
    have hp := p.isLt
    omega
  simp only [ambientSignedVariableWeight, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [oddCoordinate_val, ambientPairIndex_odd]

@[simp] theorem ambientSignedVariableWeight_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientSignedVariableWeight h (variableIndex a t) = 0 := by
  simp [ambientSignedVariableWeight, variableIndex, not_lt_of_ge ht]

def ambientSignedWeightComponent {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  isotropicCoordinateEquiv h
    (MvPolynomial.weightedHomogeneousComponent
      (ambientSignedVariableWeight h) mu
      ((isotropicCoordinateEquiv h).symm f))

@[simp] theorem coeff_isotropicInverse_ambientSignedWeightComponent
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    (((isotropicCoordinateEquiv h).symm
      (ambientSignedWeightComponent h mu f))).coeff d =
      if Finsupp.weight (ambientSignedVariableWeight h) d = mu
      then (((isotropicCoordinateEquiv h).symm f)).coeff d
      else 0 := by
  classical
  simp [ambientSignedWeightComponent,
    MvPolynomial.coeff_weightedHomogeneousComponent]

end HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection

namespace HigherYoungArbitraryRankAmbientSignedWeightGeneratorCartan

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues

theorem ambientCartan_isotropicCoordinateGenerator
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p : Fin (r + 1)) (v : Fin ((r + 1) * n)) :
    ambientCartan h p (isotropicCoordinateGenerator h v) =
      ((2 : ℂ) * ((ambientSignedVariableWeight h v p : ℤ) : ℂ)) •
        isotropicCoordinateGenerator h v := by
  classical
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change
    ambientCartan h p (isotropicCoordinateGenerator h (variableIndex a t)) =
      ((2 : ℂ) *
        ((ambientSignedVariableWeight h (variableIndex a t) p : ℤ) : ℂ)) •
        isotropicCoordinateGenerator h (variableIndex a t)
  by_cases ht : t.val < 2 * (r + 1)
  · by_cases he : t.val % 2 = 0
    · have hgen :
          isotropicCoordinateGenerator h (variableIndex a t) =
            isotropicVariable h a (ambientPairIndex h t ht) := by
        simp [isotropicCoordinateGenerator, variableIndex, ht, he]
      have hweight :
          ambientSignedVariableWeight h (variableIndex a t) =
            Pi.single (ambientPairIndex h t ht) (1 : ℤ) := by
        simp [ambientSignedVariableWeight, variableIndex, ht, he]
      rw [hgen, hweight, ambientCartan_isotropicVariable]
      by_cases hpq : p = ambientPairIndex h t ht
      · subst p
        simp [Pi.single_apply]
      · simp [hpq, Pi.single_apply]
    · have hgen :
          isotropicCoordinateGenerator h (variableIndex a t) =
            conjugateIsotropicVariable h a (ambientPairIndex h t ht) := by
        simp [isotropicCoordinateGenerator, variableIndex, ht, he]
      have hweight :
          ambientSignedVariableWeight h (variableIndex a t) =
            Pi.single (ambientPairIndex h t ht) (-1 : ℤ) := by
        simp [ambientSignedVariableWeight, variableIndex, ht, he]
      rw [hgen, hweight, ambientCartan_conjugateIsotropicVariable]
      by_cases hpq : p = ambientPairIndex h t ht
      · subst p
        simp [Pi.single_apply]
      · simp [hpq, Pi.single_apply]
  · have htu : 2 * (r + 1) ≤ t.val := Nat.le_of_not_gt ht
    rw [isotropicCoordinateGenerator_unused h a t htu,
      ambientSignedVariableWeight_unused h a t htu,
      ambientCartan_X_unused h p a t htu]
    simp

end HigherYoungArbitraryRankAmbientSignedWeightGeneratorCartan

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators

namespace HigherYoungArbitraryRankSignedDiagonalDerivation

open MetricCodes.Spherical.HigherYoungMaximalCartanNullSubstitutionRange

def signedDiagonalDerivation {ι : Type*} {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) :
    Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
  MvPolynomial.mkDerivation ℂ
    (fun i => ((2 : ℂ) * ((w i p : ℤ) : ℂ)) • MvPolynomial.X i)

@[simp] theorem signedDiagonalDerivation_X {ι : Type*} {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) (i : ι) :
    signedDiagonalDerivation w p (MvPolynomial.X i) =
      ((2 : ℂ) * ((w i p : ℤ) : ℂ)) • MvPolynomial.X i := by
  simp [signedDiagonalDerivation]

theorem signedDiagonalDerivation_eq_sum
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) :
    signedDiagonalDerivation w p =
      ∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
        ((MvPolynomial.X i : MvPolynomial ι ℂ) •
          (MvPolynomial.pderiv i :
            Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))) := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  rw [signedDiagonalDerivation_X]
  change _ = (Derivation.coeFnAddMonoidHom
    (∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
      ((MvPolynomial.X i : MvPolynomial ι ℂ) •
        (MvPolynomial.pderiv i :
          Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)))))
      (MvPolynomial.X j)
  rw [map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply,Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, smul_eq_mul]

theorem signedDiagonalDerivation_apply
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m)
    (q : MvPolynomial ι ℂ) :
    signedDiagonalDerivation w p q =
      ∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
        (MvPolynomial.X i * MvPolynomial.pderiv i q) := by
  rw [signedDiagonalDerivation_eq_sum]
  change (Derivation.coeFnAddMonoidHom
    (∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
      ((MvPolynomial.X i : MvPolynomial ι ℂ) •
        (MvPolynomial.pderiv i :
          Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))))) q = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Derivation.coeFnAddMonoidHom_apply,Derivation.smul_apply, smul_eq_mul]

theorem signedWeight_apply
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (d : ι →₀ ℕ) (p : Fin m) :
    Finsupp.weight w d p =
      ∑ i : ι, (d i : ℤ) * w i p := by
  classical
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype d (fun i a => a • w i)
      (by intro i; simp)]
  simp [nsmul_eq_mul]

theorem coeff_signedDiagonalDerivation
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m)
    (q : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (signedDiagonalDerivation w p q).coeff d =
      ((2 : ℂ) * ((Finsupp.weight w d p : ℤ) : ℂ)) * q.coeff d := by
  rw [signedDiagonalDerivation_apply]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    coeff_X_mul_pderiv, smul_eq_mul]
  rw [signedWeight_apply]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem signedDiagonal_weightedHomogeneousComponent
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) (mu : Fin m → ℤ)
    (q : MvPolynomial ι ℂ) :
    signedDiagonalDerivation w p
        (MvPolynomial.weightedHomogeneousComponent w mu q) =
      ((2 : ℂ) * ((mu p : ℤ) : ℂ)) •
        MvPolynomial.weightedHomogeneousComponent w mu q := by
  classical
  ext d
  rw [coeff_signedDiagonalDerivation, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hd : Finsupp.weight w d = mu
  · have hdp : Finsupp.weight w d p = mu p := congrFun hd p
    simp [hd, hdp, smul_eq_mul]
  · simp [hd]

end HigherYoungArbitraryRankSignedDiagonalDerivation

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankActualSignedWeightCartanEigen

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungArbitraryRankAmbientSignedWeightGeneratorCartan
open MetricCodes.Spherical.HigherYoungArbitraryRankSignedDiagonalDerivation

theorem conjugatedAmbientCartan_eq_signedDiagonal
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) :
    conjugatedPolynomialDerivation (isotropicCoordinateEquiv h)
        (ambientCartan h p) =
      signedDiagonalDerivation (ambientSignedVariableWeight h) p := by
  apply MvPolynomial.derivation_ext
  intro v
  rw [conjugatedPolynomialDerivation_X, isotropicCoordinateEquiv_X,
    ambientCartan_isotropicCoordinateGenerator, map_smul,
    ← isotropicCoordinateEquiv_X, AlgEquiv.symm_apply_apply,
    signedDiagonalDerivation_X]

theorem ambientCartan_ambientSignedWeightComponent
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (p : Fin (r + 1)) :
    ambientCartan h p (ambientSignedWeightComponent h mu f) =
      ((2 : ℂ) * (mu p : ℂ)) • ambientSignedWeightComponent h mu f := by
  unfold ambientSignedWeightComponent
  rw [← conjugatedPolynomialDerivation_intertwine,
    conjugatedAmbientCartan_eq_signedDiagonal,
    signedDiagonal_weightedHomogeneousComponent, map_smul]

end HigherYoungAllRankActualSignedWeightCartanEigen

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightYoungPreservation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition

theorem youngComplexPolynomialSpan_top_eq_full
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    youngComplexPolynomialSpan lam
        (⊤ : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) =
      fullYoungComplexPolynomialSpan lam := by
  simp [youngComplexPolynomialSpan, fullYoungComplexPolynomialSpan,
    youngRealPolynomialImage, Submodule.map_top, Submodule.range_subtype]

theorem ambientCartan_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ fullYoungComplexPolynomialSpan lam) :
    ambientCartan h p f ∈ fullYoungComplexPolynomialSpan lam := by
  rw [← youngComplexPolynomialSpan_top_eq_full] at hf ⊢
  exact ambientCartan_youngComplexPolynomialSpan_mem h lam ⊤
    (fun _ _ _ => Submodule.mem_top) p f hf

def ambientSignedWeightSupport {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    Finset (Fin (r + 1) → ℤ) :=
  (((isotropicCoordinateEquiv h).symm f).support).image
    (Finsupp.weight (ambientSignedVariableWeight h))

theorem ambientSignedWeightComponent_eq_zero_of_not_mem_support
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hmu : mu ∉ ambientSignedWeightSupport h f) :
    ambientSignedWeightComponent h mu f = 0 := by
  classical
  rw [ambientSignedWeightComponent,
    MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem]
  · exact map_zero _
  · simpa [ambientSignedWeightSupport] using hmu

theorem sum_ambientSignedWeightComponent
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ∑ mu ∈ ambientSignedWeightSupport h f,
      ambientSignedWeightComponent h mu f = f := by
  classical
  apply (isotropicCoordinateEquiv h).symm.injective
  apply MvPolynomial.ext
  intro d
  simp only [map_sum, MvPolynomial.coeff_sum,
    coeff_isotropicInverse_ambientSignedWeightComponent]
  by_cases hd : (((isotropicCoordinateEquiv h).symm f)).coeff d = 0
  · simp [hd]
  · have hweight : Finsupp.weight (ambientSignedVariableWeight h) d ∈
        ambientSignedWeightSupport h f := by
      exact Finset.mem_image.mpr
        ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩
    simpa [hweight] using
      (Finset.sum_ite_eq' (ambientSignedWeightSupport h f)
        (Finsupp.weight (ambientSignedVariableWeight h) d)
        (fun _ => (((isotropicCoordinateEquiv h).symm f)).coeff d))

end HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightYoungPreservation

namespace HigherYoungFiniteJointWeightProjectorInvariant

theorem jointEigenComponent_mem_of_invariant_sum
    {K V α ι : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    (T : ι → V →ₗ[K] V)
    (W : Submodule K V)
    (hW : ∀ (i : ι) (x : V), x ∈ W → T i x ∈ W)
    (S : Finset α) (v : α → V) (eigen : α → ι → K)
    (heigen : ∀ a ∈ S, ∀ i : ι, T i (v a) = eigen a i • v a)
    (hseparated : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ i : ι, eigen a i ≠ eigen b i)
    (hsum : (∑ a ∈ S, v a) ∈ W)
    (a : α) (ha : a ∈ S) :
    v a ∈ W := by
  classical
  have hmain : ∀ (k : ℕ) (U : Finset α) (u : α → V),
      U.card = k →
      (∀ c ∈ U, ∀ i : ι, T i (u c) = eigen c i • u c) →
      (∀ c ∈ U, ∀ d ∈ U, c ≠ d →
        ∃ i : ι, eigen c i ≠ eigen d i) →
      (∑ c ∈ U, u c) ∈ W →
      ∀ c ∈ U, u c ∈ W := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro U u hcard hueigen huseparated husum c hc
      by_cases hempty : U.erase c = ∅
      · have hsingleton : U = {c} := by
          rcases (Finset.erase_eq_empty_iff U c).mp hempty with hz | hz
          · simp [hz] at hc
          · exact hz
        simpa [hsingleton] using husum
      · obtain ⟨d, hdErase⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hdc : d ≠ c := (Finset.mem_erase.mp hdErase).1
        have hd : d ∈ U := (Finset.mem_erase.mp hdErase).2
        obtain ⟨i, hi⟩ := huseparated c hc d hd (Ne.symm hdc)
        let u' : α → V :=
          fun b => (eigen b i - eigen d i) • u b
        have hfiltered :
            T i (∑ b ∈ U, u b) -
              eigen d i • (∑ b ∈ U, u b) ∈ W :=
          W.sub_mem (hW i _ husum) (W.smul_mem _ husum)
        have hrewrite :
            T i (∑ b ∈ U, u b) -
                eigen d i • (∑ b ∈ U, u b) =
              ∑ b ∈ U.erase d, u' b := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          calc
            (∑ b ∈ U, (T i (u b) - eigen d i • u b)) =
                ∑ b ∈ U, u' b := by
                  apply Finset.sum_congr rfl
                  intro b hb
                  rw [hueigen b hb i]
                  exact (sub_smul (eigen b i) (eigen d i) (u b)).symm
            _ = ∑ b ∈ U.erase d, u' b := by
                  rw [← Finset.sum_erase_add U u' hd]
                  simp [u']
        have hsum' : (∑ b ∈ U.erase d, u' b) ∈ W :=
          hrewrite ▸ hfiltered
        have heigen' : ∀ b ∈ U.erase d, ∀ j : ι,
            T j (u' b) = eigen b j • u' b := by
          intro b hb j
          dsimp [u']
          rw [map_smul, hueigen b (Finset.mem_of_mem_erase hb) j]
          simp [smul_smul, mul_comm]
        have hseparated' : ∀ b ∈ U.erase d, ∀ e ∈ U.erase d,
            b ≠ e → ∃ j : ι, eigen b j ≠ eigen e j := by
          intro b hb e he hbe
          exact huseparated b (Finset.mem_of_mem_erase hb)
            e (Finset.mem_of_mem_erase he) hbe
        have hcard' : (U.erase d).card < k := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hd
        have hc' : c ∈ U.erase d :=
          Finset.mem_erase.mpr ⟨Ne.symm hdc, hc⟩
        have hcomponent : u' c ∈ W :=
          ih _ hcard' (U.erase d) u' rfl heigen' hseparated'
            hsum' c hc'
        have hscalar : eigen c i - eigen d i ≠ 0 :=
          sub_ne_zero.mpr hi
        have hrescaled := W.smul_mem (eigen c i - eigen d i)⁻¹ hcomponent
        simpa [u', smul_smul, hscalar] using hrescaled
  exact hmain S.card S v rfl heigen hseparated hsum a ha

end HigherYoungFiniteJointWeightProjectorInvariant

namespace HigherYoungAllRankActualSignedWeightYoungPreservation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightYoungPreservation
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungFiniteJointWeightProjectorInvariant
open MetricCodes.Spherical.HigherYoungAllRankActualSignedWeightCartanEigen

theorem ambientSignedWeightComponent_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ fullYoungComplexPolynomialSpan lam) :
    ambientSignedWeightComponent h mu f ∈
      fullYoungComplexPolynomialSpan lam := by
  classical
  by_cases hmu : mu ∈ ambientSignedWeightSupport h f
  · apply jointEigenComponent_mem_of_invariant_sum
      (fun p : Fin (r + 1) => (ambientCartan h p).toLinearMap)
      (fullYoungComplexPolynomialSpan lam)
      (fun p g hg => ambientCartan_mem_fullYoungComplexPolynomialSpan
        h lam p g hg)
      (ambientSignedWeightSupport h f)
      (fun nu => ambientSignedWeightComponent h nu f)
      (fun nu p => (2 : ℂ) * ((nu p : ℤ) : ℂ))
      (fun nu _ p => ambientCartan_ambientSignedWeightComponent h nu f p)
      (by
        intro a _ b _ hab
        have hdiff : ∃ p : Fin (r + 1), a p ≠ b p := by
          by_contra hnone
          push Not at hnone
          exact hab (funext hnone)
        obtain ⟨p, hp⟩ := hdiff
        refine ⟨p, ?_⟩
        intro heq
        apply hp
        have hcast : (a p : ℂ) = (b p : ℂ) := by
          exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) heq
        exact_mod_cast hcast)
      (by rw [sum_ambientSignedWeightComponent h f]; exact hf)
      mu hmu
  · rw [ambientSignedWeightComponent_eq_zero_of_not_mem_support h mu f hmu]
    exact (fullYoungComplexPolynomialSpan lam).zero_mem

end HigherYoungAllRankActualSignedWeightYoungPreservation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators

namespace HigherYoungArbitraryRankAmbientSignedWeightRootShift

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel

theorem derivation_isWeightedHomogeneous_of_variable_shift
    {σ M : Type*} [AddCommGroup M]
    (w : σ → M) (delta : M)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ i : σ,
      (D (MvPolynomial.X i)).IsWeightedHomogeneous w (w i + delta))
    {mu : M} {p : MvPolynomial σ ℂ}
    (hp : p.IsWeightedHomogeneous w mu) :
    (D p).IsWeightedHomogeneous w (mu + delta) := by
  classical
  have hrepr : D = MvPolynomial.mkDerivation ℂ
      (fun i : σ => D (MvPolynomial.X i)) := by
    apply MvPolynomial.derivation_ext
    intro i
    simp
  change D p ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)
  rw [p.as_sum, map_sum]
  apply (MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)).sum_mem
  intro d hd
  rw [hrepr, MvPolynomial.mkDerivation_monomial]
  apply (MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)).smul_mem
  apply (MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)).sum_mem
  intro i hi
  have hi0 : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hdweight : Finsupp.weight w d = mu :=
    hp (MvPolynomial.mem_support_iff.mp hd)
  have hshift :
      Finsupp.weight w (d - Finsupp.single i 1) + (w i + delta) =
        mu + delta := by
    rw [← add_assoc, Finsupp.weight_sub_single_add hi0, hdweight]
  have hmono := MvPolynomial.isWeightedHomogeneous_monomial w
    (d - Finsupp.single i 1) (d i : ℂ) rfl
  have hproduct := hmono.mul (hD i)
  rw [hshift] at hproduct
  simpa [smul_eq_mul] using hproduct

theorem derivation_weightedHomogeneousComponent_shift
    {σ M : Type*} [AddCommGroup M]
    (w : σ → M) (delta : M)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ i : σ,
      (D (MvPolynomial.X i)).IsWeightedHomogeneous w (w i + delta))
    (mu : M) (p : MvPolynomial σ ℂ) :
    D (MvPolynomial.weightedHomogeneousComponent w mu p) =
      MvPolynomial.weightedHomogeneousComponent w (mu + delta) (D p) := by
  classical
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hmono := MvPolynomial.isWeightedHomogeneous_monomial w
    d (p.coeff d) rfl
  have hDmono := derivation_isWeightedHomogeneous_of_variable_shift
    w delta D hD hmono
  rw [MvPolynomial.weightedHomogeneousComponent_of_mem hmono,
    MvPolynomial.weightedHomogeneousComponent_of_mem hDmono]
  by_cases heq : mu = Finsupp.weight w d
  · simp [heq]
  · have hshift : mu + delta ≠ Finsupp.weight w d + delta := by
      intro h
      exact heq (add_right_cancel h)
    simp [heq, hshift]

def orthogonalPositiveRootSignedCharge
    {r n : ℕ} (alpha : OrthogonalPositiveRoot r n) : Fin (r + 1) → ℤ :=
  match alpha with
  | .difference p q _ => Pi.single p 1 - Pi.single q 1
  | .sum p q _ => Pi.single p 1 + Pi.single q 1
  | .short p _ _ => Pi.single p 1

theorem smul_X_isWeightedHomogeneous
    {σ M : Type*} [AddCommGroup M]
    (w : σ → M) (i : σ) (c : ℂ) :
    (c • MvPolynomial.X i : MvPolynomial σ ℂ).IsWeightedHomogeneous
      w (w i) :=
  (MvPolynomial.weightedHomogeneousSubmodule ℂ w (w i)).smul_mem c
    (MvPolynomial.isWeightedHomogeneous_X ℂ w i)

theorem isotropicOrthogonalPositiveRoot_X_even_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (a j : Fin (r + 1)) :
    (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a (evenCoordinate h j)))).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h
          (variableIndex a (evenCoordinate h j)) +
            orthogonalPositiveRootSignedCharge alpha) := by
  cases alpha with
  | difference p q hpq =>
      rw [conjugatedDifferenceRoot_X_even h p q hpq a j]
      split_ifs with hq
      · subst j
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h)
          (variableIndex a (evenCoordinate h p)) (2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (evenCoordinate h q)) +
              orthogonalPositiveRootSignedCharge
                (.difference p q hpq : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h
                (variableIndex a (evenCoordinate h p)) := by
          simp only [ambientSignedVariableWeight_even,
            orthogonalPositiveRootSignedCharge]
          abel
        rw [hweight]
        exact hx
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | sum p q hpq =>
      rw [conjugatedSumRoot_X_even h p q hpq a j]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | short p t ht =>
      rw [conjugatedShortRoot_X_even h p t ht a j]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _

theorem isotropicOrthogonalPositiveRoot_X_odd_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (a j : Fin (r + 1)) :
    (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a (oddCoordinate h j)))).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h
          (variableIndex a (oddCoordinate h j)) +
            orthogonalPositiveRootSignedCharge alpha) := by
  cases alpha with
  | difference p q hpq =>
      rw [conjugatedDifferenceRoot_X_odd h p q hpq a j]
      split_ifs with hp
      · subst j
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h)
          (variableIndex a (oddCoordinate h q)) (-2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h p)) +
              orthogonalPositiveRootSignedCharge
                (.difference p q hpq : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h q)) := by
          simp only [ambientSignedVariableWeight_odd,
            orthogonalPositiveRootSignedCharge, Pi.single_neg]
          abel
        rw [hweight]
        exact hx
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | sum p q hpq =>
      rw [conjugatedSumRoot_X_odd h p q hpq a j]
      by_cases hq : q = j
      · subst j
        have hp : p ≠ q := ne_of_lt hpq
        simp only [↓reduceIte, hp, ite_false, sub_zero]
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h)
          (variableIndex a (evenCoordinate h p)) (2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h q)) +
              orthogonalPositiveRootSignedCharge
                (.sum p q hpq : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h
                (variableIndex a (evenCoordinate h p)) := by
          simp only [ambientSignedVariableWeight_even,
            ambientSignedVariableWeight_odd,
            orthogonalPositiveRootSignedCharge, Pi.single_neg]
          abel
        rw [hweight]
        exact hx
      · by_cases hp : p = j
        · subst j
          simp only [hq, ite_false, ↓reduceIte, zero_sub]
          have hx := smul_X_isWeightedHomogeneous
            (ambientSignedVariableWeight h)
            (variableIndex a (evenCoordinate h q)) (-2 : ℂ)
          have hneg :
              -((2 : ℂ) •
                (MvPolynomial.X (variableIndex a (evenCoordinate h q)) :
                  MvPolynomial (Fin ((r + 1) * n)) ℂ)) =
              (-2 : ℂ) •
                (MvPolynomial.X (variableIndex a (evenCoordinate h q)) :
                  MvPolynomial (Fin ((r + 1) * n)) ℂ) := by
            module
          have hweight :
              ambientSignedVariableWeight h
                  (variableIndex a (oddCoordinate h p)) +
                orthogonalPositiveRootSignedCharge
                  (.sum p q hpq : OrthogonalPositiveRoot r n) =
                ambientSignedVariableWeight h
                  (variableIndex a (evenCoordinate h q)) := by
            simp only [ambientSignedVariableWeight_even,
              ambientSignedVariableWeight_odd,
              orthogonalPositiveRootSignedCharge, Pi.single_neg]
            abel
          rw [hneg, hweight]
          exact hx
        · simp only [hq, hp, ite_false, sub_zero]
          exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | short p t ht =>
      rw [conjugatedShortRoot_X_odd h p t ht a j]
      split_ifs with hp
      · subst j
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h) (variableIndex a t) (-2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h p)) +
              orthogonalPositiveRootSignedCharge
                (.short p t ht : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h (variableIndex a t) := by
          simp only [ambientSignedVariableWeight_odd,
            ambientSignedVariableWeight_unused h a t ht,
            orthogonalPositiveRootSignedCharge, Pi.single_neg]
          abel
        rw [hweight]
        exact hx
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _

theorem isotropicOrthogonalPositiveRoot_X_unused_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a t))).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h (variableIndex a t) +
          orthogonalPositiveRootSignedCharge alpha) := by
  cases alpha with
  | difference p q hpq =>
      rw [conjugatedDifferenceRoot_X_unused h p q hpq a t ht]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | sum p q hpq =>
      rw [conjugatedSumRoot_X_unused h p q hpq a t ht]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | short p u hu =>
      rw [conjugatedShortRoot_X_unused h p u t hu ht a]
      split_ifs with hut
      · have hx := MvPolynomial.isWeightedHomogeneous_X ℂ
          (ambientSignedVariableWeight h)
          (variableIndex a (evenCoordinate h p))
        convert hx using 1
        simp [ambientSignedVariableWeight_unused h a t ht,
          orthogonalPositiveRootSignedCharge]
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _

theorem isotropicOrthogonalPositiveRoot_X_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (v : Fin ((r + 1) * n)) :
    (isotropicOrthogonalPositiveRootDerivation h alpha (MvPolynomial.X v)).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h v +
          orthogonalPositiveRootSignedCharge alpha) := by
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a t))).IsWeightedHomogeneous
    (ambientSignedVariableWeight h)
    (ambientSignedVariableWeight h (variableIndex a t) +
      orthogonalPositiveRootSignedCharge alpha)
  by_cases ht : t.val < 2 * (r + 1)
  · let j := ambientPairIndex h t ht
    by_cases he : t.val % 2 = 0
    · have hpair : evenCoordinate h j = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      have hweight := isotropicOrthogonalPositiveRoot_X_even_isWeightedHomogeneous
        h alpha a j
      rw [hpair] at hweight
      exact hweight
    · have hpair : oddCoordinate h j = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      have hweight := isotropicOrthogonalPositiveRoot_X_odd_isWeightedHomogeneous
        h alpha a j
      rw [hpair] at hweight
      exact hweight
  · exact isotropicOrthogonalPositiveRoot_X_unused_isWeightedHomogeneous
      h alpha a t (Nat.le_of_not_gt ht)

end HigherYoungArbitraryRankAmbientSignedWeightRootShift

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRankActualSignedWeightRootPreservation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungArbitraryRankAmbientSignedWeightRootShift

theorem orthogonalPositiveRoot_ambientSignedWeightComponent_shift
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    orthogonalPositiveRootDerivation h alpha
        (ambientSignedWeightComponent h mu f) =
      ambientSignedWeightComponent h
        (mu + orthogonalPositiveRootSignedCharge alpha)
        (orthogonalPositiveRootDerivation h alpha f) := by
  let e := isotropicCoordinateEquiv h
  let D := isotropicOrthogonalPositiveRootDerivation h alpha
  let p := e.symm f
  have hintertwine (q : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
      e (D q) = orthogonalPositiveRootDerivation h alpha (e q) :=
    isotropicOrthogonalPositiveRootDerivation_intertwine h alpha q
  have hD : ∀ v : Fin ((r + 1) * n),
      (D (MvPolynomial.X v)).IsWeightedHomogeneous
        (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h v +
          orthogonalPositiveRootSignedCharge alpha) :=
    isotropicOrthogonalPositiveRoot_X_isWeightedHomogeneous h alpha
  have hinverse :
      e.symm (orthogonalPositiveRootDerivation h alpha f) = D p := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rw [hintertwine]
    simp [p]
  change
    orthogonalPositiveRootDerivation h alpha
      (e (MvPolynomial.weightedHomogeneousComponent
        (ambientSignedVariableWeight h) mu p)) =
      e (MvPolynomial.weightedHomogeneousComponent
        (ambientSignedVariableWeight h)
        (mu + orthogonalPositiveRootSignedCharge alpha)
        (e.symm (orthogonalPositiveRootDerivation h alpha f)))
  rw [← hintertwine, hinverse]
  congr 1
  exact derivation_weightedHomogeneousComponent_shift
    (ambientSignedVariableWeight h)
    (orthogonalPositiveRootSignedCharge alpha) D hD mu p

theorem ambientSignedWeightComponent_positiveRootHighest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h alpha f = 0) :
    ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h alpha
        (ambientSignedWeightComponent h mu f) = 0 := by
  intro alpha
  rw [orthogonalPositiveRoot_ambientSignedWeightComponent_shift
    h alpha mu f, hroots alpha]
  simp [ambientSignedWeightComponent]

end HigherYoungArbitraryRankActualSignedWeightRootPreservation

namespace HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightDecomposition

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection

def ambientSignedWeightSupport {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    Finset (Fin (r + 1) → ℤ) :=
  (((isotropicCoordinateEquiv h).symm f).support).image
    (Finsupp.weight (ambientSignedVariableWeight h))

theorem weight_mem_ambientSignedWeightSupport_of_coeff_ne_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (d : Fin ((r + 1) * n) →₀ ℕ)
    (hd : (((isotropicCoordinateEquiv h).symm f)).coeff d ≠ 0) :
    Finsupp.weight (ambientSignedVariableWeight h) d ∈
      ambientSignedWeightSupport h f := by
  exact Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)

theorem sum_ambientSignedWeightComponent_eq
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    (∑ mu ∈ ambientSignedWeightSupport h f,
      ambientSignedWeightComponent h mu f) = f := by
  classical
  apply (isotropicCoordinateEquiv h).symm.injective
  rw [map_sum]
  ext d
  simp_rw [MvPolynomial.coeff_sum,
    coeff_isotropicInverse_ambientSignedWeightComponent]
  by_cases hd : (((isotropicCoordinateEquiv h).symm f)).coeff d = 0
  · simp [hd]
  · have hweight :=
      weight_mem_ambientSignedWeightSupport_of_coeff_ne_zero h f d hd
    simp [hweight]

end HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightDecomposition

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace HigherYoungAllRankActualHighestAntiHolomorphicVanishing

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungAllRankActualHighestAntiHolomorphicRecurrence
open MetricCodes.Spherical.HigherYoungAllRankHighestShortRootWeightNonnegative
open MetricCodes.Spherical.HigherYoungAllRankActualSignedWeightCartanEigen
open MetricCodes.Spherical.HigherYoungAllRankActualSignedWeightYoungPreservation
open MetricCodes.Spherical.HigherYoungArbitraryRankActualSignedWeightRootPreservation

theorem antiholomorphicDerivative_eq_zero_of_fullYoung_positiveRootHighest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0) :
    ∀ a p : Fin (r + 1), antiholomorphicDerivative h a p f = 0 := by
  intro a p
  rw [← sum_ambientSignedWeightComponent_eq h f, map_sum]
  apply Finset.sum_eq_zero
  intro mu hmu
  have hyoung : ambientSignedWeightComponent h mu f ∈
      fullYoungComplexPolynomialSpan (n := n) lam :=
    ambientSignedWeightComponent_mem_fullYoungComplexPolynomialSpan
      h lam mu f hf
  have hhighest : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α
        (ambientSignedWeightComponent h mu f) = 0 :=
    ambientSignedWeightComponent_positiveRootHighest h mu f hroots
  have heigen : ∀ q : Fin (r + 1),
      ambientCartan h q (ambientSignedWeightComponent h mu f) =
        ((2 : ℂ) * (mu q : ℂ)) •
          ambientSignedWeightComponent h mu f :=
    ambientCartan_ambientSignedWeightComponent h mu f
  obtain ⟨nu, hnu⟩ := positiveRootHighest_exists_naturalCartanEigenvalues
    h (by omega) lam hyoung mu hhighest heigen
  exact antiholomorphicDerivative_eq_zero_of_positiveRootKernel_nonnegativeCartan
    h hstable lam nu hyoung hhighest hnu a p

end HigherYoungAllRankActualHighestAntiHolomorphicVanishing

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankActualHighestKernelRigidity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungArbitraryRankHarmonicHoweHighestRigidity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestCartanEulerIdentity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestUnusedDerivativeVanishing
open MetricCodes.Spherical.HigherYoungAllRankActualHighestAntiHolomorphicVanishing
open MetricCodes.Spherical.HigherYoungFullComplexSpanRowEquations
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem totalAmbientCartan_eq_maximal_of_positiveRootKernel_antiholomorphic
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative hn a p f = 0) :
    totalAmbientCartan hn f =
      ((2 * (∑ i, lam i) : ℕ) : ℂ) • f := by
  apply totalAmbientCartan_eq_maximal_of_rowCartan_antiholomorphic_unused
    hn lam f
  · exact rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan lam hf
  · exact hanti
  · intro a t ht
    exact unused_pderiv_eq_zero_of_antiholomorphic_and_positiveRootKernel
      hn f hanti hroots a t ht

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_antiholomorphic
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative hn a p f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_maximalCartan
    hn lam hf hroots
    (totalAmbientCartan_eq_maximal_of_positiveRootKernel_antiholomorphic
      hn lam hf hroots hanti)

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_antiholomorphic
    hn lam hf hroots
    (antiholomorphicDerivative_eq_zero_of_fullYoung_positiveRootHighest
      hn hstable lam hf hroots)

end HigherYoungAllRankActualHighestKernelRigidity

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankInvariantPositiveRootKernel

open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem exists_jointRootKernel_mem_of_vector_wordKills
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (E : I → V →ₗ[K] V) (W : Submodule K V)
    (hinvariant : ∀ i : I, ∀ v : V, v ∈ W → E i v ∈ W)
    (N : ℕ) (v : V) (hv : v ∈ W) (hvzero : v ≠ 0)
    (hwords : ∀ word : List I, word.length = N →
      rootOperatorWord E word v = 0) :
    ∃ w : V, w ∈ W ∧ w ≠ 0 ∧ ∀ i : I, E i w = 0 := by
  classical
  induction N generalizing v with
  | zero =>
      exact False.elim (hvzero (by simpa using hwords [] rfl))
  | succ N ih =>
      by_cases hkill : ∀ i : I, E i v = 0
      · exact ⟨v, hv, hvzero, hkill⟩
      · push Not at hkill
        obtain ⟨i, hi⟩ := hkill
        apply ih (E i v) (hinvariant i v hv) hi
        intro word hlength
        have hfull : (i :: word).length = N + 1 := by
          simp [hlength]
        simpa only [rootOperatorWord_cons_apply] using
          hwords (i :: word) hfull

theorem exists_jointRootKernel_mem_of_wordKills
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (E : I → V →ₗ[K] V) (W : Submodule K V)
    (hW : W ≠ ⊥)
    (hinvariant : ∀ i : I, ∀ v : V, v ∈ W → E i v ∈ W)
    (N : ℕ)
    (hwords : ∀ (v : V), v ∈ W → ∀ word : List I,
      word.length = N → rootOperatorWord E word v = 0) :
    ∃ v : V, v ∈ W ∧ v ≠ 0 ∧ ∀ i : I, E i v = 0 := by
  obtain ⟨v, hv, hvzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact exists_jointRootKernel_mem_of_vector_wordKills
    E W hinvariant N v hv hvzero (hwords v hv)

end HigherYoungAllRankInvariantPositiveRootKernel

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungFullComplexSpanHomogeneous

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem polynomialComplexSpan_le_homogeneousSubmodule
    {r n d : ℕ}
    (W : Submodule ℝ (PolynomialSpace r n))
    (hW : ∀ p ∈ W, p.IsHomogeneous d) :
    polynomialComplexSpan W ≤
      MvPolynomial.homogeneousSubmodule
        (Fin ((r + 1) * n)) ℂ d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, rfl⟩
  exact (hW p hp).map Complex.ofRealHom

theorem fullYoungComplexPolynomialSpan_isHomogeneous
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {z : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hz : z ∈ fullYoungComplexPolynomialSpan (n := n) lam) :
    z.IsHomogeneous (∑ i, lam i) := by
  exact polynomialComplexSpan_le_homogeneousSubmodule
    (harmonicYoungSubmodule lam)
    (fun p hp => ((mem_harmonicYoungSubmodule lam p).mp hp).1) hz

end HigherYoungFullComplexSpanHomogeneous

namespace HigherYoungRotationInvariantComplexRootStability

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel

theorem orthogonalPositiveRootDerivation_youngComplexPolynomialSpan_mem
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W)
    (α : OrthogonalPositiveRoot r n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ youngComplexPolynomialSpan lam W) :
    orthogonalPositiveRootDerivation h α f ∈
      youngComplexPolynomialSpan lam W := by
  cases α with
  | difference p q hpq =>
      exact ambientPositiveRoot_youngComplexPolynomialSpan_mem
        h lam W hW p q f hf
  | sum p q hpq =>
      exact ambientSumPositiveRoot_youngComplexPolynomialSpan_mem
        h lam W hW p q f hf
  | short p t ht =>
      exact ambientShortPositiveRoot_youngComplexPolynomialSpan_mem
        h lam W hW p t f hf

def orthogonalPositiveRootLinearFamily
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    OrthogonalPositiveRoot r n →
      MvPolynomial (Fin ((r + 1) * n)) ℂ →ₗ[ℂ]
        MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  fun α => (orthogonalPositiveRootDerivation h α).toLinearMap

end HigherYoungRotationInvariantComplexRootStability

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankStabilizerHighestCyclicity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherYoungAllRankInvariantPositiveRootKernel
open MetricCodes.Spherical.HigherYoungAllRankIsotropicHighestMultiplicityOne
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungFullComplexSpanHomogeneous
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungRotationInvariantComplexRootStability
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem allRankRotationIrreducible_of_complexJointRootLine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) {J : Type*}
    (E : J →
      MvPolynomial (Fin ((r + 1) * n)) ℂ →ₗ[ℂ]
        MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (L : Submodule ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ))
    (hline : Module.finrank ℂ L = 1)
    (N : ℕ)
    (hnil : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      ∀ word : List J, word.length = N → rootOperatorWord E word z = 0)
    (hroot : ∀ W : Submodule ℝ (HarmonicYoungSpace (n := n) lam),
      IsRotationInvariant (youngRotationFamily lam) W →
      ∀ (j : J) (z : MvPolynomial (Fin ((r + 1) * n)) ℂ),
        z ∈ youngComplexPolynomialSpan lam W →
          E j z ∈ youngComplexPolynomialSpan lam W)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ j : J, E j z = 0) → z ∈ L)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  by_contra htop
  have hperp : Wᗮ ≠ ⊥ := by
    intro hzero
    exact htop (Submodule.orthogonal_eq_bot_iff.mp hzero)
  have hperpInvariant :
      IsRotationInvariant (youngRotationFamily lam) Wᗮ :=
    rotationInvariant_orthogonal (youngRotationFamily lam)
      (youngRotationFamily_inner lam) W hW
  have hcomplexW : youngComplexPolynomialSpan lam W ≠ ⊥ :=
    youngComplexPolynomialSpan_ne_bot_of_ne_bot lam W hbot
  have hcomplexPerp : youngComplexPolynomialSpan lam Wᗮ ≠ ⊥ :=
    youngComplexPolynomialSpan_ne_bot_of_ne_bot lam Wᗮ hperp
  obtain ⟨u, hu, hu0, huroot⟩ :=
    exists_jointRootKernel_mem_of_wordKills E
      (youngComplexPolynomialSpan lam W) hcomplexW (hroot W hW) N (by
        intro z hz word hlength
        exact hnil z (youngComplexPolynomialSpan_le_full lam W hz)
          word hlength)
  obtain ⟨u', hu', hu'0, hu'root⟩ :=
    exists_jointRootKernel_mem_of_wordKills E
      (youngComplexPolynomialSpan lam Wᗮ) hcomplexPerp
      (hroot Wᗮ hperpInvariant) N (by
        intro z hz word hlength
        exact hnil z (youngComplexPolynomialSpan_le_full lam Wᗮ hz)
          word hlength)
  have huL : u ∈ L :=
    hhighest u (youngComplexPolynomialSpan_le_full lam W hu) huroot
  have hu'L : u' ∈ L :=
    hhighest u' (youngComplexPolynomialSpan_le_full lam Wᗮ hu') hu'root
  have hspan : L = Submodule.span ℂ {u} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hline huL hu0
  have hu'span : u' ∈ Submodule.span ℂ {u} := hspan ▸ hu'L
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu'span
  have hu'inW : u' ∈ youngComplexPolynomialSpan lam W := by
    rw [← hc]
    exact (youngComplexPolynomialSpan lam W).smul_mem c hu
  have hintersection :
      u' ∈ youngComplexPolynomialSpan lam W ⊓
        youngComplexPolynomialSpan lam Wᗮ :=
    Submodule.mem_inf.mpr ⟨hu'inW, hu'⟩
  rw [youngComplexPolynomialSpan_inf_orthogonal_eq_bot] at hintersection
  exact hu'0 (by simpa using hintersection)

theorem rootOperatorWord_append_singleton_apply
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (R : I → V →ₗ[K] V) (word : List I) (i : I) (v : V) :
    rootOperatorWord R (word ++ [i]) v = R i (rootOperatorWord R word v) := by
  induction word generalizing v with
  | nil => rfl
  | cons j word ih => exact ih (R j v)

theorem operatorWordSpan_rotationInvariant
    {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (R : I → V →ₗ[ℝ] V) (v : V) :
    IsRotationInvariant R (operatorWordSpan R v) := by
  intro i p hp
  change p ∈ Submodule.span ℝ
    (Set.range (fun word : List I => rootOperatorWord R word v)) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨word, rfl⟩ := hp
      apply Submodule.subset_span
      refine ⟨word ++ [i], ?_⟩
      exact rootOperatorWord_append_singleton_apply R word i v
  | zero => simp
  | add p q _ _ hp hq => simpa using
      (operatorWordSpan R v).add_mem hp hq
  | smul c p _ hp => simpa using
      (operatorWordSpan R v).smul_mem c hp

theorem dominantHighestRotationWordSpan_rotationInvariant
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    IsRotationInvariant (youngRotationFamily lam)
      (dominantHighestRotationWordSpan hn lam hdom) := by
  intro i p hp
  change p ∈ operatorWordSpan (youngRotationFamily lam)
      (dominantHighestRealVector hn lam hdom) ⊔
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestImaginaryVector hn lam hdom) at hp
  change youngRotationFamily lam i p ∈
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestRealVector hn lam hdom) ⊔
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestImaginaryVector hn lam hdom)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hp
  rw [← huv, map_add]
  apply (operatorWordSpan (youngRotationFamily lam)
      (dominantHighestRealVector hn lam hdom) ⊔
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestImaginaryVector hn lam hdom)).add_mem
  · exact (show operatorWordSpan (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) ≤
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) ⊔
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) from le_sup_left)
      (operatorWordSpan_rotationInvariant (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) i u hu)
  · exact (show operatorWordSpan (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) ≤
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) ⊔
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) from le_sup_right)
      (operatorWordSpan_rotationInvariant (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) i v hv)

theorem dominantHighestRotationWordSpan_ne_bot
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    dominantHighestRotationWordSpan hn lam hdom ≠ ⊥ := by
  intro hbot
  rcases dominantHighestRealVector_ne_zero_or_imaginary_ne_zero
    hn lam hdom with hreal | himag
  · apply hreal
    have hmem : dominantHighestRealVector hn lam hdom ∈
        dominantHighestRotationWordSpan hn lam hdom := by
      change dominantHighestRealVector hn lam hdom ∈
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom)
      exact (show operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ≤
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom) from le_sup_left)
        (Submodule.subset_span ⟨[], rfl⟩)
    rw [hbot] at hmem
    simpa using hmem
  · apply himag
    have hmem : dominantHighestImaginaryVector hn lam hdom ∈
        dominantHighestRotationWordSpan hn lam hdom := by
      change dominantHighestImaginaryVector hn lam hdom ∈
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom)
      exact (show operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom) ≤
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom) from le_sup_right)
        (Submodule.subset_span ⟨[], rfl⟩)
    rw [hbot] at hmem
    simpa using hmem

theorem allRankRotationIrreducible_of_orthogonalPositiveRootRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (N : ℕ)
    (hnil : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      ∀ word : List (OrthogonalPositiveRoot r n), word.length = N →
        rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W) :
    W = ⊥ ∨ W = ⊤ := by
  apply allRankRotationIrreducible_of_complexJointRootLine lam
    (orthogonalPositiveRootLinearFamily hn)
    (ambientIsotropicHighestSubmodule hn lam)
    (finrank_ambientIsotropicHighestSubmodule hn lam hdom) N hnil
    (fun U hU α z hz =>
      orthogonalPositiveRootDerivation_youngComplexPolynomialSpan_mem
        hn lam U hU α z hz)
    (fun z hz hroots => hhighest z hz hroots)
    W hW

theorem dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (N : ℕ)
    (hnil : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      ∀ word : List (OrthogonalPositiveRoot r n), word.length = N →
        rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam) :
    dominantHighestRotationWordSpan hn lam hdom = ⊤ := by
  apply (allRankRotationIrreducible_of_orthogonalPositiveRootRigidity
    hn lam hdom N hnil hhighest
    (dominantHighestRotationWordSpan hn lam hdom)
    (dominantHighestRotationWordSpan_rotationInvariant hn lam hdom)).resolve_left
  exact dominantHighestRotationWordSpan_ne_bot hn lam hdom

theorem orthogonalPositiveRootWord_eq_zero_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {z : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hz : z ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (word : List (OrthogonalPositiveRoot r n))
    (hlength : (∑ i, lam i) * (2 * (r + 1)) < word.length) :
    rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0 := by
  exact orthogonalPositiveRootWord_eq_zero_of_isHomogeneous hn
    (fullYoungComplexPolynomialSpan_isHomogeneous lam hz) word hlength

theorem orthogonalPositiveRootWord_eq_zero_of_fullYoung_uniform
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {z : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hz : z ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (word : List (OrthogonalPositiveRoot r n))
    (hlength : word.length = (∑ i, lam i) * (2 * (r + 1)) + 1) :
    rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0 := by
  apply orthogonalPositiveRootWord_eq_zero_of_mem_fullYoungComplexPolynomialSpan
    hn lam hz word
  omega

theorem allRankRotationIrreducible_of_orthogonalPositiveRootHighestRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W) :
    W = ⊥ ∨ W = ⊤ := by
  exact allRankRotationIrreducible_of_orthogonalPositiveRootRigidity
    hn lam hdom ((∑ i, lam i) * (2 * (r + 1)) + 1)
    (fun z hz word hlength =>
      orthogonalPositiveRootWord_eq_zero_of_fullYoung_uniform
        hn lam hz word hlength)
    hhighest W hW

theorem dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootHighestRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam) :
    dominantHighestRotationWordSpan hn lam hdom = ⊤ := by
  exact dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootRigidity
    hn lam hdom ((∑ i, lam i) * (2 * (r + 1)) + 1)
    (fun z hz word hlength =>
      orthogonalPositiveRootWord_eq_zero_of_fullYoung_uniform
        hn lam hz word hlength)
    hhighest

#print axioms dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootHighestRigidity

end HigherYoungAllRankStabilizerHighestCyclicity

end

end Spherical
end MetricCodes

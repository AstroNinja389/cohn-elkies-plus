/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 98318–102707.
-/
import OpenMetric16

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical
namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankCanonicalEdgeRaisingGram

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankFischerGramWeylRecurrence
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaiseLowerTensorTrace
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaiseTensorGram
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherYoungAllRankActualHighestKernelRigidity
open MetricCodes.Spherical.HigherYoungAllRankStabilizerHighestCyclicity
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem finiteInterlacing_two_mul_row_count_le
    {r n : ℕ} {low : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n low mu) : 2 * (r + 1) ≤ n := by
  have hstable := h.1
  omega

@[simp] theorem canonicalEdge_loweredInternalYoungWeight_raiseWeight
    {r : ℕ} (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    loweredInternalYoungWeight (raiseWeight low row) row = low := by
  funext j
  by_cases hj : j = row
  · subst j
    simp [loweredInternalYoungWeight, raiseWeight]
  · simp [loweredInternalYoungWeight, raiseWeight, hj]

theorem canonicalEdge_raiseWeight_strictly_removable
    {r : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row j : Fin (r + 1)) (hj : j.val = row.val + 1) :
    raiseWeight low row j < raiseWeight low row row := by
  have hne : j ≠ row := by
    intro heq
    subst j
    omega
  have hle : low j ≤ low row := by
    apply hdom
    change row.val ≤ j.val
    omega
  simpa [raiseWeight, hne] using Nat.lt_succ_of_le hle

private theorem canonicalEdgeRaise_inner_of_cyclic_and_loweredSignature_metriccodes2_fa003c49
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hlowered : low = loweredInternalYoungWeight high row)
    (ha : 0 < high row)
    (hn : 2 * (r + 1) ≤ n)
    (hdomhigh : Antitone high)
    (hdomlow : Antitone low)
    (hcyclic : dominantHighestRotationWordSpan hn low hdomlow = ⊤)
    (hdeg : (∑ j, high j) = (∑ j, low j) + 1)
    (p q : HarmonicYoungSpace (n := n) low) :
    ⟪youngClebschRaise high low hdeg row p,
      youngClebschRaise high low hdeg row q⟫_ℝ =
      arbitraryRowRaiseTensorGramScalar (n := n) high row * ⟪p, q⟫_ℝ := by
  subst low
  exact youngClebschRaise_arbitrary_inner_of_cyclic
    high row ha hn hdomhigh hdomlow hcyclic p q

theorem canonicalEdgeRaisingGram_of_cyclic
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (h : FiniteInterlacing n low mu)
    (hraise : FiniteInterlacing n (raiseWeight low row) mu)
    (hcyclic : dominantHighestRotationWordSpan
      (finiteInterlacing_two_mul_row_count_le h)
      low h.antitone_ambient = ⊤) :
    ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : HarmonicYoungSpace (n := n) low,
        ⟪youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row p,
          youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram = internalRowLowerGramScalar (raiseWeight low row) row *
        weylEdgeRatio n low row := by
  let high : Fin (r + 1) → ℕ := raiseWeight low row
  have hn : 2 * (r + 1) ≤ n :=
    finiteInterlacing_two_mul_row_count_le h
  have ha : 0 < high row := by
    simp [high, raiseWeight]
  have hdomlow : Antitone low := h.antitone_ambient
  have hdomhigh : Antitone high := by
    simpa only [high] using hraise.antitone_ambient
  have hdomlower : Antitone (loweredInternalYoungWeight high row) := by
    simpa only [high, canonicalEdge_loweredInternalYoungWeight_raiseWeight]
      using hdomlow
  have hstrict : ∀ j : Fin (r + 1),
      j.val = row.val + 1 → high j < high row := by
    intro j hj
    exact canonicalEdge_raiseWeight_strictly_removable low hdomlow row j hj
  have hlowered : low = loweredInternalYoungWeight high row := by
    symm
    simpa [high] using
      canonicalEdge_loweredInternalYoungWeight_raiseWeight low row
  refine ⟨arbitraryRowRaiseTensorGramScalar (n := n) high row, ?_, ?_, ?_⟩
  · exact arbitraryRowRaiseTensorGram_pos high row hn ha
      hdomhigh hdomlower hstrict
  · intro p q
    exact canonicalEdgeRaise_inner_of_cyclic_and_loweredSignature_metriccodes2_fa003c49
      high low row hlowered ha hn hdomhigh hdomlow hcyclic
      (sum_raiseWeight low row) p q
  · simpa only [high] using
      arbitraryRowRaiseTensorGramScalar_eq_lowerGram_mul_weylEdgeRatio
        low mu row h hraise

theorem canonicalEdgeRaisingGram
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (h : FiniteInterlacing n low mu)
    (hraise : FiniteInterlacing n (raiseWeight low row) mu) :
    ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : HarmonicYoungSpace (n := n) low,
        ⟪youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row p,
          youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram = internalRowLowerGramScalar (raiseWeight low row) row *
        weylEdgeRatio n low row := by
  have hstable : 2 * r + 4 ≤ n := h.1
  apply canonicalEdgeRaisingGram_of_cyclic low mu row h hraise
  apply dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootHighestRigidity
    (finiteInterlacing_two_mul_row_count_le h) low h.antitone_ambient
  intro z hz hroots
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    (finiteInterlacing_two_mul_row_count_le h) (by omega) low hz hroots

end AllRankCanonicalEdgeRaisingGram

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGelfandTsetlinCanonicalFibre

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualHighestKernelRigidity
open MetricCodes.Spherical.HigherYoungAllRankStabilizerHighestCyclicity
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem positiveGelfandTsetlinFischerGram_of_positiveRootHighestRigidity
    {r n : ℕ} (hn : 2 * (r + 1) < n)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) mu,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation (Nat.le_of_lt hn) α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule (Nat.le_of_lt hn) mu) :
    PositiveGelfandTsetlinFischerGram (n := n) lam mu h := by
  apply positiveGelfandTsetlinFischerGram_of_irreducible hn lam mu h
  intro W hW
  exact allRankRotationIrreducible_of_orthogonalPositiveRootHighestRigidity
    (Nat.le_of_lt hn) mu (interlaces_antitone_stabilizer h)
    hhighest W hW

theorem positiveGelfandTsetlinFischerGram
    {r n : ℕ} (hn : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    PositiveGelfandTsetlinFischerGram (n := n) lam mu h := by
  have hstrict : 2 * (r + 1) < n := by omega
  apply positiveGelfandTsetlinFischerGram_of_positiveRootHighestRigidity
    hstrict lam mu h
  intro z hz hroots
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    (Nat.le_of_lt hstrict) hn mu hz hroots

theorem canonicalBoxPositiveFischerGram
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (i : BoxIndex (r + 1) m) :
    PositiveGelfandTsetlinFischerGram (n := n - 1)
      (boxSignature (m := m) a n i)
      (Weyl.flooredWeight b n)
      (boxSignature_interlaces a b hstable i) := by
  apply positiveGelfandTsetlinFischerGram
  have hn := box_stableRange a b hstable
  omega

end AllRankGelfandTsetlinCanonicalFibre

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankActualProjectedAxisAssembly

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxProjectedAxisWitness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalEdgeRaisingGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingAdjacentPathExchange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamond
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralSuffixClosure
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungMovingFibres

def CanonicalBoxReverseAxisRange {r m n : ℕ}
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
      raiseWeight (boxSignature (m := m) a (n + 1) low) row) : Prop :=
  ∀ v : BoxStabilizer (n + 1) b,
    projectedCoordinateLower
      (boxSignature (m := m) a (n + 1) low)
      (boxSignature (m := m) a (n + 1) high)
      (by rw [hrow]; exact sum_raiseWeight _ row)
      row (boxAxis (n + 1) (by omega)).val
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram high v) ∈
      LinearMap.range
        (canonicalBoxGelfandTsetlinFibre a b hstable hgram low).toLinearMap

def canonicalBoxEdgeAxisData_of_forward_and_raisingGram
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
    (hforward : GenuineLoweringFibreAxisData a b
      (boxAxis (n + 1) (by omega))
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      low high row
      (by rw [hrow]; exact sum_raiseWeight _ row))
    (hraising : ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : YoungVertex (n := n + 1)
          (boxSignature (m := m) a (n + 1)) low,
        ⟪youngClebschRaise
            (boxSignature (m := m) a (n + 1) high)
            (boxSignature (m := m) a (n + 1) low)
            (by rw [hrow]; exact sum_raiseWeight _ row) row p,
          youngClebschRaise
            (boxSignature (m := m) a (n + 1) high)
            (boxSignature (m := m) a (n + 1) low)
            (by rw [hrow]; exact sum_raiseWeight _ row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram =
        internalRowLowerGramScalar
          (boxSignature (m := m) a (n + 1) high) row *
        weylEdgeRatio (n + 1)
          (boxSignature (m := m) a (n + 1) low) row)
    (hreverse : CanonicalBoxReverseAxisRange
      a b hstable hgram low high row hrow) :
    CanonicalBoxEdgeAxisData a b
      (boxAxis (n + 1) (by omega))
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      low high row hrow := by
  classical
  exact
    { forward := hforward
      raisingGram := Classical.choose hraising
      raisingGram_pos := (Classical.choose_spec hraising).1
      raisingGram_inner := (Classical.choose_spec hraising).2.1
      raisingGram_ratio := (Classical.choose_spec hraising).2.2
      reverse_range := hreverse }

theorem canonicalEdgeRaisingGram_of_signature_eq
    {r n : ℕ} (low high : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (hrow : high = raiseWeight low row)
    (hlow : FiniteInterlacing n low mu)
    (hhigh : FiniteInterlacing n high mu) :
    ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : HarmonicYoungSpace (n := n) low,
        ⟪youngClebschRaise high low
            (by rw [hrow]; exact sum_raiseWeight low row) row p,
          youngClebschRaise high low
            (by rw [hrow]; exact sum_raiseWeight low row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram = internalRowLowerGramScalar high row *
        weylEdgeRatio n low row := by
  subst high
  exact canonicalEdgeRaisingGram low mu row hlow hhigh

def canonicalBoxEdgeAxisData_of_polynomialData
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
    (D : CanonicalBoxForwardPolynomialData
      a b hstable hgram low high row hrow)
    (hreverse : CanonicalBoxReverseAxisRange
      a b hstable hgram low high row hrow) :
    CanonicalBoxEdgeAxisData a b
      (boxAxis (n + 1) (by omega))
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      low high row hrow := by
  let lowSignature := boxSignature (m := m) a (n + 1) low
  let highSignature := boxSignature (m := m) a (n + 1) high
  let stabilizer := Weyl.flooredWeight b (n + 1)
  have hlow : FiniteInterlacing (n + 1) lowSignature stabilizer :=
    hstable ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm low)
  have hhigh : FiniteInterlacing (n + 1) highSignature stabilizer :=
    hstable ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm high)
  have hraising := canonicalEdgeRaisingGram_of_signature_eq
    lowSignature highSignature stabilizer row hrow hlow hhigh
  refine canonicalBoxEdgeAxisData_of_forward_and_raisingGram
    a b hstable hgram low high row hrow
    (canonicalBoxGenuineForwardAxisData
      a b hstable hgram low high row hrow D) ?_ hreverse
  exact hraising

end HigherYoungAllRankActualProjectedAxisAssembly

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankActualBranchingDimension

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHierarchy

theorem finrank_harmonicYoung_eq_sum_fullBranch_of_weylBranching
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n) (hdom : Antitone lam)
    (hbranch : WeylBranchingRecurrence n lam) :
    Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) =
      ∑ mu : FullBranchWeight lam,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n - 1)
            (fullBranchSignature mu)) := by
  have hreal :
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) =
        (∑ mu : FullBranchWeight lam,
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n - 1)
              (fullBranchSignature mu)) : ℕ) := by
    calc
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) =
          Weyl.dimension n lam :=
        (weyl_dimension_eq_finrank_harmonicYoung (by omega) lam hdom).symm
      _ = ∑ mu : FullBranchWeight lam,
          Weyl.dimension (n - 1) (fullBranchSignature mu) := hbranch
      _ = ∑ mu : FullBranchWeight lam,
          (Module.finrank ℝ
            (HarmonicYoungSpace (n := n - 1)
              (fullBranchSignature mu)) : ℝ) := by
        apply Finset.sum_congr rfl
        intro mu _
        exact weyl_dimension_eq_finrank_harmonicYoung (by omega)
          (fullBranchSignature mu) (fullBranchSignature_antitone mu)
      _ = (∑ mu : FullBranchWeight lam,
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n - 1)
              (fullBranchSignature mu)) : ℕ) := by
        rw [Nat.cast_sum]
  exact_mod_cast hreal

end HigherHarmonicYoung.AllRankActualBranchingDimension

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankDistinctSignatureStabilizerIntertwiner

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAllRankActualHighestKernelRigidity
open MetricCodes.Spherical.HigherYoungAllRankStabilizerHighestCyclicity
open MetricCodes.Spherical.HigherYoungArbitraryRankDominantHighestLinePreservation
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem rotationIntertwiner_complexCombination_eigen_of_signatures
    {r n k : ℕ} (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (a b : Fin k → Fin n) (c : Fin k → ℂ) (z : ℂ)
    (p q : HarmonicYoungSpace (n := n) mu)
    (heigen :
      (∑ i : Fin k,
        c i • complexAmbientRotation (r := r) (a i) (b i)
          (youngComplexPair mu p q)) =
        z • youngComplexPair mu p q) :
    (∑ i : Fin k,
      c i • complexAmbientRotation (r := r) (a i) (b i)
        (youngComplexPair nu (A p) (A q))) =
      z • youngComplexPair nu (A p) (A q) := by
  rw [complexRotationCombination_youngComplexPair,
    complex_smul_youngComplexPair] at heigen ⊢
  have hreal :
      (∑ i : Fin k,
        ((c i).re • youngAmbientRotation mu (a i) (b i) p -
          (c i).im • youngAmbientRotation mu (a i) (b i) q)) =
        z.re • p - z.im • q := by
    apply Subtype.ext
    simpa using congrArg polynomialRealPart heigen
  have himag :
      (∑ i : Fin k,
        ((c i).im • youngAmbientRotation mu (a i) (b i) p +
          (c i).re • youngAmbientRotation mu (a i) (b i) q)) =
        z.im • p + z.re • q := by
    apply Subtype.ext
    simpa using congrArg polynomialImaginaryPart heigen
  have hArot (i : Fin k) (v : HarmonicYoungSpace (n := n) mu) :
      A (youngAmbientRotation mu (a i) (b i) v) =
        youngAmbientRotation nu (a i) (b i) (A v) :=
    LinearMap.congr_fun (hcomm (a i) (b i)) v
  have hrealA := congrArg A hreal
  have himagA := congrArg A himag
  simp only [map_sum, map_sub, map_add, map_smul, hArot]
    at hrealA himagA
  exact congrArg₂ (youngComplexPair nu) hrealA himagA

theorem youngComplexPair_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (nu : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) nu) :
    youngComplexPair nu p q ∈ fullYoungComplexPolynomialSpan nu := by
  unfold youngComplexPair fullYoungComplexPolynomialSpan polynomialComplexSpan
  apply (Submodule.span ℂ
    ((polynomialComplexification (r := r) (n := n)) ''
      (harmonicYoungSubmodule (n := n) nu : Set (PolynomialSpace r n)))).add_mem
  · exact Submodule.subset_span ⟨p, p.property, rfl⟩
  · exact (Submodule.span ℂ
      ((polynomialComplexification (r := r) (n := n)) ''
        (harmonicYoungSubmodule (n := n) nu : Set (PolynomialSpace r n)))).smul_mem
      Complex.I (Submodule.subset_span ⟨q, q.property, rfl⟩)

theorem rotationIntertwiner_complexRotation_eigen_of_signatures
    {r n : ℕ} (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (a b : Fin n) (c z : ℂ)
    (p q : HarmonicYoungSpace (n := n) mu)
    (heigen :
      c • complexAmbientRotation (r := r) a b
          (youngComplexPair mu p q) =
        z • youngComplexPair mu p q) :
    c • complexAmbientRotation (r := r) a b
        (youngComplexPair nu (A p) (A q)) =
      z • youngComplexPair nu (A p) (A q) := by
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    (fun _ : Fin 1 => c) z p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using heigen)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using h

def youngIntertwinerHighestPolynomial
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  youngComplexPair nu
    (A (dominantHighestRealVector hn mu hdom))
    (A (dominantHighestImaginaryVector hn mu hdom))

theorem rotationIntertwiner_ambientCartan_dominantHighest_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i : Fin (r + 1)) :
    ambientCartan hn i
        (youngIntertwinerHighestPolynomial hn mu nu hdom A) =
      ((2 * mu i : ℕ) : ℂ) •
        youngIntertwinerHighestPolynomial hn mu nu hdom A := by
  unfold youngIntertwinerHighestPolynomial
  rw [ambientCartan_eq_twice_I_complexRotation]
  change
    ((2 : ℂ) * Complex.I) •
      complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn i)
        (youngComplexPair nu
          (A (dominantHighestRealVector hn mu hdom))
          (A (dominantHighestImaginaryVector hn mu hdom))) = _
  apply rotationIntertwiner_complexRotation_eigen_of_signatures
    mu nu A hcomm (oddCoordinate hn i) (evenCoordinate hn i)
    ((2 : ℂ) * Complex.I) ((2 * mu i : ℕ) : ℂ)
    (dominantHighestRealVector hn mu hdom)
    (dominantHighestImaginaryVector hn mu hdom)
  rw [youngComplexPair_dominantHighest]
  change
    (((2 : ℂ) * Complex.I) •
      complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn i))
        (dominantHighestWeightWitness hn mu hdom).polynomial = _
  rw [← ambientCartan_eq_twice_I_complexRotation]
  exact ambientCartan_dominantHighestWeightWitness hn mu hdom i

theorem rotationIntertwiner_ambientPositiveRoot_zero_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i j : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ambientPositiveRoot hn i j (youngComplexPair mu p q) = 0) :
    ambientPositiveRoot hn i j
        (youngComplexPair nu (A p) (A q)) = 0 := by
  rw [ambientPositiveRoot_eq_complexRotations] at hroot ⊢
  change
    complexAmbientRotation (r := r) (evenCoordinate hn i)
        (evenCoordinate hn j) (youngComplexPair nu (A p) (A q)) +
      complexAmbientRotation (r := r) (oddCoordinate hn i)
        (oddCoordinate hn j) (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn j)
          (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn j) (evenCoordinate hn i)
          (youngComplexPair nu (A p) (A q)) = 0
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm
    ![evenCoordinate hn i, oddCoordinate hn i,
      oddCoordinate hn i, oddCoordinate hn j]
    ![evenCoordinate hn j, oddCoordinate hn j,
      evenCoordinate hn j, evenCoordinate hn i]
    ![(1 : ℂ), 1, Complex.I, Complex.I] 0 p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        one_smul, zero_smul, add_zero, zero_add, add_assoc,
        Derivation.add_apply, Derivation.smul_apply]
        using hroot)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
    Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_smul, zero_smul, add_zero, zero_add, add_assoc]
    using h

theorem rotationIntertwiner_ambientSumPositiveRoot_zero_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i j : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ambientSumPositiveRoot hn i j
      (youngComplexPair mu p q) = 0) :
    ambientSumPositiveRoot hn i j
        (youngComplexPair nu (A p) (A q)) = 0 := by
  rw [ambientSumPositiveRoot_eq_complexRotations] at hroot ⊢
  change
    complexAmbientRotation (r := r) (evenCoordinate hn i)
        (evenCoordinate hn j) (youngComplexPair nu (A p) (A q)) -
      complexAmbientRotation (r := r) (oddCoordinate hn i)
        (oddCoordinate hn j) (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (evenCoordinate hn i) (oddCoordinate hn j)
          (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn j)
          (youngComplexPair nu (A p) (A q)) = 0
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm
    ![evenCoordinate hn i, oddCoordinate hn i,
      evenCoordinate hn i, oddCoordinate hn i]
    ![evenCoordinate hn j, oddCoordinate hn j,
      oddCoordinate hn j, evenCoordinate hn j]
    ![(1 : ℂ), -1, Complex.I, Complex.I] 0 p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        one_smul, neg_one_smul, zero_smul, add_zero,
        zero_add, sub_eq_add_neg, add_assoc, Derivation.add_apply,
        neg_apply, LinearMap.neg_apply, Derivation.neg_apply,
        Derivation.smul_apply] using hroot)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
    Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_smul, neg_one_smul, zero_smul, add_zero,
    zero_add, sub_eq_add_neg, add_assoc] using h

theorem rotationIntertwiner_ambientShortPositiveRoot_zero_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i : Fin (r + 1)) (t : Fin n)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ambientShortPositiveRoot hn i t
      (youngComplexPair mu p q) = 0) :
    ambientShortPositiveRoot hn i t
        (youngComplexPair nu (A p) (A q)) = 0 := by
  rw [ambientShortPositiveRoot_eq_complexRotations] at hroot ⊢
  change
    complexAmbientRotation (r := r) (evenCoordinate hn i) t
        (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn i) t
          (youngComplexPair nu (A p) (A q)) = 0
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm
    ![evenCoordinate hn i, oddCoordinate hn i]
    ![t, t] ![(1 : ℂ), Complex.I] 0 p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        one_smul, zero_smul, add_zero, zero_add, Derivation.add_apply,
        Derivation.smul_apply] using hroot)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
    Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_smul, zero_smul, add_zero, zero_add] using h

theorem rotationIntertwiner_positiveRoot_dominantHighest_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (α : OrthogonalPositiveRoot r n) :
    orthogonalPositiveRootDerivation hn α
      (youngIntertwinerHighestPolynomial hn mu nu hdom A) = 0 := by
  cases α with
  | difference i j hij =>
      apply rotationIntertwiner_ambientPositiveRoot_zero_of_signatures
        hn mu nu A hcomm i j
      rw [youngComplexPair_dominantHighest]
      exact ambientPositiveRoot_dominantHighestWeightWitness
        hn mu hdom i j hij
  | sum i j hij =>
      apply rotationIntertwiner_ambientSumPositiveRoot_zero_of_signatures
        hn mu nu A hcomm i j
      rw [youngComplexPair_dominantHighest]
      exact ambientSumPositiveRoot_dominantHighestWeightWitness
        hn mu hdom i j
  | short i t ht =>
      apply rotationIntertwiner_ambientShortPositiveRoot_zero_of_signatures
        hn mu nu A hcomm i t
      rw [youngComplexPair_dominantHighest]
      exact ambientShortPositiveRoot_dominantHighestWeightWitness
        hn mu hdom i t ht

theorem youngRotationIntertwiner_eq_zero_of_signature_ne_of_highest_and_cyclic
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (hne : mu ≠ nu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) nu,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn nu)
    (hcyclic : dominantHighestRotationWordSpan hn mu hmu = ⊤) :
    A = 0 := by
  classical
  let p := dominantHighestRealVector hn mu hmu
  let q := dominantHighestImaginaryVector hn mu hmu
  let f := youngIntertwinerHighestPolynomial hn mu nu hmu A
  have hfspan : f ∈ fullYoungComplexPolynomialSpan nu :=
    youngComplexPair_mem_fullYoungComplexPolynomialSpan nu (A p) (A q)
  have hfhighest : f ∈ ambientIsotropicHighestSubmodule hn nu :=
    hhighest f hfspan
      (rotationIntertwiner_positiveRoot_dominantHighest_of_signatures
        hn mu nu hmu A hcomm)
  obtain ⟨i, hi⟩ : ∃ i, mu i ≠ nu i :=
    not_forall.mp (fun h => hne (funext h))
  have hsource :=
    rotationIntertwiner_ambientCartan_dominantHighest_of_signatures
      hn mu nu hmu A hcomm i
  have htarget :=
    ((mem_ambientIsotropicHighestSubmodule hn nu f).mp hfhighest).2.2.1 i
  have hscalar :
      (((2 * mu i : ℕ) : ℂ) - ((2 * nu i : ℕ) : ℂ)) • f = 0 := by
    rw [sub_smul, ← hsource, ← htarget, sub_self]
  have hneNat : 2 * mu i ≠ 2 * nu i := by omega
  have hneComplex :
      (((2 * mu i : ℕ) : ℂ) - ((2 * nu i : ℕ) : ℂ)) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hneNat
  have hfzero : f = 0 := (smul_eq_zero.mp hscalar).resolve_left hneComplex
  have hpair : A p = 0 ∧ A q = 0 :=
    (youngComplexPair_eq_zero_iff nu (A p) (A q)).mp hfzero
  have hword (v : HarmonicYoungSpace (n := n) mu)
      (hv : A v = 0) :
      operatorWordSpan (youngRotationFamily mu) v ≤ LinearMap.ker A := by
    rw [operatorWordSpan, Submodule.span_le]
    rintro _ ⟨word, rfl⟩
    induction word generalizing v with
    | nil => exact hv
    | cons ab rest ih =>
        apply ih (youngRotationFamily mu ab v)
        have hrot := LinearMap.congr_fun (hcomm ab.1 ab.2) v
        change A (youngRotationFamily mu ab v) =
          youngRotationFamily nu ab (A v) at hrot
        rw [hrot, hv, map_zero]
  have hker : LinearMap.ker A = ⊤ := by
    apply top_unique
    rw [← hcyclic]
    exact sup_le (hword p hpair.1) (hword q hpair.2)
  exact LinearMap.ker_eq_top.mp hker

private theorem actualPositiveRootHighestRigidity_metriccodes2_459a111e
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam :=
  mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    hn hstable lam hf hroots

theorem youngRotationIntertwiner_eq_zero_of_signature_ne
    {r n : ℕ} (hstable : 2 * (r + 1) + 2 ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (hne : mu ≠ nu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A) :
    A = 0 := by
  have hn : 2 * (r + 1) ≤ n := by omega
  apply youngRotationIntertwiner_eq_zero_of_signature_ne_of_highest_and_cyclic
    hn mu nu hmu hne A hcomm
  · intro z hz hroots
    exact actualPositiveRootHighestRigidity_metriccodes2_459a111e hn hstable nu hz hroots
  · apply dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootHighestRigidity
      hn mu hmu
    intro z hz hroots
    exact actualPositiveRootHighestRigidity_metriccodes2_459a111e hn hstable mu hz hroots

theorem canonicalGelfandTsetlinFibre_crossGram_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ)
    (hmu : Interlaces lam mu) (hnu : Interlaces lam nu)
    (hmuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam mu hmu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (a b : Fin n) :
    (((canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint.comp
        (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap).comp
          (youngAmbientRotation mu a b)) =
      (youngAmbientRotation nu a b).comp
        ((canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint.comp
          (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap) := by
  exact crossGram_intertwines_of_skew
    (canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap
    (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap
    (youngAmbientRotation nu a b)
    (youngAmbientRotation mu a b)
    (youngAmbientRotation lam a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint nu a b)
    (youngAmbientRotation_adjoint lam a.castSucc b.castSucc)
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam nu hnu hnuGram a b)
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam mu hmu hmuGram a b)

theorem canonicalGelfandTsetlinFibre_inner_eq_zero_of_signature_ne
    {r n : ℕ} (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ)
    (hmu : Interlaces lam mu) (hnu : Interlaces lam nu)
    (hmuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam mu hmu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hne : mu ≠ nu)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n) nu) :
    ⟪canonicalGelfandTsetlinFibre lam mu hmu hmuGram p,
      canonicalGelfandTsetlinFibre lam nu hnu hnuGram q⟫_ℝ = 0 := by
  let A :=
    (canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint.comp
      (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap
  have hzero : A = 0 :=
    youngRotationIntertwiner_eq_zero_of_signature_ne hstable mu nu
      (interlaces_antitone_stabilizer hmu) hne A
      (canonicalGelfandTsetlinFibre_crossGram_rotation_intertwine
        lam mu nu hmu hnu hmuGram hnuGram)
  calc
    ⟪canonicalGelfandTsetlinFibre lam mu hmu hmuGram p,
      canonicalGelfandTsetlinFibre lam nu hnu hnuGram q⟫_ℝ =
      ⟪A p, q⟫_ℝ := by
        change
          ⟪canonicalGelfandTsetlinFibre lam mu hmu hmuGram p,
            canonicalGelfandTsetlinFibre lam nu hnu hnuGram q⟫_ℝ =
          ⟪(canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint
            (canonicalGelfandTsetlinFibre lam mu hmu hmuGram p), q⟫_ℝ
        exact (LinearMap.adjoint_inner_left
          (canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap
          q (canonicalGelfandTsetlinFibre lam mu hmu hmuGram p)).symm
    _ = 0 := by
      rw [hzero, LinearMap.zero_apply, young_inner_eq_polynomialInner]
      rw [SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

end HigherYoungAllRankDistinctSignatureStabilizerIntertwiner

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

variable {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

def orthogonalBranchSum (f : (i : ι) → E i →ₗᵢ[ℝ] V) :
    ((i : ι) → E i) →ₗ[ℝ] V := by
  classical
  exact LinearMap.lsum ℝ E ℝ (fun i => (f i).toLinearMap)

@[simp] theorem orthogonalBranchSum_apply
    (f : (i : ι) → E i →ₗᵢ[ℝ] V) (x : (i : ι) → E i) :
    orthogonalBranchSum f x = ∑ i, f i (x i) := by
  simp [orthogonalBranchSum, LinearMap.lsum_apply]

theorem orthogonalBranchSum_range
    (f : (i : ι) → E i →ₗᵢ[ℝ] V) :
    LinearMap.range (orthogonalBranchSum f) =
      ⨆ i, LinearMap.range (f i).toLinearMap := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [orthogonalBranchSum_apply]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup
      (fun j => LinearMap.range (f j).toLinearMap) i)
      ⟨x i, rfl⟩
  · apply iSup_le
    intro i
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single i x, ?_⟩
    exact LinearMap.lsum_piSingle ℝ E ℝ
      (fun j => (f j).toLinearMap) i x

theorem orthogonalBranchSum_injective
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0) :
    Function.Injective (orthogonalBranchSum f) := by
  classical
  intro x y heq
  let z : (i : ι) → E i := x - y
  have hz : orthogonalBranchSum f z = 0 := by
    dsimp [z]
    rw [map_sub, heq, sub_self]
  apply funext
  intro i
  have hsingle :
      (∑ j : ι, ⟪f i (z i), f j (z j)⟫_ℝ) =
        ⟪f i (z i), f i (z i)⟫_ℝ := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact horth i j (Ne.symm hji) (z i) (z j)
    · simp
  have hinner : ⟪f i (z i), f i (z i)⟫_ℝ = 0 := by
    calc
      ⟪f i (z i), f i (z i)⟫_ℝ =
          ∑ j : ι, ⟪f i (z i), f j (z j)⟫_ℝ := hsingle.symm
      _ = ⟪f i (z i), orthogonalBranchSum f z⟫_ℝ := by
        rw [orthogonalBranchSum_apply, inner_sum]
      _ = 0 := by rw [hz, inner_zero_right]
  have hzi : z i = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
    calc
      ⟪z i, z i⟫_ℝ = ⟪f i (z i), f i (z i)⟫_ℝ :=
        ((f i).inner_map_map (z i) (z i)).symm
      _ = 0 := hinner
  change x i - y i = 0 at hzi
  exact sub_eq_zero.mp hzi

theorem orthogonalBranch_iSup_range_eq_top
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i)) :
    (⨆ i, LinearMap.range (f i).toLinearMap) =
      (⊤ : Submodule ℝ V) := by
  rw [← orthogonalBranchSum_range]
  apply Submodule.eq_top_of_finrank_eq
  calc
    Module.finrank ℝ (LinearMap.range (orthogonalBranchSum f)) =
        Module.finrank ℝ ((i : ι) → E i) :=
      LinearMap.finrank_range_of_inj
        (orthogonalBranchSum_injective f horth)
    _ = ∑ i : ι, Module.finrank ℝ (E i) :=
      Module.finrank_pi_fintype ℝ
    _ = Module.finrank ℝ V := hdim.symm

theorem orthogonalBranch_family
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0) :
    OrthogonalFamily ℝ
      (fun i => LinearMap.range (f i).toLinearMap)
      (fun i => (LinearMap.range (f i).toLinearMap).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro i j hij
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact horth i j hij p q

theorem orthogonalBranch_sum_projection
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (x : V) :
    (∑ i : ι, (LinearMap.range (f i).toLinearMap).starProjection x) = x := by
  apply (orthogonalBranch_family f horth).sum_projection_of_mem_iSup
  rw [orthogonalBranch_iSup_range_eq_top f horth hdim]
  trivial

theorem orthogonalBranch_mem_range_iff
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (i : ι) (x : V) :
    x ∈ LinearMap.range (f i).toLinearMap ↔
      ∀ j : ι, j ≠ i → ∀ y : E j, ⟪x, f j y⟫_ℝ = 0 := by
  classical
  constructor
  · rintro ⟨p, rfl⟩ j hji y
    exact horth i j (Ne.symm hji) p y
  · intro hx
    have hzero : ∀ j : ι, j ≠ i →
        (LinearMap.range (f j).toLinearMap).starProjection x = 0 := by
      intro j hji
      apply (Submodule.starProjection_apply_eq_zero_iff
        (LinearMap.range (f j).toLinearMap)).mpr
      apply ((LinearMap.range (f j).toLinearMap).mem_orthogonal' x).mpr
      rintro _ ⟨y, rfl⟩
      exact hx j hji y
    have hsum := orthogonalBranch_sum_projection f horth hdim x
    have hsingle :
        (∑ j : ι,
          (LinearMap.range (f j).toLinearMap).starProjection x) =
          (LinearMap.range (f i).toLinearMap).starProjection x := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hzero j hji
      · simp
    rw [hsingle] at hsum
    rw [← hsum]
    exact Submodule.starProjection_apply_mem _ x

theorem orthogonalBranch_mem_range_of_orthogonal
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (i : ι) (x : V)
    (hx : ∀ j : ι, j ≠ i → ∀ y : E j, ⟪x, f j y⟫_ℝ = 0) :
    x ∈ LinearMap.range (f i).toLinearMap :=
  (orthogonalBranch_mem_range_iff f horth hdim i x).mpr hx

end HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness

end

section

set_option autoImplicit false

namespace HigherYoungAllRankWeylBranchingRowDifference

def adjacentRowDifference {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i j =>
    Fin.lastCases (M (Fin.last r) j)
      (fun k : Fin r => M k.castSucc j - M k.succ j) i

@[simp] theorem adjacentRowDifference_castSucc
    {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (i : Fin r) (j : Fin (r + 1)) :
    adjacentRowDifference M i.castSucc j =
      M i.castSucc j - M i.succ j := by
  simp [adjacentRowDifference]

@[simp] theorem adjacentRowDifference_last
    {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (j : Fin (r + 1)) :
    adjacentRowDifference M (Fin.last r) j = M (Fin.last r) j := by
  simp [adjacentRowDifference]

theorem det_adjacentRowDifference {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    (adjacentRowDifference M).det = M.det := by
  let e : Equiv.Perm (Fin (r + 1)) := Fin.revPerm
  have hdet : (M.submatrix e e).det =
      ((adjacentRowDifference M).submatrix e e).det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred
      (fun _ : Fin r => (1 : R))
    · intro j
      simp [adjacentRowDifference, e]
    · intro i j
      change M (Fin.rev i.succ) (Fin.rev j) =
        adjacentRowDifference M (Fin.rev i.succ) (Fin.rev j) +
          1 * M (Fin.rev i.castSucc) (Fin.rev j)
      rw [Fin.rev_succ, Fin.rev_castSucc]
      simp [adjacentRowDifference]
  simpa [e] using hdet.symm

end HigherYoungAllRankWeylBranchingRowDifference

namespace HigherHarmonicYoung.BranchingDimension

def branchLower {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : ℕ :=
  Fin.lastCases 0 (fun j : Fin r => lam j.succ) i

@[simp] theorem branchLower_castSucc {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin r) :
    branchLower lam i.castSucc = lam i.succ := by
  simp [branchLower]

@[simp] theorem branchLower_last {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    branchLower lam (Fin.last r) = 0 := by
  simp [branchLower]

def fullBranchWeightProductEquiv {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    FullBranchWeight lam ≃
      (∀ i : Fin (r + 1),
        {x : Fin (lam i + 1) // branchLower lam i ≤ x.val}) where
  toFun mu i := ⟨mu.val i, by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using mu.property j⟩
  invFun x := ⟨fun i => (x i).val, by
    intro i
    simpa using (x i.castSucc).property⟩
  left_inv mu := by
    apply Subtype.ext
    rfl
  right_inv x := by
    funext i
    apply Subtype.ext
    rfl

end HigherHarmonicYoung.BranchingDimension

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankWeylBranchingDeterminantSum

open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingRowDifference

theorem det_rowSum_eq_sum_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (row : ∀ i, κ i → ι → R) :
    Matrix.det (fun i j => ∑ a : κ i, row i a j) =
      ∑ a : (∀ i, κ i),
        Matrix.det (fun i j => row i (a i) j) := by
  change Matrix.detRowAlternating (fun i j => ∑ a : κ i, row i a j) =
    ∑ a : (∀ i, κ i), Matrix.detRowAlternating (fun i j => row i (a i) j)
  have hrows :
      (fun i => ∑ a : κ i, row i a) =
        (fun i j => ∑ a : κ i, row i a j) := by
    funext i j
    simp
  rw [← hrows]
  exact
    (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap.map_sum row

theorem sum_det_eq_det_rowSum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (row : ∀ i, κ i → ι → R) :
    (∑ a : (∀ i, κ i),
        Matrix.det (fun i j => row i (a i) j)) =
      Matrix.det (fun i j => ∑ a : κ i, row i a j) :=
  (det_rowSum_eq_sum_det row).symm

def branchJacobiTrudiRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1))
    (x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val})
    (j : Fin (r + 1)) : ℤ :=
  orthogonalCompleteSymmetricCoefficient n
      ((x.val.val : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
    orthogonalCompleteSymmetricCoefficient n
      ((x.val.val : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2)

theorem sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (∑ mu : FullBranchWeight lam,
      orthogonalJacobiTrudiDimension n (fullBranchSignature mu)) =
      Matrix.det (fun i j =>
        ∑ x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val},
          branchJacobiTrudiRow n lam i x j) := by
  classical
  let row : ∀ i : Fin (r + 1),
      {a : Fin (lam i + 1) // branchLower lam i ≤ a.val} →
        Fin (r + 1) → ℤ :=
    branchJacobiTrudiRow n lam
  calc
    (∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension n (fullBranchSignature mu)) =
      ∑ x : (∀ i : Fin (r + 1),
          {a : Fin (lam i + 1) // branchLower lam i ≤ a.val}),
        Matrix.det (fun i j => row i (x i) j) := by
      rw [← (fullBranchWeightProductEquiv lam).sum_comp]
      apply Finset.sum_congr rfl
      intro mu _
      unfold orthogonalJacobiTrudiDimension orthogonalJacobiTrudiMatrix
      congr 1
    _ = Matrix.det (fun i j => ∑ x, row i x j) :=
      sum_det_eq_det_rowSum row
    _ = _ := rfl

theorem orthogonalJacobiTrudiDimension_eq_branchSum_of_rowSum
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hrow : ∀ (i j : Fin (r + 1)),
      (∑ x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val},
        branchJacobiTrudiRow (n - 1) lam i x j) =
        adjacentRowDifference (orthogonalJacobiTrudiMatrix n lam) i j) :
    orthogonalJacobiTrudiDimension n lam =
      ∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) := by
  calc
    orthogonalJacobiTrudiDimension n lam =
        Matrix.det (adjacentRowDifference
          (orthogonalJacobiTrudiMatrix n lam)) := by
      exact (det_adjacentRowDifference
        (orthogonalJacobiTrudiMatrix n lam)).symm
    _ = Matrix.det (fun i j =>
        ∑ x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val},
          branchJacobiTrudiRow (n - 1) lam i x j) := by
      congr 1
      funext i j
      exact (hrow i j).symm
    _ = _ :=
      (sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
        (n := n - 1) lam).symm

end HigherYoungAllRankWeylBranchingDeterminantSum

namespace HigherYoungOrthogonalBranchCompleteCoefficient

open MetricCodes.Spherical.HigherWeylBinomialDeterminant

theorem orthogonalCompleteSymmetricCoefficient_dimension_sub
    {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    orthogonalCompleteSymmetricCoefficient n k -
        orthogonalCompleteSymmetricCoefficient n (k - 1) =
      orthogonalCompleteSymmetricCoefficient (n - 1) k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    cases m with
    | zero =>
        simp [orthogonalCompleteSymmetricCoefficient]
    | succ m =>
        have hprev : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hprev, orthogonalCompleteSymmetricCoefficient_nat,
          orthogonalCompleteSymmetricCoefficient_nat,
          orthogonalCompleteSymmetricCoefficient_nat]
        have hfirst : n + (m + 1) - 1 = n + m := by omega
        have hthird : n - 1 + (m + 1) - 1 = n + m - 1 := by omega
        rw [hfirst, hthird]
        have hpascal := Nat.choose_succ_succ (n + m - 1) m
        have htop : n + m - 1 + 1 = n + m := by omega
        have hpascal' :
            ((n + m).choose (m + 1) : ℤ) =
              ((n + m - 1).choose m : ℤ) +
                ((n + m - 1).choose (m + 1) : ℤ) := by
          exact_mod_cast (show
            (n + m).choose (m + 1) =
              (n + m - 1).choose m +
                (n + m - 1).choose (m + 1) by
            simpa [Nat.succ_eq_add_one, htop] using hpascal)
        omega
  · have hkneg : k < 0 := lt_of_not_ge hk
    have hkprev : k - 1 < 0 := by omega
    rw [orthogonalCompleteSymmetricCoefficient_of_neg n hkneg,
      orthogonalCompleteSymmetricCoefficient_of_neg n hkprev,
      orthogonalCompleteSymmetricCoefficient_of_neg (n - 1) hkneg]
    rfl

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_range
    {n : ℕ} (hn : 2 ≤ n) (a : ℤ) (q : ℕ) :
    (∑ j ∈ Finset.range q,
      orthogonalCompleteSymmetricCoefficient (n - 1) (a + (j : ℤ))) =
      orthogonalCompleteSymmetricCoefficient n (a + (q : ℤ) - 1) -
        orthogonalCompleteSymmetricCoefficient n (a - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := orthogonalCompleteSymmetricCoefficient_dimension_sub
        hn (a + (q : ℤ))
      push_cast
      have hnext : a + ((q : ℤ) + 1) - 1 = a + (q : ℤ) := by omega
      rw [hnext]
      omega

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_range_add
    {n : ℕ} (hn : 2 ≤ n) (shift : ℤ) (q : ℕ) :
    (∑ j ∈ Finset.range q,
      orthogonalCompleteSymmetricCoefficient (n - 1) ((j : ℤ) + shift)) =
      orthogonalCompleteSymmetricCoefficient n ((q : ℤ) + shift - 1) -
        orthogonalCompleteSymmetricCoefficient n (shift - 1) := by
  simpa [add_comm] using
    orthogonalCompleteSymmetricCoefficient_dimension_sum_range hn shift q

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_Icc
    {n : ℕ} (hn : 2 ≤ n) {L U : ℕ} (hLU : L ≤ U) (shift : ℤ) :
    (∑ k ∈ Finset.Icc L U,
      orthogonalCompleteSymmetricCoefficient (n - 1) ((k : ℤ) + shift)) =
      orthogonalCompleteSymmetricCoefficient n ((U : ℤ) + shift) -
        orthogonalCompleteSymmetricCoefficient n (((L : ℤ) - 1) + shift) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sub _ (show L ≤ U + 1 by omega)]
  rw [orthogonalCompleteSymmetricCoefficient_dimension_sum_range_add hn shift
    (U + 1),
    orthogonalCompleteSymmetricCoefficient_dimension_sum_range_add hn shift L]
  push_cast
  have hupper : (U : ℤ) + 1 + shift - 1 = (U : ℤ) + shift := by omega
  have hlower : (L : ℤ) + shift - 1 = ((L : ℤ) - 1) + shift := by omega
  rw [hupper, hlower]
  ring

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_subtype
    {n : ℕ} (hn : 2 ≤ n) {L U : ℕ} (hLU : L ≤ U) (shift : ℤ) :
    (∑ k : {k : Fin (U + 1) // L ≤ k.val},
      orthogonalCompleteSymmetricCoefficient (n - 1)
        ((k.val.val : ℤ) + shift)) =
      orthogonalCompleteSymmetricCoefficient n ((U : ℤ) + shift) -
        orthogonalCompleteSymmetricCoefficient n (((L : ℤ) - 1) + shift) := by
  classical
  let branchIndex (k : ℕ) (hk : k ∈ Finset.Icc L U) :
      {j : Fin (U + 1) // L ≤ j.val} :=
    ⟨⟨k, by have h := (Finset.mem_Icc.mp hk).2; omega⟩,
      (Finset.mem_Icc.mp hk).1⟩
  have hindex :
      (∑ k ∈ Finset.Icc L U,
        orthogonalCompleteSymmetricCoefficient (n - 1)
          ((k : ℤ) + shift)) =
        ∑ k : {k : Fin (U + 1) // L ≤ k.val},
          orthogonalCompleteSymmetricCoefficient (n - 1)
            ((k.val.val : ℤ) + shift) := by
    apply Finset.sum_bij branchIndex
    · intro k hk
      exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      exact congrArg (fun j : {j : Fin (U + 1) // L ≤ j.val} => j.val.val) heq
    · intro k hk
      have hmem : k.val.val ∈ Finset.Icc L U := by
        apply Finset.mem_Icc.mpr
        exact ⟨k.property, by have h := k.val.isLt; omega⟩
      refine ⟨k.val.val, hmem, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      rfl
    · intro k hk
      rfl
  rw [← hindex]
  exact orthogonalCompleteSymmetricCoefficient_dimension_sum_Icc hn hLU shift

end HigherYoungOrthogonalBranchCompleteCoefficient

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankWeylBranchingRecurrence

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingDeterminantSum
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingRowDifference
open MetricCodes.Spherical.HigherYoungOrthogonalBranchCompleteCoefficient
open MetricCodes.Spherical.HigherWeylAllRankJacobiTrudiWeylEvaluation
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherHierarchy

abbrev OrthogonalBranchCoordinate {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :=
  {a : Fin (lam i + 1) // branchLower lam i ≤ a.val}

def orthogonalBranchRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) (a : OrthogonalBranchCoordinate lam i)
    (j : Fin (r + 1)) : ℤ :=
  orthogonalCompleteSymmetricCoefficient (n - 1)
      ((a.val.val : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
    orthogonalCompleteSymmetricCoefficient (n - 1)
      ((a.val.val : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2)

theorem branchLower_le_of_antitone {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (i : Fin (r + 1)) : branchLower lam i ≤ lam i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp
  · simpa using hdom (Fin.castSucc_le_succ k)

theorem orthogonalBranchRows_eq_adjacentRowDifference_of_interval
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hinterval : ∀ (L U : ℕ), L ≤ U → ∀ shift : ℤ,
      (∑ a : {k : Fin (U + 1) // L ≤ k.val},
        orthogonalCompleteSymmetricCoefficient (n - 1)
          ((a.val.val : ℤ) + shift)) =
        orthogonalCompleteSymmetricCoefficient n
            ((U : ℤ) + shift) -
          orthogonalCompleteSymmetricCoefficient n
            (((L : ℤ) - 1) + shift)) :
    (fun i j =>
      ∑ a : OrthogonalBranchCoordinate lam i,
        orthogonalBranchRow n lam i a j) =
      adjacentRowDifference (orthogonalJacobiTrudiMatrix n lam) := by
  classical
  funext i j
  have hsum (shift : ℤ) :
      (∑ a : OrthogonalBranchCoordinate lam i,
        orthogonalCompleteSymmetricCoefficient (n - 1)
          ((a.val.val : ℤ) + shift)) =
        orthogonalCompleteSymmetricCoefficient n
            ((lam i : ℤ) + shift) -
          orthogonalCompleteSymmetricCoefficient n
            (((branchLower lam i : ℤ) - 1) + shift) :=
    hinterval (branchLower lam i) (lam i)
      (branchLower_le_of_antitone lam hdom i) shift
  have hfirst (a : OrthogonalBranchCoordinate lam i) :
      (a.val.val : ℤ) - (i.val : ℤ) + (j.val : ℤ) =
        (a.val.val : ℤ) + (-(i.val : ℤ) + (j.val : ℤ)) := by omega
  have hsecond (a : OrthogonalBranchCoordinate lam i) :
      (a.val.val : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2 =
        (a.val.val : ℤ) + (-(i.val : ℤ) - (j.val : ℤ) - 2) := by omega
  simp only [orthogonalBranchRow, Finset.sum_sub_distrib]
  simp_rw [hfirst, hsecond]
  rw [hsum (-(i.val : ℤ) + (j.val : ℤ)),
    hsum (-(i.val : ℤ) - (j.val : ℤ) - 2)]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [branchLower_last, adjacentRowDifference_last,
      orthogonalJacobiTrudiMatrix, Fin.val_last, Nat.cast_zero]
    have hj : j.val ≤ r := by have := j.isLt; omega
    have hneg₁ : ((0 : ℤ) - 1) + (-(r : ℤ) + (j.val : ℤ)) < 0 := by
      omega
    have hneg₂ :
        ((0 : ℤ) - 1) + (-(r : ℤ) - (j.val : ℤ) - 2) < 0 := by omega
    rw [orthogonalCompleteSymmetricCoefficient_of_neg n hneg₁,
      orthogonalCompleteSymmetricCoefficient_of_neg n hneg₂]
    simp
    ring_nf
  · simp only [branchLower_castSucc, adjacentRowDifference_castSucc,
      orthogonalJacobiTrudiMatrix]
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring_nf

theorem orthogonalJacobiTrudiDimension_branching_allRank
    {r n : ℕ} (hn : 2 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    orthogonalJacobiTrudiDimension n lam =
      ∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) := by
  have hrows := orthogonalBranchRows_eq_adjacentRowDifference_of_interval
    lam hdom (fun L U hLU shift =>
      orthogonalCompleteSymmetricCoefficient_dimension_sum_subtype
        hn hLU shift)
  apply orthogonalJacobiTrudiDimension_eq_branchSum_of_rowSum lam
  intro i j
  exact congrFun (congrFun hrows i) j

theorem weylBranchingRecurrence_of_jacobiTrudi_branching
    {r n : ℕ} (hn : 2 * r + 5 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hbranch : orthogonalJacobiTrudiDimension n lam =
      ∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu)) :
    WeylBranchingRecurrence n lam := by
  unfold WeylBranchingRecurrence
  calc
    Weyl.dimension n lam =
        (orthogonalJacobiTrudiDimension n lam : ℝ) :=
      (orthogonalJacobiTrudiDimension_eq_weyl (by omega) lam).symm
    _ = (∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) : ℤ) := by
      exact_mod_cast hbranch
    _ = ∑ mu : FullBranchWeight lam,
        (orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) : ℝ) := by
      rw [Int.cast_sum]
    _ = ∑ mu : FullBranchWeight lam,
        Weyl.dimension (n - 1) (fullBranchSignature mu) := by
      apply Finset.sum_congr rfl
      intro mu _
      exact orthogonalJacobiTrudiDimension_eq_weyl (by omega)
        (fullBranchSignature mu)

theorem weylBranchingRecurrence_allRank
    {r n : ℕ} (hn : 2 * r + 5 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    WeylBranchingRecurrence n lam :=
  weylBranchingRecurrence_of_jacobiTrudi_branching hn lam
    (orthogonalJacobiTrudiDimension_branching_allRank (by omega) lam hdom)

end HigherHarmonicYoung.AllRankWeylBranchingRecurrence

namespace HigherYoungAllRankZeroRowRotationEquivariance

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem ambientCoordinateDerivation_zeroRowPolynomial
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    ambientCoordinateDerivation (r := r + 1) a b
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n
        (ambientCoordinateDerivation (r := r) a b p) := by
  rw [ambientCoordinateDerivation_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_zeroRowPolynomial_castSucc,
    pderiv_zeroRowPolynomial_lastRow, mul_zero, add_zero]
  rw [ambientCoordinateDerivation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, zeroRowPolynomial_X]

theorem ambientRotation_zeroRowPolynomial
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    ambientRotation (r := r + 1) a b (zeroRowPolynomial n p) =
      zeroRowPolynomial n (ambientRotation (r := r) a b p) := by
  rw [ambientRotation_apply, ambientRotation_apply, map_sub,
    ambientCoordinateDerivation_zeroRowPolynomial,
    ambientCoordinateDerivation_zeroRowPolynomial]

theorem appendZeroRowIsometryEquiv_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (appendZeroRowIsometryEquiv (n := n) lam).toLinearMap.comp
        (youngAmbientRotation lam a b) =
      (youngAmbientRotation (appendZeroWeight lam) a b).comp
        (appendZeroRowIsometryEquiv (n := n) lam).toLinearMap := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact (ambientRotation_zeroRowPolynomial a b
    (p : PolynomialSpace r n)).symm

theorem appendZeroRowIsometryEquiv_symm_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (appendZeroRowIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (youngAmbientRotation (appendZeroWeight lam) a b) =
      (youngAmbientRotation lam a b).comp
        (appendZeroRowIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply LinearMap.ext
  intro p
  have h := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_rotation_intertwine lam a b)
    ((appendZeroRowIsometryEquiv (n := n) lam).symm p)
  have hp := congrArg
    (appendZeroRowIsometryEquiv (n := n) lam).symm h
  simpa using hp.symm

end HigherYoungAllRankZeroRowRotationEquivariance

namespace HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankActualBranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankWeylBranchingRecurrence
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem fullBranchSignature_interlaces_appendZeroWeight
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (mu : FullBranchWeight lam) :
    Interlaces (appendZeroWeight lam) (fullBranchSignature mu) := by
  intro i
  constructor
  · simpa only [appendZeroWeight_castSucc] using
      fullBranchSignature_le mu i
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa only [← Fin.castSucc_succ, appendZeroWeight_castSucc] using
        fullBranchSignature_succ_le mu j

theorem fullBranchSignature_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective
      (fullBranchSignature (lam := lam)) := by
  intro mu nu h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun h i

def canonicalFullBranchFibre {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (mu : FullBranchWeight lam) :
    HarmonicYoungSpace (n := n - 1) (fullBranchSignature mu) →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) lam := by
  cases n with
  | zero => omega
  | succ n =>
      let h := fullBranchSignature_interlaces_appendZeroWeight lam mu
      let hgram : PositiveGelfandTsetlinFischerGram (n := n)
          (appendZeroWeight lam) (fullBranchSignature mu) h :=
        positiveGelfandTsetlinFischerGram (by omega)
          (appendZeroWeight lam) (fullBranchSignature mu) h
      exact
        ((appendZeroRowIsometryEquiv (n := n + 1) lam).symm.toLinearIsometry).comp
          (canonicalGelfandTsetlinFibre
            (appendZeroWeight lam) (fullBranchSignature mu) h hgram)

theorem canonicalFullBranchFibre_rotation_intertwine {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam) (a b : Fin n) :
    (canonicalFullBranchFibre lam hn mu).toLinearMap.comp
        (youngAmbientRotation (fullBranchSignature mu) a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp
        (canonicalFullBranchFibre lam hn mu).toLinearMap := by
  let h := fullBranchSignature_interlaces_appendZeroWeight lam mu
  let hgram : PositiveGelfandTsetlinFischerGram (n := n)
      (appendZeroWeight lam) (fullBranchSignature mu) h :=
    positiveGelfandTsetlinFischerGram (by omega)
      (appendZeroWeight lam) (fullBranchSignature mu) h
  let B := canonicalGelfandTsetlinFibre
    (appendZeroWeight lam) (fullBranchSignature mu) h hgram
  let Z := (appendZeroRowIsometryEquiv
    (n := n + 1) lam).symm.toLinearIsometry
  have hB := canonicalGelfandTsetlinFibre_rotation_intertwine
    (appendZeroWeight lam) (fullBranchSignature mu) h hgram a b
  have hZ := appendZeroRowIsometryEquiv_symm_rotation_intertwine
    lam a.castSucc b.castSucc
  apply LinearMap.ext
  intro p
  change Z (B (youngAmbientRotation (fullBranchSignature mu) a b p)) =
    youngAmbientRotation lam a.castSucc b.castSucc (Z (B p))
  have hBp := LinearMap.congr_fun hB p
  have hZp := LinearMap.congr_fun hZ (B p)
  exact (congrArg Z hBp).trans hZp

theorem canonicalFullBranchFibre_orthogonal {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (mu nu : FullBranchWeight lam) (hne : mu ≠ nu)
    (p : HarmonicYoungSpace
      (n := n - 1) (fullBranchSignature mu))
    (q : HarmonicYoungSpace
      (n := n - 1) (fullBranchSignature nu)) :
    ⟪canonicalFullBranchFibre lam hn mu p,
      canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0 := by
  cases n with
  | zero => omega
  | succ n =>
      let hmu := fullBranchSignature_interlaces_appendZeroWeight lam mu
      let hnu := fullBranchSignature_interlaces_appendZeroWeight lam nu
      let hmuGram : PositiveGelfandTsetlinFischerGram (n := n)
          (appendZeroWeight lam) (fullBranchSignature mu) hmu :=
        positiveGelfandTsetlinFischerGram (by omega)
          (appendZeroWeight lam) (fullBranchSignature mu) hmu
      let hnuGram : PositiveGelfandTsetlinFischerGram (n := n)
          (appendZeroWeight lam) (fullBranchSignature nu) hnu :=
        positiveGelfandTsetlinFischerGram (by omega)
          (appendZeroWeight lam) (fullBranchSignature nu) hnu
      let Z := (appendZeroRowIsometryEquiv
        (n := n + 1) lam).symm.toLinearIsometry
      let Bmu := canonicalGelfandTsetlinFibre
        (appendZeroWeight lam) (fullBranchSignature mu) hmu hmuGram
      let Bnu := canonicalGelfandTsetlinFibre
        (appendZeroWeight lam) (fullBranchSignature nu) hnu hnuGram
      change ⟪Z (Bmu p), Z (Bnu q)⟫_ℝ = 0
      calc
        ⟪Z (Bmu p), Z (Bnu q)⟫_ℝ = ⟪Bmu p, Bnu q⟫_ℝ :=
          Z.inner_map_map (Bmu p) (Bnu q)
        _ = 0 := canonicalGelfandTsetlinFibre_inner_eq_zero_of_signature_ne
          (by omega) (appendZeroWeight lam)
          (fullBranchSignature mu) (fullBranchSignature nu)
          hmu hnu hmuGram hnuGram
          (fun heq => hne (fullBranchSignature_injective lam heq)) p q

theorem canonicalFullBranch_finrank_sum {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) (hbranch : WeylBranchingRecurrence n lam) :
    Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) =
      ∑ mu : FullBranchWeight lam,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n - 1) (fullBranchSignature mu)) :=
  finrank_harmonicYoung_eq_sum_fullBranch_of_weylBranching
    lam hn hdom hbranch

theorem canonicalFullBranch_finrank_sum_allRank {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) :
    Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) =
      ∑ mu : FullBranchWeight lam,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n - 1) (fullBranchSignature mu)) :=
  canonicalFullBranch_finrank_sum lam hn hdom
    (weylBranchingRecurrence_allRank hn lam hdom)

theorem canonicalFullBranch_iSup_range_eq_top_allRank {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam)
    (horth : ∀ (mu nu : FullBranchWeight lam), mu ≠ nu →
      ∀ (p : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature mu))
        (q : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature nu)),
        ⟪canonicalFullBranchFibre lam hn mu p,
          canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (canonicalFullBranchFibre lam hn mu).toLinearMap) =
        ⊤ :=
  orthogonalBranch_iSup_range_eq_top (canonicalFullBranchFibre lam hn)
    horth (canonicalFullBranch_finrank_sum_allRank lam hn hdom)

theorem canonicalFullBranch_iSup_range_eq_top_unconditional {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (canonicalFullBranchFibre lam hn mu).toLinearMap) =
        ⊤ :=
  canonicalFullBranch_iSup_range_eq_top_allRank lam hn hdom
    (canonicalFullBranchFibre_orthogonal lam hn)

theorem canonicalFullBranch_sum_projection {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) (x : HarmonicYoungSpace (n := n) lam) :
    (∑ mu : FullBranchWeight lam,
      (LinearMap.range
        (canonicalFullBranchFibre lam hn mu).toLinearMap).starProjection x) =
      x :=
  orthogonalBranch_sum_projection (canonicalFullBranchFibre lam hn)
    (canonicalFullBranchFibre_orthogonal lam hn)
    (canonicalFullBranch_finrank_sum_allRank lam hn hdom) x

theorem canonicalFullBranch_mem_range_of_orthogonal_allRank {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam)
    (horth : ∀ (mu nu : FullBranchWeight lam), mu ≠ nu →
      ∀ (p : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature mu))
        (q : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature nu)),
        ⟪canonicalFullBranchFibre lam hn mu p,
          canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0)
    (mu : FullBranchWeight lam) (x : HarmonicYoungSpace (n := n) lam)
    (hx : ∀ (nu : FullBranchWeight lam), nu ≠ mu →
      ∀ q : HarmonicYoungSpace
        (n := n - 1) (fullBranchSignature nu),
        ⟪x, canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0) :
    x ∈ LinearMap.range (canonicalFullBranchFibre lam hn mu).toLinearMap :=
  orthogonalBranch_mem_range_of_orthogonal (canonicalFullBranchFibre lam hn)
    horth (canonicalFullBranch_finrank_sum_allRank lam hn hdom) mu x hx

end HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankGTProjectedLowerRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranchRotationIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherRepresentationGraph

theorem euclideanAmbientRotation_castSucc_last {n : ℕ}
    (a b : Fin n) :
    euclideanAmbientRotation a.castSucc b.castSucc
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) = 0 := by
  simp [euclideanAmbientRotation_apply, EuclideanSpace.basisFun_apply,
    Fin.castSucc_ne_last, ne_eq]

theorem projectedCoordinateLower_fixedAxis_rotation_intertwine
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (a b : Fin n) :
    (projectedCoordinateLower low high hdeg row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).comp
        (youngAmbientRotation high a.castSucc b.castSucc) =
      (youngAmbientRotation low a.castSucc b.castSucc).comp
        (projectedCoordinateLower low high hdeg row
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))) := by
  apply LinearMap.ext
  intro p
  have h := projectedCoordinateLower_rotation low high hdeg row
    a.castSucc b.castSucc
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) p
  rw [euclideanAmbientRotation_castSucc_last] at h
  have hzero : projectedCoordinateLower low high hdeg row 0 p = 0 :=
    map_zero (projectedCoordinateLowerAxis low high hdeg row p)
  rw [hzero, zero_add] at h
  exact h.symm

end HigherYoungAllRankGTProjectedLowerRange

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankSelectedBranchSignature

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem fullBranch_eq_selected_iff_signature_eq_appendZeroWeight
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (nu : FullBranchWeight lam) :
    nu = fullBranchOfInterlaces mu h ↔
      fullBranchSignature nu = appendZeroWeight mu := by
  constructor
  · intro hnu
    rw [hnu, fullBranchOfInterlaces_signature_eq_appendZeroWeight]
  · intro hnu
    apply Subtype.ext
    funext i
    apply Fin.ext
    change fullBranchSignature nu i =
      fullBranchSignature (fullBranchOfInterlaces mu h) i
    rw [fullBranchOfInterlaces_signature_eq_appendZeroWeight]
    exact congrFun hnu i

theorem fullBranch_ne_selected_iff_signature_ne_appendZeroWeight
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (nu : FullBranchWeight lam) :
    nu ≠ fullBranchOfInterlaces mu h ↔
      fullBranchSignature nu ≠ appendZeroWeight mu := by
  exact not_congr
    (fullBranch_eq_selected_iff_signature_eq_appendZeroWeight mu h nu)

end HigherYoungAllRankSelectedBranchSignature

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTProjectedLowerRange
open MetricCodes.Spherical.HigherYoungAllRankSelectedBranchSignature
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def canonicalBranchProjectedLowerCrossGram
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low) :
    HarmonicYoungSpace (n := n) (appendZeroWeight mu) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu) :=
  (canonicalFullBranchFibre low hn nu).toLinearMap.adjoint.comp
    ((projectedCoordinateLower low high hdeg row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).comp
      ((canonicalGelfandTsetlinFibre high mu hhigh
        (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
          high mu hhigh)).toLinearMap.comp
        (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap))

theorem canonicalBranchProjectedLowerCrossGram_rotation_intertwine
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low) (a b : Fin n) :
    (canonicalBranchProjectedLowerCrossGram
      low high mu hlow hhigh hdeg row hn nu).comp
        (youngAmbientRotation (appendZeroWeight mu) a b) =
      (youngAmbientRotation (fullBranchSignature nu) a b).comp
        (canonicalBranchProjectedLowerCrossGram
          low high mu hlow hhigh hdeg row hn nu) := by
  let F := (canonicalFullBranchFibre low hn nu).toLinearMap
  let H := (canonicalGelfandTsetlinFibre high mu hhigh
    (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
      high mu hhigh)).toLinearMap
  let Z := (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap
  let D := projectedCoordinateLower low high hdeg row
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
  change (F.adjoint.comp (D.comp (H.comp Z))).comp
      (youngAmbientRotation (appendZeroWeight mu) a b) =
    (youngAmbientRotation (fullBranchSignature nu) a b).comp
      (F.adjoint.comp (D.comp (H.comp Z)))
  apply crossGram_intertwines_of_skew F (D.comp (H.comp Z))
    (youngAmbientRotation (fullBranchSignature nu) a b)
    (youngAmbientRotation (appendZeroWeight mu) a b)
    (youngAmbientRotation low a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
    (youngAmbientRotation_adjoint low a.castSucc b.castSucc)
    (canonicalFullBranchFibre_rotation_intertwine low hn nu a b)
  apply LinearMap.ext
  intro p
  change D (H (Z (youngAmbientRotation (appendZeroWeight mu) a b p))) =
    youngAmbientRotation low a.castSucc b.castSucc (D (H (Z p)))
  have hZ := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine mu a b) p
  have hH := LinearMap.congr_fun
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      high mu hhigh
      (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
        high mu hhigh) a b) (Z p)
  have hD := LinearMap.congr_fun
    (projectedCoordinateLower_fixedAxis_rotation_intertwine
      low high hdeg row a b) (H (Z p))
  exact (congrArg (fun q => D (H q)) hZ).trans
    ((congrArg D hH).trans hD)

theorem canonicalBranchProjectedLowerCrossGram_eq_zero_of_ne_selected
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low)
    (hne : nu ≠ fullBranchOfInterlaces mu hlow) :
    canonicalBranchProjectedLowerCrossGram
      low high mu hlow hhigh hdeg row hn nu = 0 := by
  have hsignature : appendZeroWeight mu ≠ fullBranchSignature nu :=
    Ne.symm
      ((fullBranch_ne_selected_iff_signature_ne_appendZeroWeight
        mu hlow nu).mp hne)
  have hdom : Antitone (appendZeroWeight mu) := by
    have h := fullBranchSignature_antitone
      (fullBranchOfInterlaces mu hlow)
    rwa [fullBranchOfInterlaces_signature_eq_appendZeroWeight mu hlow] at h
  exact youngRotationIntertwiner_eq_zero_of_signature_ne
    (by omega) (appendZeroWeight mu) (fullBranchSignature nu)
    hdom hsignature
    (canonicalBranchProjectedLowerCrossGram
      low high mu hlow hhigh hdeg row hn nu)
    (canonicalBranchProjectedLowerCrossGram_rotation_intertwine
      low high mu hlow hhigh hdeg row hn nu)

theorem canonicalBranchProjectedLower_orthogonal_of_ne_selected
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low)
    (hne : nu ≠ fullBranchOfInterlaces mu hlow)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪projectedCoordinateLower low high hdeg row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (canonicalGelfandTsetlinFibre high mu hhigh
          (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
            high mu hhigh) p),
      canonicalFullBranchFibre low hn nu q⟫_ℝ = 0 := by
  let F := (canonicalFullBranchFibre low hn nu).toLinearMap
  let H := (canonicalGelfandTsetlinFibre high mu hhigh
    (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
      high mu hhigh)).toLinearMap
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  let D := projectedCoordinateLower low high hdeg row
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
  have hzero := LinearMap.congr_fun
    (canonicalBranchProjectedLowerCrossGram_eq_zero_of_ne_selected
      low high mu hlow hhigh hdeg row hn nu hne) (Z p)
  change ⟪D (H p), F q⟫_ℝ = 0
  calc
    ⟪D (H p), F q⟫_ℝ = ⟪F.adjoint (D (H p)), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left F q (D (H p))).symm
    _ = 0 := by
      change ⟪F.adjoint (D (H p)), q⟫_ℝ = 0
      have hz : F.adjoint (D (H p)) = 0 := by
        change F.adjoint (D (H (Z.symm (Z p)))) = 0 at hzero
        simpa using hzero
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

end HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankCanonicalGTFullCrossOrthogonality

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankSelectedBranchSignature
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def canonicalGelfandTsetlinFullBranchCrossGram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam) :
    HarmonicYoungSpace (n := n) (appendZeroWeight mu) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu) :=
  (canonicalFullBranchFibre lam hn nu).toLinearMap.adjoint.comp
    ((canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap.comp
      (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap)

theorem canonicalGelfandTsetlinFullBranchCrossGram_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam) (a b : Fin n) :
    (canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu).comp
        (youngAmbientRotation (appendZeroWeight mu) a b) =
      (youngAmbientRotation (fullBranchSignature nu) a b).comp
        (canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu) := by
  let F := (canonicalFullBranchFibre lam hn nu).toLinearMap
  let G := (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap
  let Z := (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap
  change (F.adjoint.comp (G.comp Z)).comp
      (youngAmbientRotation (appendZeroWeight mu) a b) =
    (youngAmbientRotation (fullBranchSignature nu) a b).comp
      (F.adjoint.comp (G.comp Z))
  apply crossGram_intertwines_of_skew F (G.comp Z)
    (youngAmbientRotation (fullBranchSignature nu) a b)
    (youngAmbientRotation (appendZeroWeight mu) a b)
    (youngAmbientRotation lam a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
    (youngAmbientRotation_adjoint lam a.castSucc b.castSucc)
    (canonicalFullBranchFibre_rotation_intertwine lam hn nu a b)
  apply LinearMap.ext
  intro p
  change G (Z (youngAmbientRotation (appendZeroWeight mu) a b p)) =
    youngAmbientRotation lam a.castSucc b.castSucc (G (Z p))
  have hZ := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine mu a b) p
  have hG := LinearMap.congr_fun
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam mu h hgram a b) (Z p)
  exact (congrArg G hZ).trans hG

theorem canonicalGelfandTsetlinFullBranchCrossGram_eq_zero_of_ne_selected
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam)
    (hne : nu ≠ fullBranchOfInterlaces mu h) :
    canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu = 0 := by
  have hsignature : appendZeroWeight mu ≠ fullBranchSignature nu :=
    Ne.symm
      ((fullBranch_ne_selected_iff_signature_ne_appendZeroWeight
        mu h nu).mp hne)
  have hdom : Antitone (appendZeroWeight mu) := by
    have hfull := fullBranchSignature_antitone
      (fullBranchOfInterlaces mu h)
    rwa [fullBranchOfInterlaces_signature_eq_appendZeroWeight mu h] at hfull
  exact youngRotationIntertwiner_eq_zero_of_signature_ne
    (by omega) (appendZeroWeight mu) (fullBranchSignature nu)
    hdom hsignature
    (canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu)
    (canonicalGelfandTsetlinFullBranchCrossGram_rotation_intertwine
      lam mu h hn hgram nu)

theorem canonicalGelfandTsetlinFibre_fullBranch_orthogonal_of_ne_selected
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam)
    (hne : nu ≠ fullBranchOfInterlaces mu h)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪canonicalGelfandTsetlinFibre lam mu h hgram p,
      canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0 := by
  let F := (canonicalFullBranchFibre lam hn nu).toLinearMap
  let G := (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  have hzero := LinearMap.congr_fun
    (canonicalGelfandTsetlinFullBranchCrossGram_eq_zero_of_ne_selected
      lam mu h hn hgram nu hne) (Z p)
  change ⟪G p, F q⟫_ℝ = 0
  calc
    ⟪G p, F q⟫_ℝ = ⟪F.adjoint (G p), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left F q (G p)).symm
    _ = 0 := by
      have hz : F.adjoint (G p) = 0 := by
        change F.adjoint (G (Z.symm (Z p))) = 0 at hzero
        simpa only [LinearIsometryEquiv.symm_apply_apply] using hzero
      rw [hz]
      exact inner_zero_left q

end HigherYoungAllRankCanonicalGTFullCrossOrthogonality

namespace HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange

open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGTFullCrossOrthogonality
open MetricCodes.Spherical.ThreeRowYoungBranching

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

variable {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem orthogonalBranch_range_eq_of_cross_orthogonal
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (g : F →ₗᵢ[ℝ] V) (i : ι)
    (hcross : ∀ j : ι, j ≠ i →
      ∀ p : F, ∀ q : E j, ⟪g p, f j q⟫_ℝ = 0)
    (heqdim : Module.finrank ℝ F = Module.finrank ℝ (E i)) :
    LinearMap.range g.toLinearMap =
      LinearMap.range (f i).toLinearMap := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨p, rfl⟩
    apply orthogonalBranch_mem_range_of_orthogonal f horth hdim i (g p)
    intro j hji q
    exact hcross j hji p q
  · calc
      Module.finrank ℝ (LinearMap.range g.toLinearMap) =
          Module.finrank ℝ F :=
        LinearMap.finrank_range_of_inj g.injective
      _ = Module.finrank ℝ (E i) := heqdim
      _ = Module.finrank ℝ (LinearMap.range (f i).toLinearMap) :=
        (LinearMap.finrank_range_of_inj (f i).injective).symm

theorem orthogonalBranch_range_eq_of_cross_orthogonal_of_equiv
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (g : F →ₗᵢ[ℝ] V) (i : ι)
    (hcross : ∀ j : ι, j ≠ i →
      ∀ p : F, ∀ q : E j, ⟪g p, f j q⟫_ℝ = 0)
    (e : F ≃ₗᵢ[ℝ] E i) :
    LinearMap.range g.toLinearMap =
      LinearMap.range (f i).toLinearMap :=
  orthogonalBranch_range_eq_of_cross_orthogonal f horth hdim g i hcross
    e.toLinearEquiv.finrank_eq

theorem canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1) (hdom : Antitone lam)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    LinearMap.range (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap =
      LinearMap.range
        (canonicalFullBranchFibre lam hn
          (fullBranchOfInterlaces mu h)).toLinearMap := by
  apply orthogonalBranch_range_eq_of_cross_orthogonal
    (canonicalFullBranchFibre lam hn)
    (canonicalFullBranchFibre_orthogonal lam hn)
    (canonicalFullBranch_finrank_sum_allRank lam hn hdom)
    (canonicalGelfandTsetlinFibre lam mu h hgram)
    (fullBranchOfInterlaces mu h)
  · intro nu hne p q
    exact canonicalGelfandTsetlinFibre_fullBranch_orthogonal_of_ne_selected
      lam mu h hn hgram nu hne p q
  · rw [fullBranchOfInterlaces_signature_eq_appendZeroWeight mu h]
    exact (finrank_harmonicYoung_appendZero_eq mu).symm

end HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange

namespace HigherYoungAllRankCanonicalBoxReverseRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisAssembly
open MetricCodes.Spherical.HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

theorem canonicalBoxReverseAxisRange_of_strongStable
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
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row) :
    CanonicalBoxReverseAxisRange
      a b hstable hgram low high row hrow := by
  let lam := boxSignature (m := m) a (n + 1) low
  let highLam := boxSignature (m := m) a (n + 1) high
  let mu := Weyl.flooredWeight b (n + 1)
  let hlow : Interlaces lam mu := boxSignature_interlaces a b hstable low
  let hhigh : Interlaces highLam mu :=
    boxSignature_interlaces a b hstable high
  let selected : FullBranchWeight lam := fullBranchOfInterlaces mu hlow
  have hdom : Antitone lam := hlow.antitone_ambient
  have hdeg : (∑ i, highLam i) = (∑ i, lam i) + 1 := by
    change (∑ i, boxSignature (m := m) a (n + 1) high i) =
      (∑ i, boxSignature (m := m) a (n + 1) low i) + 1
    rw [hrow]
    exact sum_raiseWeight (boxSignature (m := m) a (n + 1) low) row
  have hrange :
      LinearMap.range
        (canonicalBoxGelfandTsetlinFibre a b hstable hgram low).toLinearMap =
        LinearMap.range
          (canonicalFullBranchFibre lam hnstrong selected).toLinearMap := by
    change LinearMap.range
        (canonicalGelfandTsetlinFibre lam mu hlow (hgram low)).toLinearMap = _
    exact canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
      lam mu hlow hnstrong hdom (hgram low)
  intro p
  rw [hrange]
  apply canonicalFullBranch_mem_range_of_orthogonal_allRank
    lam hnstrong hdom
    (canonicalFullBranchFibre_orthogonal lam hnstrong) selected
  intro nu hnu q
  rw [boxAxis_succ_val_eq_basisFun]
  exact canonicalBranchProjectedLower_orthogonal_of_ne_selected
    lam highLam mu hlow hhigh hdeg row hnstrong nu hnu p q

end HigherYoungAllRankCanonicalBoxReverseRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankActualFischerGramRecurrence

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalForwardAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowBaseAxisChannel
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowUnconditionalBranch
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherRepresentationGraph

theorem canonicalGelfandTsetlinFischerGram_adjacent_of_projectedLower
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
    (hcartan : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateLower low (raiseWeight low row)
          (sum_raiseWeight low row) row
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
          (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
            (reverseInterlacingHarmonicBranch low mu hlow p)) =
        (arbitraryRowAxialLowerScalar low row *
          internalRowLowerGramScalar (raiseWeight low row) row *
          plusProbability (n + 1) low mu row) •
          reverseInterlacingHarmonicBranch low mu hlow p)
    (p : HarmonicYoungSpace (n := n) mu) (hp : p ≠ 0) :
    canonicalGelfandTsetlinFischerGram
        (raiseWeight low row) mu hhigh hhighGram =
      arbitraryRowAxialLowerScalar low row ^ 2 *
        internalRowLowerGramScalar (raiseWeight low row) row *
        canonicalGelfandTsetlinFischerGram low mu hlow hlowGram *
        plusProbability (n + 1) low mu row := by
  have hraise := arbitraryRowSameAxisHarmonicRaise_reverseBranch_eq_of_pathExchange
    low mu row hlow hhigh hdom 1 (by simpa using hexchange) p
  simp only [one_smul] at hraise
  have hforward :=
    projectedCoordinateRaise_reverseInterlacingHarmonicBranch_eq_of_pathExchange
      low mu row hlow hhigh hdom 1 (by simpa using hexchange) p
  simp only [mul_one] at hforward
  have hlower := hcartan p
  rw [hraise] at hlower
  have hactual := projectedCoordinateRaise_inner
    (raiseWeight low row) low (sum_raiseWeight low row) row
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
    (reverseInterlacingHarmonicBranch low mu hlow p)
    (reverseInterlacingHarmonicBranch
      (raiseWeight low row) mu hhigh p)
  rw [hforward, hlower] at hactual
  have hleft := real_inner_smul_left
    (reverseInterlacingHarmonicBranch
      (raiseWeight low row) mu hhigh p)
    (reverseInterlacingHarmonicBranch
      (raiseWeight low row) mu hhigh p)
    (arbitraryRowAxialLowerScalar low row)⁻¹
  have hright := real_inner_smul_right
    (reverseInterlacingHarmonicBranch low mu hlow p)
    (reverseInterlacingHarmonicBranch low mu hlow p)
    (arbitraryRowAxialLowerScalar low row *
      internalRowLowerGramScalar (raiseWeight low row) row *
      plusProbability (n + 1) low mu row)
  have hpairHigh := canonicalGelfandTsetlinFischerGram_inner
    (raiseWeight low row) mu hhigh hhighGram p p
  have hpairLow := canonicalGelfandTsetlinFischerGram_inner
    low mu hlow hlowGram p p
  have hscalar :
      (arbitraryRowAxialLowerScalar low row)⁻¹ *
          (canonicalGelfandTsetlinFischerGram
            (raiseWeight low row) mu hhigh hhighGram * ⟪p, p⟫_ℝ) =
        (arbitraryRowAxialLowerScalar low row *
          internalRowLowerGramScalar (raiseWeight low row) row *
          plusProbability (n + 1) low mu row) *
          (canonicalGelfandTsetlinFischerGram low mu hlow hlowGram *
            ⟪p, p⟫_ℝ) := by
    calc
      _ = (arbitraryRowAxialLowerScalar low row)⁻¹ *
          ⟪reverseInterlacingHarmonicBranch
              (raiseWeight low row) mu hhigh p,
            reverseInterlacingHarmonicBranch
              (raiseWeight low row) mu hhigh p⟫_ℝ :=
        congrArg ((arbitraryRowAxialLowerScalar low row)⁻¹ * ·)
          hpairHigh.symm
      _ = (arbitraryRowAxialLowerScalar low row *
            internalRowLowerGramScalar (raiseWeight low row) row *
            plusProbability (n + 1) low mu row) *
          ⟪reverseInterlacingHarmonicBranch low mu hlow p,
            reverseInterlacingHarmonicBranch low mu hlow p⟫_ℝ :=
        hleft.symm.trans (hactual.trans hright)
      _ = _ := congrArg
        ((arbitraryRowAxialLowerScalar low row *
          internalRowLowerGramScalar (raiseWeight low row) row *
          plusProbability (n + 1) low mu row) * ·) hpairLow
  have hpositive : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.mpr hp
  have hgap : arbitraryRowAxialLowerScalar low row ≠ 0 :=
    (arbitraryRowAxialLowerScalar_pos low row).ne'
  field_simp [hgap] at hscalar
  simpa [mul_assoc, mul_left_comm, mul_comm] using hscalar

end HigherHarmonicYoung.AllRankActualFischerGramRecurrence

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators

namespace HigherYoungAllRankGTCharacteristicResidue

open MetricCodes.Spherical.HigherChannel

def signedAmbientCharacteristic {r : ℕ}
    (L : Fin (r + 1) → ℝ) : Polynomial ℝ :=
  Lagrange.nodal
    (Finset.univ : Finset (Fin (r + 1) × Bool))
    (signedNode L)

theorem signedAmbientCharacteristic_derivative_eval_pos {r : ℕ}
    (L : Fin (r + 1) → ℝ) (row : Fin (r + 1)) :
    (signedAmbientCharacteristic L).derivative.eval (L row) =
      activeDenominator L row := by
  classical
  change Polynomial.eval (L row)
    (Polynomial.derivative
      (Lagrange.nodal
        (Finset.univ : Finset (Fin (r + 1) × Bool))
        (signedNode L))) = _
  have hnode : signedNode L (row, true) = L row := by
    simp [signedNode]
  rw [← hnode,
    Lagrange.eval_nodal_derivative_eval_node_eq
      (Finset.mem_univ (row, true)),
    Lagrange.eval_nodal]
  simpa [hnode] using signedNode_denominator_pos_eq_active L row

theorem signedAmbientCharacteristic_derivative_eval_neg {r : ℕ}
    (L : Fin (r + 1) → ℝ) (row : Fin (r + 1)) :
    (signedAmbientCharacteristic L).derivative.eval (-L row) =
      -activeDenominator L row := by
  classical
  change Polynomial.eval (-L row)
    (Polynomial.derivative
      (Lagrange.nodal
        (Finset.univ : Finset (Fin (r + 1) × Bool))
        (signedNode L))) = _
  have hnode : signedNode L (row, false) = -L row := by
    simp [signedNode]
  rw [← hnode,
    Lagrange.eval_nodal_derivative_eval_node_eq
      (Finset.mem_univ (row, false)),
    Lagrange.eval_nodal]
  simpa [hnode] using signedNode_denominator_neg_eq_active L row

def gtChannelCharacteristicPolynomial {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : Polynomial ℝ :=
  signedAmbientCharacteristic (ambientShift n lam)

theorem gtChannelCharacteristic_derivative_eval_pos {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (gtChannelCharacteristicPolynomial n lam).derivative.eval
        (ambientShift n lam row) =
      activeDenominator (ambientShift n lam) row :=
  signedAmbientCharacteristic_derivative_eval_pos
    (ambientShift n lam) row

theorem gtChannelCharacteristic_derivative_eval_neg {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (gtChannelCharacteristicPolynomial n lam).derivative.eval
        (-ambientShift n lam row) =
      -activeDenominator (ambientShift n lam) row :=
  signedAmbientCharacteristic_derivative_eval_neg
    (ambientShift n lam) row

theorem plusProbability_eq_gtCharacteristic_residue {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1)) :
    plusProbability n lam mu row =
      (channelNumeratorPolynomial (wallShift n r)
          (stabilizerShift n mu)).eval (ambientShift n lam row) /
        (gtChannelCharacteristicPolynomial n lam).derivative.eval
          (ambientShift n lam row) := by
  rw [channelNumeratorPolynomial_eval_pos,
    gtChannelCharacteristic_derivative_eval_pos]
  rfl

theorem FiniteInterlacing.gtChannelCharacteristic_derivative_eval_ne_zero
    {r n : ℕ} {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (row : Fin (r + 1)) (sign : Bool) :
    (gtChannelCharacteristicPolynomial n lam).derivative.eval
      (signedNode (ambientShift n lam) (row, sign)) ≠ 0 := by
  cases sign
  · simp only [signedNode, Bool.false_eq_true, ↓reduceIte,
      gtChannelCharacteristic_derivative_eval_neg, neg_ne_zero]
    exact h.activeDenominator_ne_zero row
  · simp only [signedNode, ↓reduceIte,
      gtChannelCharacteristic_derivative_eval_pos]
    exact h.activeDenominator_ne_zero row

theorem characteristicResidue_unique_of_resolvent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (hinjective : Function.Injective nodes)
    (numerator : Polynomial ℝ) (weight : ι → ℝ)
    (hresolvent : ∀ z : ℝ, (∀ i : ι, z ≠ nodes i) →
      numerator.eval z /
          (Lagrange.nodal (Finset.univ : Finset ι) nodes).eval z =
        ∑ i : ι, weight i / (z - nodes i))
    (i : ι) :
    weight i = numerator.eval (nodes i) /
      (Lagrange.nodal (Finset.univ : Finset ι) nodes).derivative.eval
        (nodes i) := by
  classical
  let characteristic : Polynomial ℝ :=
    Lagrange.nodal (Finset.univ : Finset ι) nodes
  have hderivative (j : ι) :
      characteristic.derivative.eval (nodes j) ≠ 0 := by
    intro hzero
    have hweight := Lagrange.nodalWeight_ne_zero
      (s := (Finset.univ : Finset ι)) (v := nodes)
      hinjective.injOn (Finset.mem_univ j)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ j)] at hweight
    exact hweight (by simp [characteristic, hzero])
  let values : ι → ℝ := fun j =>
    weight j * characteristic.derivative.eval (nodes j)
  let interpolation : Polynomial ℝ :=
    Lagrange.interpolate (Finset.univ : Finset ι) nodes values
  have hinterpolation (z : ℝ) (hz : ∀ j : ι, z ≠ nodes j) :
      interpolation.eval z / characteristic.eval z =
        ∑ j : ι, weight j / (z - nodes j) := by
    have hz' : ∀ j ∈ (Finset.univ : Finset ι), z ≠ nodes j := by
      intro j _
      exact hz j
    have hvalue := Lagrange.eval_interpolate_not_at_node
      (s := (Finset.univ : Finset ι)) (v := nodes) (x := z)
      values hz'
    have hnonzero : characteristic.eval z ≠ 0 :=
      Lagrange.eval_nodal_not_at_node hz'
    change
      (Lagrange.interpolate (Finset.univ : Finset ι) nodes values).eval z /
          characteristic.eval z = _
    rw [hvalue, mul_div_cancel_left₀ _ hnonzero]
    apply Finset.sum_congr rfl
    intro j _
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ j)]
    dsimp [values]
    change
      (characteristic.derivative.eval (nodes j))⁻¹ *
        (z - nodes j)⁻¹ *
        (weight j * characteristic.derivative.eval (nodes j)) =
        weight j / (z - nodes j)
    have hsub : z - nodes j ≠ 0 := sub_ne_zero.mpr (hz j)
    field_simp [hderivative j, hsub]
  have hpoly : numerator = interpolation := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_range nodes).infinite_compl.mono ?_
    intro z hz
    have haway : ∀ j : ι, z ≠ nodes j := by
      intro j heq
      exact hz ⟨j, heq.symm⟩
    have hnonzero : characteristic.eval z ≠ 0 :=
      Lagrange.eval_nodal_not_at_node
        (fun j _ => haway j)
    exact (div_left_inj' hnonzero).mp
      ((hresolvent z haway).trans (hinterpolation z haway).symm)
  apply (eq_div_iff (hderivative i)).2
  calc
    weight i * characteristic.derivative.eval (nodes i) = values i := rfl
    _ = interpolation.eval (nodes i) :=
      (Lagrange.eval_interpolate_at_node values hinjective.injOn
        (Finset.mem_univ i)).symm
    _ = numerator.eval (nodes i) := by rw [hpoly]

theorem characteristicResidue_scaled_unique_of_resolvent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (hinjective : Function.Injective nodes)
    (numerator : Polynomial ℝ) (weight : ι → ℝ) (scale : ℝ)
    (hresolvent : ∀ z : ℝ, (∀ i : ι, z ≠ nodes i) →
      scale * numerator.eval z /
          (Lagrange.nodal (Finset.univ : Finset ι) nodes).eval z =
        ∑ i : ι, weight i / (z - nodes i))
    (i : ι) :
    weight i = scale * numerator.eval (nodes i) /
      (Lagrange.nodal (Finset.univ : Finset ι) nodes).derivative.eval
        (nodes i) := by
  have h := characteristicResidue_unique_of_resolvent
    nodes hinjective (Polynomial.C scale * numerator) weight (by
      intro z hz
      simpa [Polynomial.eval_mul] using hresolvent z hz) i
  simpa [Polynomial.eval_mul] using h

theorem FiniteInterlacing.gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
    {r n : ℕ} {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (weight : Fin (r + 1) × Bool → ℝ) (scale : ℝ)
    (hresolvent : ∀ z : ℝ,
      (∀ i : Fin (r + 1) × Bool,
        z ≠ signedNode (ambientShift n lam) i) →
      scale * (channelNumeratorPolynomial (wallShift n r)
          (stabilizerShift n mu)).eval z /
          (gtChannelCharacteristicPolynomial n lam).eval z =
        ∑ i : Fin (r + 1) × Bool,
          weight i / (z - signedNode (ambientShift n lam) i))
    (row : Fin (r + 1)) :
    weight (row, true) = scale * plusProbability n lam mu row := by
  rw [plusProbability_eq_gtCharacteristic_residue lam mu row]
  have hresidue := characteristicResidue_scaled_unique_of_resolvent
    (signedNode (ambientShift n lam))
    (signedNode_injective h.ambientShift_pos
      h.ambientShift_strictAnti.injective)
    (channelNumeratorPolynomial (wallShift n r)
      (stabilizerShift n mu)) weight scale hresolvent (row, true)
  simpa [signedNode, gtChannelCharacteristicPolynomial,
    signedAmbientCharacteristic, div_eq_mul_inv, mul_assoc] using hresidue

end HigherYoungAllRankGTCharacteristicResidue

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators

namespace AllRankCartanCharacteristicInterpolation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def cartanCharacteristicInterpolationProjector
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (nodes : ι → ℝ) (T : Module.End ℝ V) (i : ι) :
    Module.End ℝ V :=
  Polynomial.aeval T (Lagrange.basis Finset.univ nodes i)

theorem cartanCharacteristicInterpolationProjector_apply_of_eigenvector
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (nodes : ι → ℝ) (T : Module.End ℝ V)
    (hnode : Function.Injective nodes)
    (i j : ι) (x : V) (hx : T x = nodes j • x) :
    cartanCharacteristicInterpolationProjector nodes T i x =
      if i = j then x else 0 := by
  unfold cartanCharacteristicInterpolationProjector
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hx]
  by_cases hij : i = j
  · subst j
    rw [Lagrange.eval_basis_self hnode.injOn (Finset.mem_univ i)]
    simp
  · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)]
    simp [hij]

theorem cartanCharacteristicInterpolationBasis_mul_eq_nodal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (i : ι) :
    (Polynomial.X - Polynomial.C (nodes i)) *
        Lagrange.basis Finset.univ nodes i =
      Polynomial.C (Lagrange.nodalWeight Finset.univ nodes i) *
        Lagrange.nodal Finset.univ nodes := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i),
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)]
  ring

theorem signedAmbientCharacteristicNodes_injective
    {r n : ℕ} {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) :
    Function.Injective (signedNode (ambientShift n lam)) :=
  signedNode_injective h.ambientShift_pos h.ambientShift_strictAnti.injective

end AllRankCartanCharacteristicInterpolation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators TensorProduct

namespace AllRankGTRelativeCasimirProjector

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature

def gtTensorCasimir {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) :=
  (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
    -((ClebschRotation.tensorAmbientRotation lam a b).comp
      (ClebschRotation.tensorAmbientRotation lam a b))

theorem gtTensorCasimir_intertwiner {r n : ℕ}
    (source target : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A) :
    (gtTensorCasimir target).comp A =
      A.comp (youngAmbientCasimir source) := by
  apply LinearMap.ext
  intro p
  have hrot (a b : Fin n)
      (q : HarmonicYoungSpace (n := n) source) :
      ClebschRotation.tensorAmbientRotation target a b (A q) =
        A (youngAmbientRotation source a b q) :=
    (LinearMap.congr_fun (hA a b) q).symm
  simp only [LinearMap.comp_apply, gtTensorCasimir, youngAmbientCasimir,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.neg_apply]
  simp_rw [hrot]
  simp [map_sum, map_neg, map_smul]

theorem gtTensorCasimir_channel {r n : ℕ}
    (source target : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    gtTensorCasimir target (A p) =
      allRankCasimirEigenvalue n source • A p := by
  have h := LinearMap.congr_fun
    (gtTensorCasimir_intertwiner source target A hA) p
  rw [youngAmbientCasimir_allRank_eq_smul_id] at h
  simpa using h

def gtRelativeCasimir {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) :=
  (2 : ℝ)⁻¹ • (gtTensorCasimir lam -
    (allRankCasimirEigenvalue n lam + 1) • LinearMap.id)

theorem gtRelativeCasimir_channel {r n : ℕ}
    (source target : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    gtRelativeCasimir target (A p) =
      ((allRankCasimirEigenvalue n source -
          allRankCasimirEigenvalue n target - 1) / 2) • A p := by
  simp only [gtRelativeCasimir, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply,
    gtTensorCasimir_channel source target A hA]
  rw [← sub_smul, smul_smul]
  congr 1
  ring

theorem gtRelativeCasimir_raise_eigenvalue {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (allRankCasimirEigenvalue n (raiseWeight target row) -
      allRankCasimirEigenvalue n target - 1) / 2 =
      ambientShift n target row := by
  change
    (adjacentCasimirEigenvalue n (raiseWeight target row) -
      adjacentCasimirEigenvalue n target - 1) / 2 = _
  rw [adjacentCasimirEigenvalue_raiseWeight]
  unfold ambientShift
  ring

theorem gtRelativeCasimir_lower_eigenvalue {r n : ℕ}
    (target source : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hsource : target = raiseWeight source row) :
    (allRankCasimirEigenvalue n source -
      allRankCasimirEigenvalue n target - 1) / 2 =
      -ambientShift n target row := by
  subst target
  change
    (adjacentCasimirEigenvalue n source -
      adjacentCasimirEigenvalue n (raiseWeight source row) - 1) / 2 = _
  rw [adjacentCasimirEigenvalue_raiseWeight]
  unfold ambientShift raiseWeight
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
  ring

theorem gtRelativeCasimir_raise_channel {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (A : HarmonicYoungSpace (n := n) (raiseWeight target row) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation (raiseWeight target row) a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) (raiseWeight target row)) :
    gtRelativeCasimir target (A p) =
      signedNode (ambientShift n target) (row, true) • A p := by
  rw [gtRelativeCasimir_channel _ _ A hA,
    gtRelativeCasimir_raise_eigenvalue]
  rfl

theorem gtRelativeCasimir_lower_channel {r n : ℕ}
    (target source : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hsource : target = raiseWeight source row)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    gtRelativeCasimir target (A p) =
      signedNode (ambientShift n target) (row, false) • A p := by
  rw [gtRelativeCasimir_channel source target A hA,
    gtRelativeCasimir_lower_eigenvalue target source row hsource]
  rfl

def gtCharacteristicProjector {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target) :=
  Polynomial.aeval (gtRelativeCasimir target)
    (Lagrange.basis Finset.univ (signedNode (ambientShift n target)) z)

end AllRankGTRelativeCasimirProjector

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTCompressedResolvent

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def canonicalGelfandTsetlinAxisTensor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (TensorProduct.mk ℝ (SpherePacking.Euclidean (n + 1))
      (HarmonicYoungSpace (n := n + 1) lam)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).comp
    (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap

@[simp] theorem canonicalGelfandTsetlinAxisTensor_apply
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinAxisTensor lam mu h hgram p =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ]
        canonicalGelfandTsetlinFibre lam mu h hgram p := rfl

theorem canonicalGelfandTsetlinAxisTensor_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      canonicalGelfandTsetlinAxisTensor lam mu h hgram q⟫_ℝ =
      ⟪p, q⟫_ℝ := by
  rw [canonicalGelfandTsetlinAxisTensor_apply,
    canonicalGelfandTsetlinAxisTensor_apply, TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).inner_eq_one,
    one_mul, (canonicalGelfandTsetlinFibre lam mu h hgram).inner_map_map]
  rfl

def signedCharacteristicProjector {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ) (T : Module.End ℝ V)
    (i : Fin (r + 1) × Bool) : Module.End ℝ V :=
  Polynomial.aeval T
    (Lagrange.basis Finset.univ (signedNode L) i)

theorem sum_signedCharacteristicProjector
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ)
    (hL : Function.Injective (signedNode L))
    (T : Module.End ℝ V) :
    (∑ i : Fin (r + 1) × Bool,
      signedCharacteristicProjector L T i) = LinearMap.id := by
  classical
  unfold signedCharacteristicProjector
  rw [← map_sum]
  have hsum := Lagrange.sum_basis
    (s := (Finset.univ : Finset (Fin (r + 1) × Bool)))
    hL.injOn (Finset.univ_nonempty)
  rw [hsum]
  exact Polynomial.aeval_one T

theorem signedNode_sub_mul_basis
    {r : ℕ} (L : Fin (r + 1) → ℝ)
    (i : Fin (r + 1) × Bool) :
    (Polynomial.X - Polynomial.C (signedNode L i)) *
        Lagrange.basis Finset.univ (signedNode L) i =
      Polynomial.C
        (Lagrange.nodalWeight Finset.univ (signedNode L) i) *
        signedAmbientCharacteristic L := by
  exact cartanCharacteristicInterpolationBasis_mul_eq_nodal
    (signedNode L) i

theorem signedCharacteristicProjector_eigen_of_aeval_apply
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ) (T : Module.End ℝ V)
    (i : Fin (r + 1) × Bool) (v : V)
    (hchar : Polynomial.aeval T (signedAmbientCharacteristic L) v = 0) :
    T (signedCharacteristicProjector L T i v) =
      signedNode L i • signedCharacteristicProjector L T i v := by
  have hzero := congrArg (Polynomial.aeval T)
    (signedNode_sub_mul_basis L i)
  simp only [map_mul, Polynomial.aeval_sub, Polynomial.aeval_X,
    Polynomial.aeval_C] at hzero
  have happly := LinearMap.congr_fun hzero v
  apply sub_eq_zero.mp
  simpa [signedCharacteristicProjector,
    Module.algebraMap_end_eq_smul_id,
    LinearMap.sub_apply, hchar] using happly

end AllRankGTCompressedResolvent

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators TensorProduct

namespace AllRankGTRelativeCasimirPureAxis

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector

def gtEuclideanCasimir (n : ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n) :=
  (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
    -((euclideanAmbientRotation a b).comp
      (euclideanAmbientRotation a b))

theorem gtEuclideanCasimir_eq_smul_id (n : ℕ) :
    gtEuclideanCasimir n = ((n : ℝ) - 1) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext k
  simp [gtEuclideanCasimir, euclideanAmbientRotation_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  ring

theorem gtTensorCasimir_tmul {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtTensorCasimir lam (v ⊗ₜ[ℝ] p) =
      (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
        -(((euclideanAmbientRotation a b
              (euclideanAmbientRotation a b v)) ⊗ₜ[ℝ] p +
            (euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
              (youngAmbientRotation lam a b p)) +
          ((euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
              (youngAmbientRotation lam a b p) +
            v ⊗ₜ[ℝ]
              (youngAmbientRotation lam a b
                (youngAmbientRotation lam a b p)))) := by
  simp only [gtTensorCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  congr 1

def gtMixedRotationOperator {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) :=
  ∑ a : Fin n, ∑ b : Fin n,
    TensorProduct.map (euclideanAmbientRotation a b)
      (youngAmbientRotation lam a b)

@[simp] theorem gtMixedRotationOperator_tmul {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtMixedRotationOperator lam (v ⊗ₜ[ℝ] p) =
      ∑ a : Fin n, ∑ b : Fin n,
        (euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
          (youngAmbientRotation lam a b p) := by
  simp [gtMixedRotationOperator, TensorProduct.map_tmul]

theorem gtEuclideanCasimir_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    (gtEuclideanCasimir n v) ⊗ₜ[ℝ] p =
      (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
        -((euclideanAmbientRotation a b
          (euclideanAmbientRotation a b v)) ⊗ₜ[ℝ] p) := by
  simp only [gtEuclideanCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  rw [← TensorProduct.smul_tmul']
  congr 1
  change
    ((TensorProduct.mk ℝ (SpherePacking.Euclidean n)
      (HarmonicYoungSpace (n := n) lam)).flip p)
        (∑ a : Fin n, ∑ b : Fin n,
          -(euclideanAmbientRotation a b
            (euclideanAmbientRotation a b v))) = _
  rw [map_sum]
  simp_rw [map_sum, map_neg]
  rfl

theorem gtYoungCasimir_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    v ⊗ₜ[ℝ] (youngAmbientCasimir lam p) =
      (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
        -(v ⊗ₜ[ℝ]
          (youngAmbientRotation lam a b
            (youngAmbientRotation lam a b p))) := by
  simp only [youngAmbientCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  rw [TensorProduct.tmul_smul]
  congr 1
  change
    ((TensorProduct.mk ℝ (SpherePacking.Euclidean n)
      (HarmonicYoungSpace (n := n) lam)) v)
        (∑ a : Fin n, ∑ b : Fin n,
          -(youngAmbientRotation lam a b
            (youngAmbientRotation lam a b p))) = _
  rw [map_sum]
  simp_rw [map_sum, map_neg]
  rfl

theorem gtTensorCasimir_tmul_eq_vector_add_young_sub_mixed
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtTensorCasimir lam (v ⊗ₜ[ℝ] p) =
      (gtEuclideanCasimir n v) ⊗ₜ[ℝ] p +
        v ⊗ₜ[ℝ] (youngAmbientCasimir lam p) -
          gtMixedRotationOperator lam (v ⊗ₜ[ℝ] p) := by
  rw [gtTensorCasimir_tmul, gtEuclideanCasimir_tmul,
    gtYoungCasimir_tmul, gtMixedRotationOperator_tmul]
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  module

theorem gtRelativeCasimir_tmul_eq_scalar_sub_mixed
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtRelativeCasimir lam (v ⊗ₜ[ℝ] p) =
      (((n : ℝ) - 2) / 2) • (v ⊗ₜ[ℝ] p) -
        (2 : ℝ)⁻¹ • gtMixedRotationOperator lam (v ⊗ₜ[ℝ] p) := by
  simp only [gtRelativeCasimir, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  rw [gtTensorCasimir_tmul_eq_vector_add_young_sub_mixed,
    gtEuclideanCasimir_eq_smul_id,
    youngAmbientCasimir_allRank_eq_smul_id]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  module

end AllRankGTRelativeCasimirPureAxis

namespace AllRankCartanCharacteristicProjector

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature

def allRankCartanCharacteristicProjector {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (channel : Fin (r + 1) × Bool) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target) :=
  cartanCharacteristicInterpolationProjector
    (signedNode (ambientShift n target))
    (gtRelativeCasimir target) channel

theorem allRankCartanCharacteristicProjector_apply_eigenvector
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected actual : Fin (r + 1) × Bool)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target)
    (hx : gtRelativeCasimir target x =
      signedNode (ambientShift n target) actual • x) :
    allRankCartanCharacteristicProjector target selected x =
      if selected = actual then x else 0 := by
  exact cartanCharacteristicInterpolationProjector_apply_of_eigenvector
    (signedNode (ambientShift n target)) (gtRelativeCasimir target)
    (signedAmbientCharacteristicNodes_injective h)
    selected actual x hx

theorem allRankCartanCharacteristicProjector_raise_channel
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected : Fin (r + 1) × Bool) (row : Fin (r + 1))
    (A : HarmonicYoungSpace (n := n) (raiseWeight target row) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation (raiseWeight target row) a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) (raiseWeight target row)) :
    allRankCartanCharacteristicProjector target selected (A p) =
      if selected = (row, true) then A p else 0 := by
  apply allRankCartanCharacteristicProjector_apply_eigenvector
    target mu h selected (row, true) (A p)
  exact gtRelativeCasimir_raise_channel target row A hA p

theorem allRankCartanCharacteristicProjector_lower_channel
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected : Fin (r + 1) × Bool)
    (row : Fin (r + 1)) (source : Fin (r + 1) → ℕ)
    (hsource : target = raiseWeight source row)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    allRankCartanCharacteristicProjector target selected (A p) =
      if selected = (row, false) then A p else 0 := by
  apply allRankCartanCharacteristicProjector_apply_eigenvector
    target mu h selected (row, false) (A p)
  exact gtRelativeCasimir_lower_channel target source row hsource A hA p

theorem allRankCartanCharacteristicProjector_youngClebschLower
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected : Fin (r + 1) × Bool) (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) (raiseWeight target row)) :
    allRankCartanCharacteristicProjector target selected
        (youngClebschLower target (raiseWeight target row)
          (sum_raiseWeight target row) row p) =
      if selected = (row, true) then
        youngClebschLower target (raiseWeight target row)
          (sum_raiseWeight target row) row p
      else 0 := by
  exact allRankCartanCharacteristicProjector_raise_channel
    target mu h selected row
    (youngClebschLower target (raiseWeight target row)
      (sum_raiseWeight target row) row)
    (fun a b => ClebschRotation.youngClebschLower_rotation_intertwine
      target (raiseWeight target row) (sum_raiseWeight target row) row a b)
    p

end AllRankCartanCharacteristicProjector

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 700000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAxisCompressedCharacteristicMinor

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def gtAxisCompressedSignedProjectorCoefficient
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu)
    (channel : Fin (r + 2) × Bool) : ℝ :=
  ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
    signedCharacteristicProjector
      (ambientShift (n + 1) lam)
      (gtRelativeCasimir (n := n + 1) lam) channel
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ

def gtAxisCompressedCharacteristicMinor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ
    (signedNode (ambientShift (n + 1) lam))
      (fun channel : Fin (r + 2) × Bool =>
        (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
            (signedNode (ambientShift (n + 1) lam) channel) *
          gtAxisCompressedSignedProjectorCoefficient
            lam mu h hgram p q channel)

theorem gtAxisCompressedCharacteristicMinor_eval_signedNode
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (channel : Fin (r + 2) × Bool) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (signedNode (ambientShift (n + 1) lam) channel) =
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (signedNode (ambientShift (n + 1) lam) channel) *
        gtAxisCompressedSignedProjectorCoefficient
          lam mu h hgram p q channel := by
  unfold gtAxisCompressedCharacteristicMinor
  exact Lagrange.eval_interpolate_at_node _
    (signedNode_injective hfinite.ambientShift_pos
      hfinite.ambientShift_strictAnti.injective).injOn
    (Finset.mem_univ channel)

theorem gtAxisCompressedCharacteristicMinor_degree_lt
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).degree <
      (Finset.univ : Finset (Fin (r + 2) × Bool)).card := by
  unfold gtAxisCompressedCharacteristicMinor
  exact Lagrange.degree_interpolate_lt _
    (signedNode_injective hfinite.ambientShift_pos
      hfinite.ambientShift_strictAnti.injective).injOn

theorem sum_gtAxisCompressedSignedProjectorCoefficient
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (∑ channel : Fin (r + 2) × Bool,
      gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q channel) = ⟪p, q⟫_ℝ := by
  classical
  unfold gtAxisCompressedSignedProjectorCoefficient
  calc
    (∑ channel : Fin (r + 2) × Bool,
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        signedCharacteristicProjector
          (ambientShift (n + 1) lam)
          (gtRelativeCasimir (n := n + 1) lam) channel
            (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ) =
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        (∑ channel : Fin (r + 2) × Bool,
          signedCharacteristicProjector
            (ambientShift (n + 1) lam)
            (gtRelativeCasimir (n := n + 1) lam) channel
              (canonicalGelfandTsetlinAxisTensor lam mu h hgram q))⟫_ℝ := by
        exact (map_sum
          (innerₛₗ ℝ (canonicalGelfandTsetlinAxisTensor lam mu h hgram p))
          (fun channel : Fin (r + 2) × Bool =>
            signedCharacteristicProjector
              (ambientShift (n + 1) lam)
              (gtRelativeCasimir (n := n + 1) lam) channel
                (canonicalGelfandTsetlinAxisTensor lam mu h hgram q))
          Finset.univ).symm
    _ = ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      (∑ channel : Fin (r + 2) × Bool,
        signedCharacteristicProjector
          (ambientShift (n + 1) lam)
          (gtRelativeCasimir (n := n + 1) lam) channel)
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ := by
          rw [LinearMap.sum_apply]
    _ = ⟪p, q⟫_ℝ := by
      rw [sum_signedCharacteristicProjector
        (ambientShift (n + 1) lam)
        (signedNode_injective hfinite.ambientShift_pos
          hfinite.ambientShift_strictAnti.injective), LinearMap.id_apply,
        canonicalGelfandTsetlinAxisTensor_inner]

theorem gtAxisCompressedCharacteristicMinor_eq_sum_nodal_erase
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      ∑ channel : Fin (r + 2) × Bool,
        Polynomial.C
          (gtAxisCompressedSignedProjectorCoefficient
            lam mu h hgram p q channel) *
          Lagrange.nodal
            ((Finset.univ : Finset (Fin (r + 2) × Bool)).erase channel)
            (signedNode (ambientShift (n + 1) lam)) := by
  classical
  unfold gtAxisCompressedCharacteristicMinor
  rw [Lagrange.interpolate_apply]
  apply Finset.sum_congr rfl
  intro channel _
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div
    (Finset.mem_univ channel),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ channel),
    Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ channel)]
  have hderivative :
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
        (signedNode (ambientShift (n + 1) lam) channel) ≠ 0 := by
    rcases channel with ⟨row, sign⟩
    exact FiniteInterlacing.gtChannelCharacteristic_derivative_eval_ne_zero
      hfinite row sign
  have hcharacteristic :
      Lagrange.nodal
        (Finset.univ : Finset (Fin (r + 2) × Bool))
        (signedNode (ambientShift (n + 1) lam)) =
        gtChannelCharacteristicPolynomial (n + 1) lam := rfl
  rw [hcharacteristic]
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 1
  congr 1
  field_simp [hderivative]

theorem gtAxisCompressedCharacteristicMinor_div_characteristic
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (z : ℝ)
    (hz : ∀ channel : Fin (r + 2) × Bool,
      z ≠ signedNode (ambientShift (n + 1) lam) channel) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval z /
        (gtChannelCharacteristicPolynomial (n + 1) lam).eval z =
      ∑ channel : Fin (r + 2) × Bool,
        gtAxisCompressedSignedProjectorCoefficient
            lam mu h hgram p q channel /
          (z - signedNode (ambientShift (n + 1) lam) channel) := by
  classical
  let nodes : Fin (r + 2) × Bool → ℝ :=
    signedNode (ambientShift (n + 1) lam)
  let characteristic : Polynomial ℝ :=
    gtChannelCharacteristicPolynomial (n + 1) lam
  let weights : Fin (r + 2) × Bool → ℝ :=
    gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
  have hnonzero : characteristic.eval z ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro channel _
    exact hz channel
  have hvalue := Lagrange.eval_interpolate_not_at_node
    (s := (Finset.univ : Finset (Fin (r + 2) × Bool)))
    (v := nodes) (x := z)
    (fun channel => characteristic.derivative.eval (nodes channel) *
      weights channel)
    (fun channel _ => hz channel)
  change
    (Lagrange.interpolate Finset.univ nodes
      (fun channel => characteristic.derivative.eval (nodes channel) *
        weights channel)).eval z / characteristic.eval z = _
  have hcharacteristic :
      Lagrange.nodal (Finset.univ : Finset (Fin (r + 2) × Bool)) nodes =
        characteristic := rfl
  rw [hvalue, hcharacteristic, mul_div_cancel_left₀ _ hnonzero]
  apply Finset.sum_congr rfl
  intro channel _
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
    (Finset.mem_univ channel)]
  have hderivative : characteristic.derivative.eval (nodes channel) ≠ 0 := by
    rcases channel with ⟨row, sign⟩
    exact FiniteInterlacing.gtChannelCharacteristic_derivative_eval_ne_zero
      hfinite row sign
  change
    (characteristic.derivative.eval (nodes channel))⁻¹ *
        (z - nodes channel)⁻¹ *
        (characteristic.derivative.eval (nodes channel) *
          weights channel) =
      weights channel / (z - nodes channel)
  field_simp [hderivative, sub_ne_zero.mpr (hz channel)]

theorem gtAxisCompressedSignedProjectorCoefficient_pos_eq_plusProbability_of_minor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hminor : gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu))
    (row : Fin (r + 2)) :
    gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q (row, true) =
      ⟪p, q⟫_ℝ * plusProbability (n + 1) lam mu row := by
  apply FiniteInterlacing.gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
    hfinite
    (gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q)
    ⟪p, q⟫_ℝ
  · intro z hz
    rw [← gtAxisCompressedCharacteristicMinor_div_characteristic
      lam mu h hgram hfinite p q z hz, hminor]
    simp [Polynomial.eval_mul]

end AllRankGTAxisCompressedCharacteristicMinor

namespace AllRankGTCartanHodgeSelector

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowBaseAxisChannel
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherRepresentationGraph

def gtYoungAxisTensor {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (axis : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  TensorProduct.mk ℝ (SpherePacking.Euclidean n)
    (HarmonicYoungSpace (n := n) lam) axis

@[simp] theorem gtYoungAxisTensor_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (axis : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtYoungAxisTensor lam axis p = axis ⊗ₜ[ℝ] p := rfl

theorem youngClebschLower_adjoint_comp_gtYoungAxisTensor
    {r n : ℕ} (low high : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (axis : SpherePacking.Euclidean n) :
    (youngClebschLower low high hdeg row).adjoint.comp
        (gtYoungAxisTensor low axis) =
      projectedCoordinateRaise high low hdeg row axis := by
  apply LinearMap.ext
  intro p
  exact youngClebschLower_adjoint_tmul low high hdeg row axis p

theorem gtYoungAxisTensor_adjoint_comp_youngClebschLower
    {r n : ℕ} (low high : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (axis : SpherePacking.Euclidean n) :
    (gtYoungAxisTensor low axis).adjoint.comp
        (youngClebschLower low high hdeg row) =
      projectedCoordinateLower low high hdeg row axis := by
  apply LinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  calc
    ⟪q, (gtYoungAxisTensor low axis).adjoint
        (youngClebschLower low high hdeg row p)⟫_ℝ =
      ⟪gtYoungAxisTensor low axis q,
        youngClebschLower low high hdeg row p⟫_ℝ :=
        LinearMap.adjoint_inner_right (gtYoungAxisTensor low axis)
          q (youngClebschLower low high hdeg row p)
    _ = ⟪(youngClebschLower low high hdeg row).adjoint
          (gtYoungAxisTensor low axis q), p⟫_ℝ :=
        (LinearMap.adjoint_inner_left
          (youngClebschLower low high hdeg row) p
            (gtYoungAxisTensor low axis q)).symm
    _ = ⟪projectedCoordinateRaise high low hdeg row axis q, p⟫_ℝ := by
        rw [gtYoungAxisTensor_apply,
          youngClebschLower_adjoint_tmul]
    _ = ⟪q, projectedCoordinateLower low high hdeg row axis p⟫_ℝ :=
        projectedCoordinateRaise_inner high low hdeg row axis q p

theorem arbitraryRowSameAxisHarmonicRaise_eq_lowerScalar_smul_projectedCoordinateRaise
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    arbitraryRowSameAxisHarmonicRaise low hdom row k p =
      arbitraryRowAxialLowerScalar low row •
        projectedCoordinateRaise (raiseWeight low row) low
          (sum_raiseWeight low row) row
          (EuclideanSpace.basisFun (Fin n) ℝ k) p := by
  rw [projectedCoordinateRaise_eq_arbitraryRowSameAxisHarmonicRaise low hdom]
  simp [smul_smul, (arbitraryRowAxialLowerScalar_pos low row).ne']

theorem projectedCoordinateLower_sameAxisHarmonicRaise_eq_axisClebschGram
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        (arbitraryRowSameAxisHarmonicRaise low hdom row k p) =
      arbitraryRowAxialLowerScalar low row •
        (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k)).adjoint
          (((youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row).comp
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row).adjoint)
            (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k) p)) := by
  rw [arbitraryRowSameAxisHarmonicRaise_eq_lowerScalar_smul_projectedCoordinateRaise,
    map_smul]
  congr 1
  have hlower := LinearMap.congr_fun
    (gtYoungAxisTensor_adjoint_comp_youngClebschLower
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin n) ℝ k))
    (projectedCoordinateRaise (raiseWeight low row) low
      (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin n) ℝ k) p)
  have hraise := LinearMap.congr_fun
    (youngClebschLower_adjoint_comp_gtYoungAxisTensor
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin n) ℝ k)) p
  simp only [LinearMap.comp_apply] at hraise
  simp only [LinearMap.comp_apply]
  rw [hraise]
  simpa only [LinearMap.comp_apply] using hlower.symm

def gtSelectedRowClebschRangeProjector {r n : ℕ}
    (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low) :=
  (internalRowLowerGramScalar (raiseWeight low row) row)⁻¹ •
    ((youngClebschLower low (raiseWeight low row)
      (sum_raiseWeight low row) row).comp
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row).adjoint)

theorem internalRowLowerGramScalar_raiseWeight_pos
    {r : ℕ} (low : Fin (r + 1) → ℕ)
    (hdom : Antitone low) (row : Fin (r + 1)) :
    0 < internalRowLowerGramScalar (raiseWeight low row) row := by
  apply internalRowLowerGramScalar_pos
  · simp [raiseWeight]
  · exact raiseWeight_strictly_removable low hdom row

theorem youngClebschLower_raiseWeight_adjoint_comp_self
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hhigh : Antitone (raiseWeight low row)) :
    (youngClebschLower (n := n) low (raiseWeight low row)
      (sum_raiseWeight low row) row).adjoint.comp
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row) =
      internalRowLowerGramScalar (raiseWeight low row) row • LinearMap.id := by
  apply SpherePacking.HarmonicCoordinateOperators.adjoint_comp_self_of_inner
  intro p q
  exact youngClebschLower_inner_of_raisedSignature
    (raiseWeight low row) low row
    (loweredInternalYoungWeight_raiseWeight low row).symm
    (by simp [raiseWeight]) hhigh (sum_raiseWeight low row) p q

theorem gtSelectedRowClebschRangeProjector_youngClebschLower
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (hdom : Antitone low) (row : Fin (r + 1))
    (hhigh : Antitone (raiseWeight low row))
    (p : HarmonicYoungSpace (n := n) (raiseWeight low row)) :
    gtSelectedRowClebschRangeProjector (n := n) low row
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row p) =
      youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row p := by
  have hgram := LinearMap.congr_fun
    (youngClebschLower_raiseWeight_adjoint_comp_self
      (n := n) low row hhigh) p
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq] at hgram
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  rw [hgram, map_smul, smul_smul]
  simp [(internalRowLowerGramScalar_raiseWeight_pos low hdom row).ne']

theorem projectedCoordinateLower_sameAxisHarmonicRaise_eq_selectedClebschProjector_compression
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        (arbitraryRowSameAxisHarmonicRaise low hdom row k p) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row) •
          (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k)).adjoint
            (gtSelectedRowClebschRangeProjector low row
              (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k) p)) := by
  rw [projectedCoordinateLower_sameAxisHarmonicRaise_eq_axisClebschGram]
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, map_smul, smul_smul]
  simp [(internalRowLowerGramScalar_raiseWeight_pos low hdom row).ne']

theorem projectedCoordinateLower_sameAxisHarmonicRaise_eq_plusProbability_iff
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (hdom : Antitone low) (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        (arbitraryRowSameAxisHarmonicRaise low hdom row k p) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability n low mu row) • p ↔
      (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k)).adjoint
          (gtSelectedRowClebschRangeProjector low row
            (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k) p)) =
        plusProbability n low mu row • p := by
  rw [projectedCoordinateLower_sameAxisHarmonicRaise_eq_selectedClebschProjector_compression]
  have hnonzero :
      arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row ≠ 0 :=
    mul_ne_zero (arbitraryRowAxialLowerScalar_pos low row).ne'
      (internalRowLowerGramScalar_raiseWeight_pos low hdom row).ne'
  constructor
  · intro h
    apply smul_right_injective (HarmonicYoungSpace (n := n) low) hnonzero
    simpa [mul_smul] using h
  · intro h
    rw [h, smul_smul]

theorem reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_iff
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hlow : Interlaces low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
          (reverseInterlacingHarmonicBranch low mu hlow p)) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row) •
        reverseInterlacingHarmonicBranch low mu hlow p ↔
      (gtYoungAxisTensor low
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
          (gtSelectedRowClebschRangeProjector low row
            (gtYoungAxisTensor low
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
                (reverseInterlacingHarmonicBranch low mu hlow p))) =
        plusProbability (n + 1) low mu row •
          reverseInterlacingHarmonicBranch low mu hlow p :=
  projectedCoordinateLower_sameAxisHarmonicRaise_eq_plusProbability_iff
    low mu hdom row (Fin.last n)
      (reverseInterlacingHarmonicBranch low mu hlow p)

theorem canonicalGelfandTsetlinFibre_selectedClebschCompression_iff_reverse
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hlow : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (row : Fin (r + 2)) (p : HarmonicYoungSpace (n := n) mu) :
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (canonicalGelfandTsetlinFibre low mu hlow hgram p))) =
      plusProbability (n + 1) low mu row •
        canonicalGelfandTsetlinFibre low mu hlow hgram p ↔
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (reverseInterlacingHarmonicBranch low mu hlow p))) =
      plusProbability (n + 1) low mu row •
        reverseInterlacingHarmonicBranch low mu hlow p := by
  have hscalar := (canonicalGelfandTsetlinFibre_phase_pos
    low mu hlow hgram).ne'
  simp only [canonicalGelfandTsetlinFibre_apply, map_smul, smul_smul]
  rw [mul_comm (plusProbability (n + 1) low mu row), mul_smul,
    smul_right_inj hscalar]

theorem gtSelectedRowClebschRangeProjector_axisCompression_mem_reverseBranch_range
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hforward : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch low mu hlow p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch (raiseWeight low row) mu hhigh))
    (hreverse : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p) ∈
      LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow))
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (reverseInterlacingHarmonicBranch low mu hlow p))) ∈
      LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow) := by
  obtain ⟨q, hq⟩ := hforward p
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  apply Submodule.smul_mem
    (LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow))
  have hraise := LinearMap.congr_fun
    (youngClebschLower_adjoint_comp_gtYoungAxisTensor
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)))
    (reverseInterlacingHarmonicBranch low mu hlow p)
  simp only [LinearMap.comp_apply] at hraise
  rw [hraise, ← hq]
  have hlower := LinearMap.congr_fun
    (gtYoungAxisTensor_adjoint_comp_youngClebschLower
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)))
    (reverseInterlacingHarmonicBranch (raiseWeight low row) mu hhigh q)
  simp only [LinearMap.comp_apply] at hlower
  rw [hlower]
  exact hreverse q

theorem gtSelectedRowClebschRangeProjector_axisCompression_mem_canonicalFibre_range
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hforward : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch low mu hlow p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch (raiseWeight low row) mu hhigh))
    (hreverse : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p) ∈
      LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow))
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (canonicalGelfandTsetlinFibre low mu hlow hgram p))) ∈
      LinearMap.range (canonicalGelfandTsetlinFibre low mu hlow hgram).toLinearMap := by
  obtain ⟨q, hq⟩ :=
    gtSelectedRowClebschRangeProjector_axisCompression_mem_reverseBranch_range
      low mu row hlow hhigh hforward hreverse p
  refine ⟨q, ?_⟩
  simp only [canonicalGelfandTsetlinFibre_apply, map_smul]
  change
    (Real.sqrt (canonicalGelfandTsetlinFischerGram
      low mu hlow hgram))⁻¹ •
        reverseInterlacingHarmonicBranch low mu hlow q = _
  rw [hq]

end AllRankGTCartanHodgeSelector

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTSelectedProjectorCompression

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def gtSelectedProjectorCompression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (row : Fin (r + 2)) :
    Module.End ℝ (HarmonicYoungSpace (n := n) mu) :=
  (canonicalGelfandTsetlinAxisTensor lam mu h hgram).adjoint.comp
    ((signedCharacteristicProjector
      (ambientShift (n + 1) lam)
      (gtRelativeCasimir (n := n + 1) lam) (row, true)).comp
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram))

theorem gtSelectedProjectorCompression_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (row : Fin (r + 2))
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪p, gtSelectedProjectorCompression lam mu h hgram row q⟫_ℝ =
      gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q (row, true) := by
  unfold gtSelectedProjectorCompression
    gtAxisCompressedSignedProjectorCoefficient
  simp only [LinearMap.comp_apply]
  exact LinearMap.adjoint_inner_right
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram) p _

theorem gtSelectedProjectorCompression_inner_eq_plusProbability_of_minor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 2))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hminor : gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu)) :
    ⟪p, gtSelectedProjectorCompression lam mu h hgram row q⟫_ℝ =
      ⟪p, q⟫_ℝ * plusProbability (n + 1) lam mu row := by
  rw [gtSelectedProjectorCompression_inner]
  exact gtAxisCompressedSignedProjectorCoefficient_pos_eq_plusProbability_of_minor
    lam mu h hgram hfinite p q hminor row

theorem gtSelectedProjectorCompression_eq_plusProbability_of_minor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 2))
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (stabilizerShift (n + 1) mu)) :
    gtSelectedProjectorCompression lam mu h hgram row =
      plusProbability (n + 1) lam mu row • LinearMap.id := by
  apply LinearMap.ext
  intro q
  apply ext_inner_left ℝ
  intro p
  calc
    ⟪p, gtSelectedProjectorCompression lam mu h hgram row q⟫_ℝ =
        ⟪p, q⟫_ℝ * plusProbability (n + 1) lam mu row :=
      gtSelectedProjectorCompression_inner_eq_plusProbability_of_minor
        lam mu h hgram hfinite row p q (hminor p q)
    _ = ⟪p, (plusProbability (n + 1) lam mu row • LinearMap.id) q⟫_ℝ := by
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
      rw [young_inner_eq_polynomialInner mu p q,
        young_inner_eq_polynomialInner mu p
          (plusProbability (n + 1) lam mu row • q)]
      change
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n) (q : PolynomialSpace r n) *
              plusProbability (n + 1) lam mu row =
          SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n)
            (plusProbability (n + 1) lam mu row •
              (q : PolynomialSpace r n))
      rw [SpherePacking.Fischer.polynomialInner_smul_right]
      ring

def gtSelectedPhysicalAxisCompression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (row : Fin (r + 2)) :
    Module.End ℝ (HarmonicYoungSpace (n := n + 1) lam) :=
  (gtYoungAxisTensor lam
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint.comp
      ((gtSelectedRowClebschRangeProjector lam row).comp
        (gtYoungAxisTensor lam
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))))

theorem gtSelectedProjectorCompression_eq_fibre_adjoint_physical_of_selected
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (row : Fin (r + 2))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector lam (row, true)
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) =
        gtSelectedRowClebschRangeProjector lam row
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)) :
    gtSelectedProjectorCompression lam mu h hgram row =
      (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap.adjoint.comp
        ((gtSelectedPhysicalAxisCompression lam row).comp
          (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap) := by
  let axis := EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)
  let F := canonicalGelfandTsetlinFibre lam mu h hgram
  let A := gtYoungAxisTensor lam axis
  have haxis : canonicalGelfandTsetlinAxisTensor lam mu h hgram =
      A.comp F.toLinearMap := rfl
  apply LinearMap.ext
  intro p
  unfold gtSelectedProjectorCompression gtSelectedPhysicalAxisCompression
  rw [haxis, LinearMap.adjoint_comp]
  simp only [LinearMap.comp_apply]
  change
    F.adjoint (A.adjoint
      (allRankCartanCharacteristicProjector lam (row, true)
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p))) =
      F.adjoint (A.adjoint
        (gtSelectedRowClebschRangeProjector lam row
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)))
  rw [hselected p]

theorem gtSelectedPhysicalAxisCompression_fibre_eq_plusProbability_of_minor_and_range
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 2))
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (stabilizerShift (n + 1) mu))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector lam (row, true)
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) =
        gtSelectedRowClebschRangeProjector lam row
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p))
    (hrange : ∀ p : HarmonicYoungSpace (n := n) mu,
      gtSelectedPhysicalAxisCompression lam row
          (canonicalGelfandTsetlinFibre lam mu h hgram p) ∈
        LinearMap.range
          (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtSelectedPhysicalAxisCompression lam row
        (canonicalGelfandTsetlinFibre lam mu h hgram p) =
      plusProbability (n + 1) lam mu row •
        canonicalGelfandTsetlinFibre lam mu h hgram p := by
  let F := canonicalGelfandTsetlinFibre lam mu h hgram
  obtain ⟨q, hq⟩ := hrange p
  have hcompressed := LinearMap.congr_fun
    (gtSelectedProjectorCompression_eq_plusProbability_of_minor
      lam mu h hgram hfinite row hminor) p
  rw [gtSelectedProjectorCompression_eq_fibre_adjoint_physical_of_selected
    lam mu h hgram row hselected] at hcompressed
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hcompressed
  change F.adjoint (gtSelectedPhysicalAxisCompression lam row (F p)) =
    plusProbability (n + 1) lam mu row • p at hcompressed
  rw [← hq] at hcompressed
  have hleft := LinearMap.congr_fun F.adjoint_comp_self' q
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hleft
  rw [hleft] at hcompressed
  calc
    gtSelectedPhysicalAxisCompression lam row (F p) = F q := hq.symm
    _ = F (plusProbability (n + 1) lam mu row • p) := by
      rw [hcompressed]
    _ = plusProbability (n + 1) lam mu row • F p := F.map_smul _ _

theorem reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hlow : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor low mu hlow hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (stabilizerShift (n + 1) mu))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector low (row, true)
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p) =
        gtSelectedRowClebschRangeProjector low row
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p))
    (hrange : ∀ p : HarmonicYoungSpace (n := n) mu,
      gtSelectedPhysicalAxisCompression low row
          (canonicalGelfandTsetlinFibre low mu hlow hgram p) ∈
        LinearMap.range
          (canonicalGelfandTsetlinFibre low mu hlow hgram).toLinearMap)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
          (reverseInterlacingHarmonicBranch low mu hlow p)) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row) •
        reverseInterlacingHarmonicBranch low mu hlow p := by
  apply (reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_iff
    low mu hlow hdom row p).2
  apply (canonicalGelfandTsetlinFibre_selectedClebschCompression_iff_reverse
    low mu hlow hgram row p).1
  simpa only [gtSelectedPhysicalAxisCompression, LinearMap.comp_apply] using
    gtSelectedPhysicalAxisCompression_fibre_eq_plusProbability_of_minor_and_range
      low mu hlow hgram hfinite row hminor hselected hrange p

end AllRankGTSelectedProjectorCompression

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace AllRankGTSelectedPhysicalAxisRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalForwardAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedProjectorCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingAdjacentPathExchange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem projectedCoordinateLower_canonicalGelfandTsetlinFibre_mem_range_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hlowGram : PositiveGelfandTsetlinFischerGram
      (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (canonicalGelfandTsetlinFibre
          (raiseWeight low row) mu hhigh hhighGram p) ∈
      LinearMap.range
        (canonicalGelfandTsetlinFibre low mu hlow hlowGram).toLinearMap := by
  let selected : FullBranchWeight low := fullBranchOfInterlaces mu hlow
  have hdom : Antitone low := hlow.antitone_ambient
  rw [canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
    low mu hlow hnstrong hdom hlowGram]
  apply canonicalFullBranch_mem_range_of_orthogonal_allRank
    low hnstrong hdom
    (canonicalFullBranchFibre_orthogonal low hnstrong) selected
  intro nu hnu q
  exact canonicalBranchProjectedLower_orthogonal_of_ne_selected
    low (raiseWeight low row) mu hlow hhigh
    (sum_raiseWeight low row) row hnstrong nu hnu p q

theorem projectedCoordinateLower_reverseInterlacingHarmonicBranch_mem_range_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch low mu hlow) := by
  have hstable : 2 * (r + 1) + 2 ≤ n := by omega
  let glow : PositiveGelfandTsetlinFischerGram
    (n := n) low mu hlow :=
      positiveGelfandTsetlinFischerGram hstable low mu hlow
  let ghigh : PositiveGelfandTsetlinFischerGram
    (n := n) (raiseWeight low row) mu hhigh :=
      positiveGelfandTsetlinFischerGram hstable
        (raiseWeight low row) mu hhigh
  let highScale : ℝ := Real.sqrt
    (canonicalGelfandTsetlinFischerGram
      (raiseWeight low row) mu hhigh ghigh)
  have hscale : highScale ≠ 0 :=
    (Real.sqrt_pos.mpr
      (canonicalGelfandTsetlinFischerGram_pos
        (raiseWeight low row) mu hhigh ghigh)).ne'
  have hinput :
      canonicalGelfandTsetlinFibre
          (raiseWeight low row) mu hhigh ghigh
          (highScale • p) =
        reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p := by
    simp [canonicalGelfandTsetlinFibre_apply, map_smul,
      smul_smul, highScale, hscale]
  have hrange :=
    projectedCoordinateLower_canonicalGelfandTsetlinFibre_mem_range_of_strongStable
      low mu row hnstrong hlow hhigh glow ghigh (highScale • p)
  rw [hinput] at hrange
  obtain ⟨q, hq⟩ := hrange
  refine ⟨(Real.sqrt
    (canonicalGelfandTsetlinFischerGram low mu hlow glow))⁻¹ • q, ?_⟩
  simpa [canonicalGelfandTsetlinFibre_apply, map_smul] using hq

theorem projectedCoordinateRaise_reverseInterlacingHarmonicBranch_mem_range
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch low mu hlow p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh) := by
  apply projectedCoordinateRaise_reverseInterlacingHarmonicBranch_mem_range_of_pathExchange
    low mu row hlow hhigh hlow.antitone_ambient 1
  · intro q
    rw [reverseInterlacingPolynomialSeed_adjacent_raise_of_diamond
      (dominantSameAxisDiamond_allRows (r + 1) (n + 1)) hlow row q]
    simp

theorem gtSelectedPhysicalAxisCompression_canonicalFibre_mem_range_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hgram : PositiveGelfandTsetlinFischerGram
      (n := n) low mu hlow)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtSelectedPhysicalAxisCompression low row
        (canonicalGelfandTsetlinFibre low mu hlow hgram p) ∈
      LinearMap.range
        (canonicalGelfandTsetlinFibre low mu hlow hgram).toLinearMap := by
  exact
    gtSelectedRowClebschRangeProjector_axisCompression_mem_canonicalFibre_range
      low mu row hlow hhigh hgram
      (projectedCoordinateRaise_reverseInterlacingHarmonicBranch_mem_range
        low mu row hlow hhigh)
      (projectedCoordinateLower_reverseInterlacingHarmonicBranch_mem_range_of_strongStable
        low mu row hnstrong hlow hhigh) p

theorem reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hgram : PositiveGelfandTsetlinFischerGram
      (n := n) low mu hlow)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low)
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor low mu hlow hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (HigherChannel.stabilizerShift (n + 1) mu))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector low (row, true)
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p) =
        gtSelectedRowClebschRangeProjector low row
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
          (reverseInterlacingHarmonicBranch low mu hlow p)) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row) •
        reverseInterlacingHarmonicBranch low mu hlow p := by
  exact reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor
    low mu hlow hgram hfinite hdom row hminor hselected
    (gtSelectedPhysicalAxisCompression_canonicalFibre_mem_range_of_strongStable
      low mu row hnstrong hlow hhigh hgram) p

end AllRankGTSelectedPhysicalAxisRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankCanonicalBoxFischerRecurrenceOfCharacteristicMinor

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedPhysicalAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisAssembly

theorem canonicalBoxAdjacentFischerRecurrence_of_minor_of_strongStable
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
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hminor : ∀ p q : HarmonicYoungSpace (n := n)
        (Weyl.flooredWeight b (n + 1)),
      gtAxisCompressedCharacteristicMinor
          (boxSignature (m := m) a (n + 1) low)
          (Weyl.flooredWeight b (n + 1))
          (boxSignature_interlaces a b hstable low)
          (hgram low) p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (HigherChannel.stabilizerShift (n + 1)
              (Weyl.flooredWeight b (n + 1))))
    (hselected : ∀ p : HarmonicYoungSpace (n := n)
        (Weyl.flooredWeight b (n + 1)),
      allRankCartanCharacteristicProjector
          (boxSignature (m := m) a (n + 1) low) (row, true)
          (canonicalGelfandTsetlinAxisTensor
            (boxSignature (m := m) a (n + 1) low)
            (Weyl.flooredWeight b (n + 1))
            (boxSignature_interlaces a b hstable low) (hgram low) p) =
        gtSelectedRowClebschRangeProjector
          (boxSignature (m := m) a (n + 1) low) row
          (canonicalGelfandTsetlinAxisTensor
            (boxSignature (m := m) a (n + 1) low)
            (Weyl.flooredWeight b (n + 1))
            (boxSignature_interlaces a b hstable low) (hgram low) p)) :
    CanonicalBoxAdjacentFischerRecurrence
      a b hstable hgram low high row := by
  let lam := boxSignature (m := m) a (n + 1) low
  let mu := Weyl.flooredWeight b (n + 1)
  have hfinite : FiniteInterlacing (n + 1) lam mu := by
    exact hstable
      ((Fintype.equivFin (RectangularVertices.Vertex (r + 1) m)).symm low)
  have hn : 2 * (r + 1) ≤ n := by
    have hbound := box_stableRange a b hstable
    omega
  let hlow : Interlaces lam mu := boxSignature_interlaces a b hstable low
  have hhigh : Interlaces (raiseWeight lam row) mu := by
    rw [← hrow]
    exact boxSignature_interlaces a b hstable high
  have hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight lam row) mu hhigh := by
    simpa only [lam, mu, hrow] using (hgram high)
  obtain ⟨p, hp⟩ :=
    DeterminantVectors.exists_nonzero_harmonicYoung_of_antitone
      hn mu (interlaces_antitone_stabilizer hlow)
  have hresult :=
    AllRankActualFischerGramRecurrence.canonicalGelfandTsetlinFischerGram_adjacent_of_projectedLower
      lam mu row hlow hhigh hlow.antitone_ambient
      (hgram low) hhighGram
      (fun q => by
        rw [ArbitraryRankInterlacingAdjacentPathExchange.reverseInterlacingPolynomialSeed_adjacent_raise_of_diamond
          (dominantSameAxisDiamond_allRows (r + 1) (n + 1)) hlow row q,
          sub_self]
        exact (youngGramRadialIdeal (r + 1) (n + 1)).zero_mem)
      (reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor_of_strongStable
        lam mu row hnstrong hlow hhigh (hgram low) hfinite
        hlow.antitone_ambient hminor hselected)
      p hp
  simpa only [CanonicalBoxAdjacentFischerRecurrence, lam, mu, hrow]
    using hresult

#print axioms canonicalBoxAdjacentFischerRecurrence_of_minor_of_strongStable

end AllRankCanonicalBoxFischerRecurrenceOfCharacteristicMinor

end

end HigherHarmonicYoung
end Spherical
end MetricCodes

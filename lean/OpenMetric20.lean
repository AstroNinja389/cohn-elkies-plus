/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 111506–114316.
-/
import OpenMetric19

set_option maxHeartbeats 800000


set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace MetricCodes

namespace Spherical

namespace HigherHarmonicYoung

noncomputable section

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTFullTransverseSameSignatureRow

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedTransverseSector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTensorRelativeCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankSelectedBranchSignature
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem tensor_mapIsometry_range_eq_of_second_range_eq
    {E F X Y Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (e : E →ₗᵢ[ℝ] F) (g : X →ₗᵢ[ℝ] Z) (h : Y →ₗᵢ[ℝ] Z)
    (heq : LinearMap.range g.toLinearMap = LinearMap.range h.toLinearMap) :
    LinearMap.range (TensorProduct.mapIsometry e g).toLinearMap =
      LinearMap.range (TensorProduct.mapIsometry e h).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | tmul v p =>
        have hmem : g p ∈ LinearMap.range h.toLinearMap := by
          rw [← heq]
          exact ⟨p, rfl⟩
        obtain ⟨q, hq⟩ := hmem
        change h q = g p at hq
        refine ⟨v ⊗ₜ[ℝ] q, ?_⟩
        change e v ⊗ₜ[ℝ] h q = e v ⊗ₜ[ℝ] g p
        rw [hq]
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | tmul v p =>
        have hmem : h p ∈ LinearMap.range g.toLinearMap := by
          rw [heq]
          exact ⟨p, rfl⟩
        obtain ⟨q, hq⟩ := hmem
        change g q = h p at hq
        refine ⟨v ⊗ₜ[ℝ] q, ?_⟩
        change e v ⊗ₜ[ℝ] g q = e v ⊗ₜ[ℝ] h p
        rw [hq]

theorem adjoint_eigen_of_range_le
    {X Y H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (I : X →ₗ[ℝ] H) (J : Y →ₗ[ℝ] H)
    (hrange : LinearMap.range J ≤ LinearMap.range I)
    (T : Module.End ℝ H) (x : H) (d : ℝ)
    (hI : I.adjoint (T x) = d • I.adjoint x) :
    J.adjoint (T x) = d • J.adjoint x := by
  apply ext_inner_left ℝ
  intro q
  obtain ⟨z, hz⟩ := hrange (show J q ∈ LinearMap.range J from ⟨q, rfl⟩)
  calc
    ⟪q, J.adjoint (T x)⟫_ℝ = ⟪J q, T x⟫_ℝ :=
      LinearMap.adjoint_inner_right J q (T x)
    _ = ⟪I z, T x⟫_ℝ := by rw [hz]
    _ = ⟪z, I.adjoint (T x)⟫_ℝ :=
      (LinearMap.adjoint_inner_right I z (T x)).symm
    _ = ⟪z, d • I.adjoint x⟫_ℝ := by rw [hI]
    _ = d * ⟪z, I.adjoint x⟫_ℝ := real_inner_smul_right z (I.adjoint x) d
    _ = d * ⟪I z, x⟫_ℝ := by rw [LinearMap.adjoint_inner_right]
    _ = d * ⟪J q, x⟫_ℝ := by rw [hz]
    _ = ⟪q, d • J.adjoint x⟫_ℝ := by
      rw [real_inner_smul_right, LinearMap.adjoint_inner_right]

theorem gtTransverseTensorEmbedding_range_eq_selectedFull
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hdom : Antitone lam)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    LinearMap.range (gtTransverseTensorEmbedding lam mu h hgram).toLinearMap =
      LinearMap.range
        (gtFullTransverseEmbedding lam hn (fullBranchOfInterlaces mu h)).toLinearMap := by
  exact tensor_mapIsometry_range_eq_of_second_range_eq
    (gtTransverseEuclideanIsometry n)
    (canonicalGelfandTsetlinFibre lam mu h hgram)
    (canonicalFullBranchFibre lam hn (fullBranchOfInterlaces mu h))
    (canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
      lam mu h hn hdom hgram)

theorem negativeSector_shortTensor_adjoint_eigen
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (p : HarmonicYoungSpace (n := n) mu) :
    let I := gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hnuGram
    let B := normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise
    let d := gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
        (.inr (row, false))
    I.toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam (B p)) =
        d • I.toLinearMap.adjoint (B p) := by
  dsimp
  let c : ℝ := (Real.sqrt
    (internalRowLowerGramScalar (raiseWeight mu row) row *
      weylEdgeRatio n mu row))⁻¹
  let C := youngClebschRaise (n := n) (raiseWeight mu row) mu
    (sum_raiseWeight mu row) row
  have hphase :
      normalizedGTTransverseNegativeSector lam mu kappa row
          hnu hnuGram hfinite hraise p =
        c • gtTransverseNegativeSector lam mu row hnu hnuGram p := by
    change (normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise).toLinearMap p = _
    rw [normalizedGTTransverseNegativeSector_toLinearMap]
    rfl
  have hself :
      (gtTransverseTensorEmbedding lam (raiseWeight mu row)
          hnu hnuGram).toLinearMap.adjoint
        (gtTransverseNegativeSector lam mu row hnu hnuGram p) = C p := by
    exact LinearMap.congr_fun
      (gtTransverseTensorEmbedding lam (raiseWeight mu row)
        hnu hnuGram).adjoint_comp_self' (C p)
  rw [hphase, map_smul, map_smul, map_smul,
    gtTransverseNegativeSector_relativeCasimir_adjoint_compression,
    hself]
  exact smul_comm _ _ _

theorem negativeSector_selectedFullTensor_adjoint_eigen
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    let J := gtFullTransverseEmbedding lam hn
      (fullBranchOfInterlaces (raiseWeight mu row) hnu)
    let B := normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise
    let d := gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
        (.inr (row, false))
    J.toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam (B p)) =
        d • J.toLinearMap.adjoint (B p) := by
  dsimp
  apply adjoint_eigen_of_range_le
    (gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hnuGram).toLinearMap
    (gtFullTransverseEmbedding lam hn
      (fullBranchOfInterlaces (raiseWeight mu row) hnu)).toLinearMap
    (le_of_eq
      (gtTransverseTensorEmbedding_range_eq_selectedFull
        lam (raiseWeight mu row) hnu hn hnu.antitone_ambient hnuGram).symm)
    (gtRelativeCasimir (n := n + 1) lam)
    (normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise p)
    (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
        (.inr (row, false)))
  exact negativeSector_shortTensor_adjoint_eigen
    lam mu kappa row hnu hnuGram hfinite hraise p

theorem positiveSector_shortTensor_adjoint_eigen
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    let I := gtTransverseTensorEmbedding lam nu hnu hnuGram
    let B := normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram
    let d := gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
        (.inr (row, true))
    I.toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam (B p)) =
        d • I.toLinearMap.adjoint (B p) := by
  dsimp
  let c : ℝ := (Real.sqrt (internalRowLowerGramScalar mu row))⁻¹
  let C := youngClebschLower (n := n) nu mu
    (by rw [hmunu]; exact sum_raiseWeight nu row) row
  have hphase :
      normalizedGTTransversePositiveSector
          lam mu nu row hmunu hmu hnu hnuGram p =
        c • gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram p := by
    change (normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram).toLinearMap p = _
    rw [normalizedGTTransversePositiveSector_toLinearMap]
    rfl
  have hself :
      (gtTransverseTensorEmbedding lam nu hnu hnuGram).toLinearMap.adjoint
        (gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram p) =
          C p := by
    exact LinearMap.congr_fun
      (gtTransverseTensorEmbedding lam nu hnu hnuGram).adjoint_comp_self'
      (C p)
  rw [hphase, map_smul, map_smul, map_smul,
    gtTransversePositiveSector_relativeCasimir_adjoint_compression,
    hself]
  exact smul_comm _ _ _

theorem positiveSector_selectedFullTensor_adjoint_eigen
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    let J := gtFullTransverseEmbedding lam hn (fullBranchOfInterlaces nu hnu)
    let B := normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram
    let d := gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
        (.inr (row, true))
    J.toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam (B p)) =
        d • J.toLinearMap.adjoint (B p) := by
  dsimp
  apply adjoint_eigen_of_range_le
    (gtTransverseTensorEmbedding lam nu hnu hnuGram).toLinearMap
    (gtFullTransverseEmbedding lam hn
      (fullBranchOfInterlaces nu hnu)).toLinearMap
    (le_of_eq
      (gtTransverseTensorEmbedding_range_eq_selectedFull
        lam nu hnu hn hnu.antitone_ambient hnuGram).symm)
    (gtRelativeCasimir (n := n + 1) lam)
    (normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram p)
    (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
        (.inr (row, true)))
  exact positiveSector_shortTensor_adjoint_eigen
    lam mu nu row hmunu hmu hnu hnuGram p

end AllRankGTFullTransverseSameSignatureRow

end

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace AllRankGTWallFullTransverseFactorization

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem gtWallCanonicalFullBranchFibre_range_eq_fullBranch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    LinearMap.range (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap =
      LinearMap.range (canonicalFullBranchFibre lam hn
        (gtWallFullBranch lam mu h hlast)).toLinearMap := by
  unfold gtWallCanonicalFullBranchFibre
  have transport_range_eq {signature : Fin (r + 2) → ℕ}
      (hsignature :
        fullBranchSignature (gtWallFullBranch lam mu h hlast) = signature) :
      LinearMap.range
          (hsignature ▸
            (canonicalFullBranchFibre lam hn
              (gtWallFullBranch lam mu h hlast))).toLinearMap =
        LinearMap.range
          (canonicalFullBranchFibre lam hn
            (gtWallFullBranch lam mu h hlast)).toLinearMap := by
    subst signature
    rfl
  exact transport_range_eq (gtWallFullBranch_signature lam mu h hlast)

theorem gtTransverseWallTensorEmbedding_range_eq_fullTransverse
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    LinearMap.range
        (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap =
      LinearMap.range
        (gtFullTransverseEmbedding lam hn
          (gtWallFullBranch lam mu h hlast)).toLinearMap := by
  change
    LinearMap.range
      (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
        (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap) =
      LinearMap.range
        (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
          (canonicalFullBranchFibre lam hn
            (gtWallFullBranch lam mu h hlast)).toLinearMap)
  rw [TensorProduct.range_map, TensorProduct.range_map,
    gtWallCanonicalFullBranchFibre_range_eq_fullBranch
      lam mu h hn hlast]

theorem normalizedGTTransverseWallSector_range_le_fullTransverse
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    LinearMap.range
        (normalizedGTTransverseWallSector
          lam mu h hn hlast).toLinearMap ≤
      LinearMap.range
        (gtFullTransverseEmbedding lam hn
          (gtWallFullBranch lam mu h hlast)).toLinearMap := by
  rw [← gtTransverseWallTensorEmbedding_range_eq_fullTransverse
    lam mu h hn hlast]
  rintro _ ⟨p, rfl⟩
  change normalizedGTTransverseWallSector lam mu h hn hlast p ∈ _
  rw [normalizedGTTransverseWallSector_apply]
  change
    (Real.sqrt (MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorGram.gtWallSectorGram n mu))⁻¹ •
      (gtTransverseWallTensorEmbedding lam mu h hn hlast)
        ((youngClebschRaise
          (raiseWeight
            (appendZeroWeight mu)
            (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight
            (appendZeroWeight mu)
            (Fin.last (r + 1)))
          (Fin.last (r + 1)))
            ((appendZeroRowIsometryEquiv mu) p)) ∈ _
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

end AllRankGTWallFullTransverseFactorization

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransversePhysicalDiagonalColumn

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTFullTransverseSameSignatureRow
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallFullTransverseFactorization
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem normalizedWallSector_shortTensor_adjoint_eigen
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (p : HarmonicYoungSpace (n := n) mu) :
    let I := gtTransverseWallTensorEmbedding lam mu h hn hlast
    let B := normalizedGTTransverseWallSector lam mu h hn hlast
    let d := -(wallShift (n + 1) (r + 1))
    I.toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam (B p)) =
        d • I.toLinearMap.adjoint (B p) := by
  dsimp
  let c : ℝ := (Real.sqrt (gtWallSectorGram n mu))⁻¹
  let C :=
    (youngClebschRaise (n := n)
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (appendZeroWeight mu)
      (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (Fin.last (r + 1))).comp
        (appendZeroRowIsometryEquiv (n := n) mu).toLinearMap
  have hphase :
      normalizedGTTransverseWallSector lam mu h hn hlast p =
        c • gtTransverseWallSector lam mu h hn hlast p := by
    change (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap p = _
    rw [normalizedGTTransverseWallSector_toLinearMap]
    rfl
  have hself :
      (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap.adjoint
        (gtTransverseWallSector lam mu h hn hlast p) = C p := by
    exact LinearMap.congr_fun
      (gtTransverseWallTensorEmbedding lam mu h hn hlast).adjoint_comp_self'
      (C p)
  rw [map_smul, map_smul, map_smul,
    gtTransverseWallSector_relativeCasimir_compression,
    hself]
  exact smul_comm _ _ _

theorem normalizedWallSector_selectedFullTensor_adjoint_eigen
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (p : HarmonicYoungSpace (n := n) mu) :
    let J := gtFullTransverseEmbedding lam hn
      (gtWallFullBranch lam mu h hlast)
    let B := normalizedGTTransverseWallSector lam mu h hn hlast
    let d := -(wallShift (n + 1) (r + 1))
    J.toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam (B p)) =
        d • J.toLinearMap.adjoint (B p) := by
  dsimp
  apply adjoint_eigen_of_range_le
    (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap
    (gtFullTransverseEmbedding lam hn
      (gtWallFullBranch lam mu h hlast)).toLinearMap
    (le_of_eq
      (gtTransverseWallTensorEmbedding_range_eq_fullTransverse
        lam mu h hn hlast).symm)
    (gtRelativeCasimir (n := n + 1) lam)
    (normalizedGTTransverseWallSector lam mu h hn hlast p)
    (-(wallShift (n + 1) (r + 1)))
  exact normalizedWallSector_shortTensor_adjoint_eigen
    lam mu h hn hlast p

end AllRankGTTransversePhysicalDiagonalColumn

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseWrongBranchCompression

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirPureAxis
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTangentialCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTensorRelativeCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGTFullCrossOrthogonality
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem transverseStabilizerIsometry_adjoint_comp_of_orthogonal
    {s t r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (source : Fin (s + 1) → ℕ) (target : Fin (t + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) source →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (G : HarmonicYoungSpace (n := n) target →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (horth : F.toLinearMap.adjoint.comp G.toLinearMap = 0) :
    (transverseTensorEmbeddingOfStabilizerIsometry
      lam source F).toLinearMap.adjoint.comp
        (transverseTensorEmbeddingOfStabilizerIsometry
          lam target G).toLinearMap = 0 := by
  change
    (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
      F.toLinearMap).adjoint.comp
      (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
        G.toLinearMap) = 0
  rw [TensorProduct.adjoint_map]
  apply TensorProduct.ext
  ext v p
  have hz := LinearMap.congr_fun horth p
  change F.toLinearMap.adjoint (G p) = 0 at hz
  change
    (gtTransverseEuclideanIsometry n).toLinearMap.adjoint
        (gtTransverseEuclideanIsometry n v) ⊗ₜ[ℝ]
      F.toLinearMap.adjoint (G p) = 0
  rw [hz, TensorProduct.tmul_zero]

theorem transverseStabilizerIsometry_rotationTerm_cross
    {s t r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (source : Fin (s + 1) → ℕ) (target : Fin (t + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) source →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (G : HarmonicYoungSpace (n := n) target →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (a b : Fin (n + 1)) :
    (transverseTensorEmbeddingOfStabilizerIsometry
      lam source F).toLinearMap.adjoint.comp
        ((TensorProduct.map (euclideanAmbientRotation a b)
          (youngAmbientRotation lam a b)).comp
          (transverseTensorEmbeddingOfStabilizerIsometry
            lam target G).toLinearMap) =
      TensorProduct.map
        ((gtTransverseEuclideanIsometry n).toLinearMap.adjoint.comp
          ((euclideanAmbientRotation a b).comp
            (gtTransverseEuclideanIsometry n).toLinearMap))
        (F.toLinearMap.adjoint.comp
          ((youngAmbientRotation lam a b).comp G.toLinearMap)) := by
  change
    (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
      F.toLinearMap).adjoint.comp
      ((TensorProduct.map (euclideanAmbientRotation a b)
        (youngAmbientRotation lam a b)).comp
        (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
          G.toLinearMap)) = _
  rw [TensorProduct.adjoint_map]
  apply TensorProduct.ext
  ext v p
  rfl

theorem transverseStabilizerIsometry_mixedRotation_cross_eq_zero
    {s t r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (source : Fin (s + 1) → ℕ) (target : Fin (t + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) source →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (G : HarmonicYoungSpace (n := n) target →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (horth : F.toLinearMap.adjoint.comp G.toLinearMap = 0)
    (hG : ∀ a b : Fin n,
      G.toLinearMap.comp (youngAmbientRotation target a b) =
        (youngAmbientRotation lam a.castSucc b.castSucc).comp G.toLinearMap) :
    (transverseTensorEmbeddingOfStabilizerIsometry
      lam source F).toLinearMap.adjoint.comp
        ((gtMixedRotationOperator (n := n + 1) lam).comp
          (transverseTensorEmbeddingOfStabilizerIsometry
            lam target G).toLinearMap) = 0 := by
  let I := (transverseTensorEmbeddingOfStabilizerIsometry
    lam source F).toLinearMap
  let J := (transverseTensorEmbeddingOfStabilizerIsometry
    lam target G).toLinearMap
  have htangential (a b : Fin n) :
      I.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation a.castSucc b.castSucc)
          (youngAmbientRotation lam a.castSucc b.castSucc)).comp J) = 0 := by
    change
      (transverseTensorEmbeddingOfStabilizerIsometry
        lam source F).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation a.castSucc b.castSucc)
          (youngAmbientRotation lam a.castSucc b.castSucc)).comp
          (transverseTensorEmbeddingOfStabilizerIsometry
            lam target G).toLinearMap) = 0
    rw [transverseStabilizerIsometry_rotationTerm_cross]
    have hz : F.toLinearMap.adjoint.comp
        ((youngAmbientRotation lam a.castSucc b.castSucc).comp G.toLinearMap) = 0 := by
      rw [← hG a b, ← LinearMap.comp_assoc, horth, LinearMap.zero_comp]
    rw [hz]
    apply TensorProduct.ext
    ext v p
    simp
  have hcross (a : Fin n) :
      I.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation a.castSucc (Fin.last n))
          (youngAmbientRotation lam a.castSucc (Fin.last n))).comp J) = 0 := by
    change
      (transverseTensorEmbeddingOfStabilizerIsometry
        lam source F).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation a.castSucc (Fin.last n))
          (youngAmbientRotation lam a.castSucc (Fin.last n))).comp
          (transverseTensorEmbeddingOfStabilizerIsometry
            lam target G).toLinearMap) = 0
    rw [transverseStabilizerIsometry_rotationTerm_cross,
      gtTransverseEuclideanIsometry_cross_rotation_compression]
    apply TensorProduct.ext
    ext v p
    simp
  have hcrossSwap (a : Fin n) :
      I.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation (Fin.last n) a.castSucc)
          (youngAmbientRotation lam (Fin.last n) a.castSucc)).comp J) = 0 := by
    change
      (transverseTensorEmbeddingOfStabilizerIsometry
        lam source F).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation (Fin.last n) a.castSucc)
          (youngAmbientRotation lam (Fin.last n) a.castSucc)).comp
          (transverseTensorEmbeddingOfStabilizerIsometry
            lam target G).toLinearMap) = 0
    rw [transverseStabilizerIsometry_rotationTerm_cross,
      gtTransverseEuclideanIsometry_cross_rotation_compression_swap]
    apply TensorProduct.ext
    ext v p
    simp
  have hlast :
      I.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation (Fin.last n) (Fin.last n))
          (youngAmbientRotation lam (Fin.last n) (Fin.last n))).comp J) = 0 := by
    have hzero : euclideanAmbientRotation (Fin.last n) (Fin.last n) = 0 := by
      apply LinearMap.ext
      intro v
      simp [euclideanAmbientRotation_apply]
    change
      (transverseTensorEmbeddingOfStabilizerIsometry
        lam source F).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation (Fin.last n) (Fin.last n))
          (youngAmbientRotation lam (Fin.last n) (Fin.last n))).comp
          (transverseTensorEmbeddingOfStabilizerIsometry
            lam target G).toLinearMap) = 0
    rw [transverseStabilizerIsometry_rotationTerm_cross, hzero]
    simp
  unfold gtMixedRotationOperator
  change I.adjoint.comp ((∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
    TensorProduct.map (euclideanAmbientRotation a b)
      (youngAmbientRotation lam a b)).comp J) = 0
  apply TensorProduct.ext'
  intro v p
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    LinearMap.zero_apply]
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc]
  have htangential' (a b : Fin n) :=
    LinearMap.congr_fun (htangential a b) (v ⊗ₜ[ℝ] p)
  have hcross' (a : Fin n) :=
    LinearMap.congr_fun (hcross a) (v ⊗ₜ[ℝ] p)
  have hcrossSwap' (a : Fin n) :=
    LinearMap.congr_fun (hcrossSwap a) (v ⊗ₜ[ℝ] p)
  have hlast' := LinearMap.congr_fun hlast (v ⊗ₜ[ℝ] p)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    at htangential' hcross' hcrossSwap' hlast'
  simp only [htangential', hcross', hcrossSwap', hlast',
    Finset.sum_const_zero, add_zero]

theorem transverseStabilizerIsometry_relativeCasimir_cross_eq_zero
    {s t r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (source : Fin (s + 1) → ℕ) (target : Fin (t + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) source →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (G : HarmonicYoungSpace (n := n) target →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (horth : F.toLinearMap.adjoint.comp G.toLinearMap = 0)
    (hG : ∀ a b : Fin n,
      G.toLinearMap.comp (youngAmbientRotation target a b) =
        (youngAmbientRotation lam a.castSucc b.castSucc).comp G.toLinearMap) :
    (transverseTensorEmbeddingOfStabilizerIsometry
      lam source F).toLinearMap.adjoint.comp
        ((gtRelativeCasimir (n := n + 1) lam).comp
          (transverseTensorEmbeddingOfStabilizerIsometry
            lam target G).toLinearMap) = 0 := by
  rw [gtRelativeCasimir_eq_scalar_sub_mixed]
  simp only [LinearMap.sub_comp, LinearMap.smul_comp,
    LinearMap.id_comp, LinearMap.comp_sub, LinearMap.comp_smul]
  rw [transverseStabilizerIsometry_adjoint_comp_of_orthogonal
    lam source target F G horth,
    transverseStabilizerIsometry_mixedRotation_cross_eq_zero
      lam source target F G horth hG]
  simp

theorem canonicalFullBranchFibre_adjoint_comp_of_ne
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1)
    (branch selected : FullBranchWeight lam)
    (hne : branch ≠ selected) :
    (canonicalFullBranchFibre lam hn branch).toLinearMap.adjoint.comp
      (canonicalFullBranchFibre lam hn selected).toLinearMap = 0 := by
  apply LinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, inner_zero_right]
  rw [LinearMap.adjoint_inner_right]
  exact canonicalFullBranchFibre_orthogonal lam hn branch selected hne q p

theorem canonicalFullBranchFibre_adjoint_canonicalGelfandTsetlinFibre_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ fullBranchOfInterlaces mu h) :
    (canonicalFullBranchFibre lam hn branch).toLinearMap.adjoint.comp
      (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap = 0 := by
  apply LinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, inner_zero_right]
  rw [LinearMap.adjoint_inner_right]
  exact (real_inner_comm
    (canonicalGelfandTsetlinFibre lam mu h hgram p)
    (canonicalFullBranchFibre lam hn branch q)).trans
      (canonicalGelfandTsetlinFibre_fullBranch_orthogonal_of_ne_selected
        lam mu h hn hgram branch hwrong p q)

theorem gtFullTransverseEmbedding_relativeCasimir_cross_physical_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ fullBranchOfInterlaces mu h) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      ((gtRelativeCasimir (n := n + 1) lam).comp
        (gtTransverseTensorEmbedding lam mu h hgram).toLinearMap) = 0 := by
  exact transverseStabilizerIsometry_relativeCasimir_cross_eq_zero
    lam (fullBranchSignature branch) mu
    (canonicalFullBranchFibre lam hn branch)
    (canonicalGelfandTsetlinFibre lam mu h hgram)
    (canonicalFullBranchFibre_adjoint_canonicalGelfandTsetlinFibre_eq_zero
      lam mu h hn hgram branch hwrong)
    (canonicalGelfandTsetlinFibre_rotation_intertwine lam mu h hgram)

theorem gtFullTransverseEmbedding_negativeRelativeCasimir_eq_zero_of_wrong_branch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ fullBranchOfInterlaces (raiseWeight mu row) hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam
        (gtTransverseNegativeSector lam mu row hnu hnuGram p)) = 0 := by
  have hz := LinearMap.congr_fun
    (gtFullTransverseEmbedding_relativeCasimir_cross_physical_eq_zero
      lam (raiseWeight mu row) hnu hn hnuGram branch hwrong)
    (youngClebschRaise (raiseWeight mu row) mu
      (sum_raiseWeight mu row) row p)
  exact hz

theorem gtFullTransverseEmbedding_positiveRelativeCasimir_eq_zero_of_wrong_branch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ fullBranchOfInterlaces nu hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam
        (gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram p)) = 0 := by
  have hz := LinearMap.congr_fun
    (gtFullTransverseEmbedding_relativeCasimir_cross_physical_eq_zero
      lam nu hnu hn hnuGram branch hwrong)
    (youngClebschLower nu mu
      (by rw [hmunu]; exact sum_raiseWeight nu row) row p)
  exact hz

theorem gtFullTransverseEmbedding_normalizedNegativeRelativeCasimir_eq_zero_of_wrong_branch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ fullBranchOfInterlaces (raiseWeight mu row) hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam
        (normalizedGTTransverseNegativeSector lam mu kappa row
          hnu hnuGram hfinite hraise p)) = 0 := by
  change
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam
        ((normalizedGTTransverseNegativeSector lam mu kappa row
          hnu hnuGram hfinite hraise).toLinearMap p)) = 0
  rw [normalizedGTTransverseNegativeSector_toLinearMap,
    LinearMap.smul_apply, map_smul, map_smul,
    gtFullTransverseEmbedding_negativeRelativeCasimir_eq_zero_of_wrong_branch
      lam mu row hnu hnuGram hn branch hwrong p, smul_zero]

theorem gtFullTransverseEmbedding_normalizedPositiveRelativeCasimir_eq_zero_of_wrong_branch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ fullBranchOfInterlaces nu hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam
        (normalizedGTTransversePositiveSector lam mu nu row
          hmunu hmu hnu hnuGram p)) = 0 := by
  change
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam
        ((normalizedGTTransversePositiveSector lam mu nu row
          hmunu hmu hnu hnuGram).toLinearMap p)) = 0
  rw [normalizedGTTransversePositiveSector_toLinearMap,
    LinearMap.smul_apply, map_smul, map_smul,
    gtFullTransverseEmbedding_positiveRelativeCasimir_eq_zero_of_wrong_branch
      lam mu nu row hmunu hnu hnuGram hn branch hwrong p, smul_zero]

end AllRankGTTransverseWrongBranchCompression

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTWallTransverseCrossOrthogonality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWrongBranchCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem canonicalFullBranchFibre_adjoint_transport_of_ne_metriccodes2_f07c51ce
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (branch selected : FullBranchWeight lam)
    (signature : Fin (r + 2) → ℕ)
    (hsignature : fullBranchSignature selected = signature)
    (hwrong : branch ≠ selected) :
    (canonicalFullBranchFibre lam hn branch).toLinearMap.adjoint.comp
      (hsignature ▸ (canonicalFullBranchFibre lam hn selected)).toLinearMap = 0 := by
  subst signature
  exact canonicalFullBranchFibre_adjoint_comp_of_ne
    lam hn branch selected hwrong

theorem canonicalFullBranchFibre_adjoint_wallCanonicalFullBranchFibre_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ gtWallFullBranch lam mu h hlast) :
    (canonicalFullBranchFibre lam hn branch).toLinearMap.adjoint.comp
      (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap = 0 := by
  exact canonicalFullBranchFibre_adjoint_transport_of_ne_metriccodes2_f07c51ce
    lam hn branch (gtWallFullBranch lam mu h hlast)
    (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
    (gtWallFullBranch_signature lam mu h hlast) hwrong

theorem gtFullTransverseEmbedding_adjoint_wallTensorEmbedding_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ gtWallFullBranch lam mu h hlast) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap = 0 := by
  exact transverseStabilizerIsometry_adjoint_comp_of_orthogonal
    lam (fullBranchSignature branch)
    (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
    (canonicalFullBranchFibre lam hn branch)
    (gtWallCanonicalFullBranchFibre lam mu h hn hlast)
    (canonicalFullBranchFibre_adjoint_wallCanonicalFullBranchFibre_eq_zero
      lam mu h hn hlast branch hwrong)

theorem gtFullTransverseEmbedding_relativeCasimir_cross_wallTensorEmbedding_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ gtWallFullBranch lam mu h hlast) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      ((gtRelativeCasimir (n := n + 1) lam).comp
        (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap) = 0 := by
  exact transverseStabilizerIsometry_relativeCasimir_cross_eq_zero
    lam (fullBranchSignature branch)
    (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
    (canonicalFullBranchFibre lam hn branch)
    (gtWallCanonicalFullBranchFibre lam mu h hn hlast)
    (canonicalFullBranchFibre_adjoint_wallCanonicalFullBranchFibre_eq_zero
      lam mu h hn hlast branch hwrong)
    (gtWallCanonicalFullBranchFibre_rotation_intertwine
      lam mu h hn hlast)

theorem gtFullTransverseEmbedding_adjoint_wallSector_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ gtWallFullBranch lam mu h hlast) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      (gtTransverseWallSector lam mu h hn hlast) = 0 := by
  unfold gtTransverseWallSector
  rw [← LinearMap.comp_assoc,
    gtFullTransverseEmbedding_adjoint_wallTensorEmbedding_eq_zero
      lam mu h hn hlast branch hwrong, LinearMap.zero_comp]

theorem gtFullTransverseEmbedding_relativeCasimir_cross_wallSector_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ gtWallFullBranch lam mu h hlast) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      ((gtRelativeCasimir (n := n + 1) lam).comp
        (gtTransverseWallSector lam mu h hn hlast)) = 0 := by
  unfold gtTransverseWallSector
  calc
    _ = ((gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      ((gtRelativeCasimir (n := n + 1) lam).comp
        (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap)).comp
        ((youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1))).comp
            (appendZeroRowIsometryEquiv mu).toLinearMap) := by
              ext p
              rfl
    _ = 0 := by
      rw [gtFullTransverseEmbedding_relativeCasimir_cross_wallTensorEmbedding_eq_zero
        lam mu h hn hlast branch hwrong, LinearMap.zero_comp]

theorem gtFullTransverseEmbedding_adjoint_normalizedWallSector_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ gtWallFullBranch lam mu h hlast) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap = 0 := by
  rw [normalizedGTTransverseWallSector_toLinearMap, LinearMap.comp_smul,
    gtFullTransverseEmbedding_adjoint_wallSector_eq_zero
      lam mu h hn hlast branch hwrong, smul_zero]

theorem gtFullTransverseEmbedding_relativeCasimir_cross_normalizedWallSector_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (branch : FullBranchWeight lam)
    (hwrong : branch ≠ gtWallFullBranch lam mu h hlast) :
    (gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint.comp
      ((gtRelativeCasimir (n := n + 1) lam).comp
        (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap) = 0 := by
  rw [normalizedGTTransverseWallSector_toLinearMap, LinearMap.comp_smul,
    LinearMap.comp_smul,
    gtFullTransverseEmbedding_relativeCasimir_cross_wallSector_eq_zero
      lam mu h hn hlast branch hwrong, smul_zero]

end AllRankGTWallTransverseCrossOrthogonality

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTPhysicalWallAdditiveColumn

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTActualAxisTransverseDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedWallCharacteristicAnnihilation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalRetainedAdditiveColumn
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCrossBlock
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedMuAxisProjectionVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransversePhysicalDiagonalColumn
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseArrowheadRow
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallFullTransverseFactorization
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCrossOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem adjoint_eq_adjoint_isometric_range_projection_metriccodes2_c0c59de2
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (A : E →ₗᵢ[ℝ] F) (C : G →ₗ[ℝ] F)
    (hCA : LinearMap.range C ≤ LinearMap.range A.toLinearMap)
    (x : F) :
    C.adjoint x = C.adjoint (A (A.toLinearMap.adjoint x)) := by
  apply ext_inner_left ℝ
  intro p
  obtain ⟨q, hq⟩ := hCA ⟨p, rfl⟩
  change A q = C p at hq
  calc
    ⟪p, C.adjoint x⟫_ℝ = ⟪C p, x⟫_ℝ :=
      LinearMap.adjoint_inner_right C p x
    _ = ⟪A q, x⟫_ℝ := by rw [hq]
    _ = ⟪q, A.toLinearMap.adjoint x⟫_ℝ :=
      (LinearMap.adjoint_inner_right A.toLinearMap q x).symm
    _ = ⟪A q, A (A.toLinearMap.adjoint x)⟫_ℝ :=
      (A.inner_map_map q (A.toLinearMap.adjoint x)).symm
    _ = ⟪C p, A (A.toLinearMap.adjoint x)⟫_ℝ := by rw [hq]
    _ = ⟪p, C.adjoint (A (A.toLinearMap.adjoint x))⟫_ℝ :=
      (LinearMap.adjoint_inner_right C p _).symm

theorem gtRelativeCasimir_normalizedWallSector_additiveColumn
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    let hw : 2 * (r + 1) + 5 ≤ n + 1 := by omega
    let B := normalizedGTTransverseWallSector lam mu h hw hlast
    (gtRelativeCasimir (n := n + 1) lam).comp B.toLinearMap =
      (-(wallShift (n + 1) (r + 1))) • B.toLinearMap +
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp
          (gtTransverseAxisCrossBlock lam mu h hgram B.toLinearMap) := by
  dsimp
  let hw : 2 * (r + 1) + 5 ≤ n + 1 := by omega
  let B := normalizedGTTransverseWallSector lam mu h hw hlast
  let A := canonicalGelfandTsetlinAxisTensor lam mu h hgram
  let K := gtTransverseAxisCrossBlock lam mu h hgram B.toLinearMap
  let selected := fullBranchOfInterlaces mu h
  let wall := gtWallFullBranch lam mu h hlast
  change
    (gtRelativeCasimir (n := n + 1) lam).comp B.toLinearMap =
      (-(wallShift (n + 1) (r + 1))) • B.toLinearMap + A.comp K
  apply gtRelativeCasimir_comp_eq_smul_add_of_orthogonal_full_block_rows
    lam hw h.antitone_ambient B.toLinearMap A K
      (-(wallShift (n + 1) (r + 1)))
  · intro branch
    apply LinearMap.ext
    intro p
    apply ext_inner_left ℝ
    intro q
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, inner_zero_right]
    rw [LinearMap.adjoint_inner_right]
    obtain ⟨z, hz⟩ :=
      normalizedGTTransverseWallSector_range_le_fullTransverse
        lam mu h hw hlast (show B p ∈ LinearMap.range B.toLinearMap from ⟨p, rfl⟩)
    change gtFullTransverseEmbedding lam hw wall z = B p at hz
    change ⟪gtFullAxisEmbedding lam hw branch q, B p⟫_ℝ = 0
    rw [← hz]
    exact gtFullAxisEmbedding_inner_transverse_eq_zero
      lam hw branch wall q z
  · intro branch
    apply LinearMap.ext
    intro p
    apply ext_inner_left ℝ
    intro q
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, inner_zero_right]
    rw [LinearMap.adjoint_inner_right]
    have hp : A p ∈ LinearMap.range
        (gtFullAxisEmbedding lam hw selected).toLinearMap := by
      rw [gtFullAxisEmbedding_selected_range_eq_canonicalAxis
        lam mu h hw hgram]
      exact ⟨p, rfl⟩
    obtain ⟨z, hz⟩ := hp
    change gtFullAxisEmbedding lam hw selected z = A p at hz
    rw [← hz, real_inner_comm]
    exact gtFullAxisEmbedding_inner_transverse_eq_zero
      lam hw selected branch z q
  · intro branch
    by_cases hbranch : branch = selected
    · subst branch
      apply LinearMap.ext
      intro p
      change
        (gtFullAxisEmbedding lam hw selected).toLinearMap.adjoint
            (gtRelativeCasimir (n := n + 1) lam (B p)) =
          (gtFullAxisEmbedding lam hw selected).toLinearMap.adjoint
            (A (K p))
      have hrange :
          LinearMap.range
            (gtFullAxisEmbedding lam hw selected).toLinearMap ≤
              LinearMap.range
                (canonicalGelfandTsetlinAxisIsometry lam mu h hgram).toLinearMap := by
        rw [gtFullAxisEmbedding_selected_range_eq_canonicalAxis
          lam mu h hw hgram]
      have hproj := adjoint_eq_adjoint_isometric_range_projection_metriccodes2_c0c59de2
        (canonicalGelfandTsetlinAxisIsometry lam mu h hgram)
        (gtFullAxisEmbedding lam hw selected).toLinearMap hrange
        (gtRelativeCasimir (n := n + 1) lam (B p))
      change
        (gtFullAxisEmbedding lam hw selected).toLinearMap.adjoint
            (gtRelativeCasimir (n := n + 1) lam (B p)) =
          (gtFullAxisEmbedding lam hw selected).toLinearMap.adjoint
            (A (A.adjoint
              (gtRelativeCasimir (n := n + 1) lam (B p)))) at hproj
      exact hproj
    · have hsignature : fullBranchSignature branch ≠ appendZeroWeight mu := by
        intro heq
        apply hbranch
        apply fullBranchSignature_injective lam
        simpa [selected,
          fullBranchOfInterlaces_signature_eq_appendZeroWeight] using heq
      have hleft :
          (gtFullAxisEmbedding lam hw branch).toLinearMap.adjoint.comp
            ((gtRelativeCasimir (n := n + 1) lam).comp B.toLinearMap) = 0 := by
        apply LinearMap.ext
        intro p
        exact gtFullAxisEmbedding_adjoint_relativeCasimir_stabilizerSector_eq_zero
          lam mu h hn branch hsignature B.toLinearMap
          (normalizedGTTransverseWallSector_rotation_intertwine
            lam mu h hw hlast) p
      rw [hleft]
      apply Eq.symm
      apply LinearMap.ext
      intro p
      apply ext_inner_left ℝ
      intro q
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, inner_zero_right]
      rw [LinearMap.adjoint_inner_right]
      have hp : A (K p) ∈ LinearMap.range
          (gtFullAxisEmbedding lam hw selected).toLinearMap := by
        rw [gtFullAxisEmbedding_selected_range_eq_canonicalAxis
          lam mu h hw hgram]
        exact ⟨K p, rfl⟩
      obtain ⟨z, hz⟩ := hp
      change gtFullAxisEmbedding lam hw selected z = A (K p) at hz
      rw [← hz]
      exact gtFullAxisEmbedding_orthogonal
        lam hw branch selected hbranch q z
  · intro branch
    by_cases hbranch : branch = wall
    · subst branch
      apply LinearMap.ext
      intro p
      exact normalizedWallSector_selectedFullTensor_adjoint_eigen
        lam mu h hw hlast p
    · rw [gtFullTransverseEmbedding_relativeCasimir_cross_normalizedWallSector_eq_zero
        lam mu h hw hlast branch hbranch,
        gtFullTransverseEmbedding_adjoint_normalizedWallSector_eq_zero
          lam mu h hw hlast branch hbranch,
        smul_zero]

end AllRankGTPhysicalWallAdditiveColumn

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace AllRankGTTransverseEigenNodeSeparation

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement

theorem negativeStabilizerNode_ne_signedAmbientNode_of_valid_raise
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1))
    (hraise : Interlaces lam (raiseWeight mu row))
    (channel : Fin (r + 2) × Bool) :
    gtStabilizerArrowheadNode
        (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, false)) ≠
      signedNode (ambientShift (n + 1) lam) channel := by
  have hweight : mu row < lam row.castSucc := by
    have hh := (hraise row).1
    simpa [raiseWeight] using hh
  have hweightR : (mu row : ℝ) < (lam row.castSucc : ℝ) := by
    exact_mod_cast hweight
  have hupper :
      stabilizerShift (n + 1) mu row + 1 / 2 <
        ambientShift (n + 1) lam row.castSucc := by
    simp only [stabilizerShift, ambientShift, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one]
    linarith
  have hlower :
      ambientShift (n + 1) lam row.succ <
        stabilizerShift (n + 1) mu row + 1 / 2 := by
    linarith [hfinite.stabilizerShift_ge_succ row]
  rcases channel with ⟨j, sign⟩
  cases sign
  · simp [gtStabilizerArrowheadNode_neg, signedNode]
    intro heq
    have hcoord :
        stabilizerShift (n + 1) mu row + 1 / 2 =
          ambientShift (n + 1) lam j := by linarith
    by_cases hji : j ≤ row.castSucc
    · have hmono := hfinite.ambientShift_strictAnti.antitone hji
      linarith
    · have hij : row.succ ≤ j := by
        have hlt : row.castSucc < j := lt_of_not_ge hji
        apply Fin.le_iff_val_le_val.mpr
        have hv : row.val < j.val := hlt
        exact Nat.succ_le_of_lt hv
      have hmono := hfinite.ambientShift_strictAnti.antitone hij
      linarith
  · simp [gtStabilizerArrowheadNode_neg, signedNode]
    have hM := hfinite.stabilizerShift_pos row
    have hL := hfinite.ambientShift_pos j
    linarith

theorem positiveStabilizerNode_ne_signedAmbientNode_of_valid_lower
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1))
    (hlower : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (channel : Fin (r + 2) × Bool) :
    gtStabilizerArrowheadNode
        (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, true)) ≠
      signedNode (ambientShift (n + 1) lam) channel := by
  have hweight : lam row.succ < mu row := by
    have hh := (hnu row).2
    rw [hlower]
    simpa [raiseWeight] using Nat.lt_succ_of_le hh
  have hweightR : (lam row.succ : ℝ) < (mu row : ℝ) := by
    exact_mod_cast hweight
  have hlower' :
      ambientShift (n + 1) lam row.succ <
        stabilizerShift (n + 1) mu row - 1 / 2 := by
    simp only [stabilizerShift, ambientShift, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    linarith
  have hupper :
      stabilizerShift (n + 1) mu row - 1 / 2 <
        ambientShift (n + 1) lam row.castSucc := by
    linarith [hfinite.ambientShift_castSucc_ge row]
  rcases channel with ⟨j, sign⟩
  cases sign
  · simp [gtStabilizerArrowheadNode_pos, signedNode]
    have hL := hfinite.ambientShift_pos j
    have hlowpos := hfinite.ambientShift_pos row.succ
    linarith
  · simp [gtStabilizerArrowheadNode_pos, signedNode]
    intro heq
    by_cases hji : j ≤ row.castSucc
    · have hmono := hfinite.ambientShift_strictAnti.antitone hji
      linarith
    · have hij : row.succ ≤ j := by
        have hlt : row.castSucc < j := lt_of_not_ge hji
        apply Fin.le_iff_val_le_val.mpr
        have hv : row.val < j.val := hlt
        exact Nat.succ_le_of_lt hv
      have hmono := hfinite.ambientShift_strictAnti.antitone hij
      linarith

end AllRankGTTransverseEigenNodeSeparation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTFullySelectedTransverseBranchProjection

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankSelectedBranchSignature
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem gtFullTransverseEmbedding_range_eq_selectedTransverseTensorEmbedding
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (tau : Fin (r + 1) → ℕ) (h : Interlaces lam tau)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hdom : Antitone lam)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam tau h) :
    LinearMap.range
        (gtFullTransverseEmbedding lam hn
          (fullBranchOfInterlaces tau h)).toLinearMap =
      LinearMap.range
        (gtTransverseTensorEmbedding lam tau h hgram).toLinearMap := by
  change
    LinearMap.range
        (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
          (canonicalFullBranchFibre lam hn
            (fullBranchOfInterlaces tau h)).toLinearMap) =
      LinearMap.range
        (TensorProduct.map (gtTransverseEuclideanIsometry n).toLinearMap
          (canonicalGelfandTsetlinFibre lam tau h hgram).toLinearMap)
  rw [TensorProduct.range_map, TensorProduct.range_map,
    canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
      lam tau h hn hdom hgram]

end AllRankGTFullySelectedTransverseBranchProjection

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTPhysicalSelectedTwoBlockClosure

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTActualAxisTransverseDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalCompleteBlockReconstruction
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

theorem linearIsometry_range_starProjection
    {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (F : E →ₗᵢ[ℝ] H) (x : H) :
    (LinearMap.range F.toLinearMap).starProjection x =
      F (F.toLinearMap.adjoint x) := by
  apply (LinearMap.range F.toLinearMap).eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨F.toLinearMap.adjoint x, rfl⟩
  · rintro _ ⟨p, rfl⟩
    change ⟪x - F (F.toLinearMap.adjoint x), F p⟫_ℝ = 0
    rw [inner_sub_left]
    change
      ⟪x, F.toLinearMap p⟫_ℝ -
        ⟪F (F.toLinearMap.adjoint x), F p⟫_ℝ = 0
    rw [← LinearMap.adjoint_inner_left F.toLinearMap p x,
      F.inner_map_map, sub_self]

theorem mem_submodule_of_complete_orthogonal_two_family_projections
    {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    (U : ι → Submodule ℝ H) (V : κ → Submodule ℝ H)
    (hU : ∀ i j : ι, i ≠ j → U i ⟂ U j)
    (hV : ∀ i j : κ, i ≠ j → V i ⟂ V j)
    (hUV : ∀ i : ι, ∀ j : κ, U i ⟂ V j)
    (hcomplete : (⨆ i, U i) ⊔ (⨆ j, V j) = ⊤)
    (S : Submodule ℝ H) (x : H)
    (haxis : ∀ i : ι, (U i).starProjection x ∈ S)
    (htransverse : ∀ j : κ, (V j).starProjection x ∈ S) :
    x ∈ S := by
  classical
  let W : ι ⊕ κ → Submodule ℝ H := Sum.elim U V
  have hpair : ∀ a b : ι ⊕ κ, a ≠ b → W a ⟂ W b := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact hU i j (fun hij => hab (congrArg Sum.inl hij))
      | inr j => exact hUV i j
    | inr i =>
      cases b with
      | inl j => exact (hUV j i).symm
      | inr j => exact hV i j (fun hij => hab (congrArg Sum.inr hij))
  have horth : OrthogonalFamily ℝ
      (fun i : ι ⊕ κ => ↥(W i)) (fun i => (W i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise hpair
  have hspan : (⨆ i : ι ⊕ κ, W i) = ⊤ := by
    rw [iSup_sum]
    change (⨆ i, U i) ⊔ (⨆ j, V j) = ⊤
    exact hcomplete
  have hx : x ∈ ⨆ i : ι ⊕ κ, W i := by
    rw [hspan]
    trivial
  rw [← horth.sum_projection_of_mem_iSup x hx]
  apply S.sum_mem
  intro i _
  cases i with
  | inl j => exact haxis j
  | inr j => exact htransverse j

theorem gtPhysicalTensor_mem_submodule_of_full_axis_transverse_projection
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1) (hdom : Antitone lam)
    (S : Submodule ℝ
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (x : SpherePacking.Euclidean (n + 1) ⊗[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (haxis : ∀ mu : FullBranchWeight lam,
      gtFullAxisEmbedding lam hn mu
        ((gtFullAxisEmbedding lam hn mu).toLinearMap.adjoint x) ∈ S)
    (htransverse : ∀ mu : FullBranchWeight lam,
      gtFullTransverseEmbedding lam hn mu
        ((gtFullTransverseEmbedding lam hn mu).toLinearMap.adjoint x) ∈ S) :
    x ∈ S := by
  apply mem_submodule_of_complete_orthogonal_two_family_projections
    (fun mu : FullBranchWeight lam =>
      LinearMap.range (gtFullAxisEmbedding lam hn mu).toLinearMap)
    (fun mu : FullBranchWeight lam =>
      LinearMap.range (gtFullTransverseEmbedding lam hn mu).toLinearMap)
    (S := S) (x := x)
  · intro i j hij
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact gtFullAxisEmbedding_orthogonal lam hn i j hij p q
  · intro i j hij
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact gtFullTransverseEmbedding_orthogonal lam hn i j hij p q
  · intro i j
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact gtFullAxisEmbedding_inner_transverse_eq_zero lam hn i j p q
  · exact gtFullAxisTransverse_iSup_range_eq_top lam hn hdom
  · intro i
    rw [linearIsometry_range_starProjection]
    exact haxis i
  · intro i
    rw [linearIsometry_range_starProjection]
    exact htransverse i

end AllRankGTPhysicalSelectedTwoBlockClosure

end

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace AllRankGTTransverseSelectedClebschRange

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartHighest
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungAllRankGTAppendedRowLegality
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem linearIsometry_projection_mem_range_of_adjoint_coordinate_mem
    {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [FiniteDimensional ℝ Z]
    (F : X →ₗᵢ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (hBF : LinearMap.range B ≤ LinearMap.range F.toLinearMap)
    (v : Y)
    (hcoordinate : F.toLinearMap.adjoint v ∈
      LinearMap.range (F.toLinearMap.adjoint.comp B)) :
    F (F.toLinearMap.adjoint v) ∈ LinearMap.range B := by
  obtain ⟨p, hp⟩ := hcoordinate
  obtain ⟨x, hx⟩ := hBF ⟨p, rfl⟩
  have hself := LinearMap.congr_fun F.adjoint_comp_self' x
  have hself' : F.toLinearMap.adjoint (F.toLinearMap x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hself
  have hcoord : F.toLinearMap.adjoint (B p) =
      F.toLinearMap.adjoint v := by
    simpa only [LinearMap.comp_apply] using hp
  change F.toLinearMap (F.toLinearMap.adjoint v) ∈ LinearMap.range B
  refine ⟨p, ?_⟩
  calc
    B p = F.toLinearMap x := hx.symm
    _ = F.toLinearMap
      (F.toLinearMap.adjoint (F.toLinearMap x)) :=
        congrArg F.toLinearMap hself'.symm
    _ = F.toLinearMap (F.toLinearMap.adjoint (B p)) :=
      congrArg (fun y : Y => F.toLinearMap (F.toLinearMap.adjoint y)) hx
    _ = F.toLinearMap (F.toLinearMap.adjoint v) :=
      congrArg F.toLinearMap hcoord

theorem linearIsometry_projection_mem_range_of_adjoint_scalar
    {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [FiniteDimensional ℝ Z]
    (F : X →ₗᵢ[ℝ] Y) (B : Z →ₗ[ℝ] Y)
    (hBF : LinearMap.range B ≤ LinearMap.range F.toLinearMap)
    (v : Y) (p : Z) (d : ℝ)
    (hcoordinate : F.toLinearMap.adjoint v =
      d • F.toLinearMap.adjoint (B p)) :
    F (F.toLinearMap.adjoint v) ∈ LinearMap.range B := by
  apply linearIsometry_projection_mem_range_of_adjoint_coordinate_mem
    F B hBF v
  refine ⟨d • p, ?_⟩
  simpa only [LinearMap.comp_apply, map_smul] using hcoordinate.symm

theorem linearMap_range_le_isometry_of_scaled_factor_of_range_eq
    {W X Y Z : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (F : X →ₗᵢ[ℝ] Y) (E : W →ₗᵢ[ℝ] Y)
    (B : Z →ₗ[ℝ] Y) (C : Z →ₗ[ℝ] W) (phase : ℝ)
    (hrange : LinearMap.range F.toLinearMap =
      LinearMap.range E.toLinearMap)
    (hfactor : B = phase • E.toLinearMap.comp C) :
    LinearMap.range B ≤ LinearMap.range F.toLinearMap := by
  intro y hy
  obtain ⟨p, rfl⟩ := hy
  rw [hrange]
  refine ⟨phase • C p, ?_⟩
  rw [map_smul, hfactor]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]

end AllRankGTTransverseSelectedClebschRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseRetainedTwoBlockClosure

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTActualAxisTransverseDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTFullySelectedTransverseBranchProjection
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTFullTransverseSameSignatureRow
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedTransverseRotationIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalSelectedTwoBlockClosure
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedMuAxisProjectionVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseSelectedClebschRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWrongBranchCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseArrowheadRow
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankSelectedBranchSignature
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem normalizedGTTransverseNegativeSector_range_le_selectedFullTransverse
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (hn : 2 * (r + 1) + 5 ≤ n + 1) :
    LinearMap.range
        (normalizedGTTransverseNegativeSector lam mu kappa row
          hnu hnuGram hfinite hraise).toLinearMap ≤
      LinearMap.range
        (gtFullTransverseEmbedding lam hn
          (fullBranchOfInterlaces (raiseWeight mu row) hnu)).toLinearMap := by
  apply linearMap_range_le_isometry_of_scaled_factor_of_range_eq
    (gtFullTransverseEmbedding lam hn
      (fullBranchOfInterlaces (raiseWeight mu row) hnu))
    (gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hnuGram)
    (normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise).toLinearMap
    (youngClebschRaise (raiseWeight mu row) mu
      (sum_raiseWeight mu row) row)
    (Real.sqrt (internalRowLowerGramScalar (raiseWeight mu row) row *
      weylEdgeRatio n mu row))⁻¹
  · exact gtFullTransverseEmbedding_range_eq_selectedTransverseTensorEmbedding
      lam (raiseWeight mu row) hnu hn hnu.antitone_ambient hnuGram
  · exact normalizedGTTransverseNegativeSector_toLinearMap
      lam mu kappa row hnu hnuGram hfinite hraise

theorem normalizedGTTransversePositiveSector_range_le_selectedFullTransverse
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1) :
    LinearMap.range
        (normalizedGTTransversePositiveSector
          lam mu nu row hmunu hmu hnu hnuGram).toLinearMap ≤
      LinearMap.range
        (gtFullTransverseEmbedding lam hn
          (fullBranchOfInterlaces nu hnu)).toLinearMap := by
  apply linearMap_range_le_isometry_of_scaled_factor_of_range_eq
    (gtFullTransverseEmbedding lam hn (fullBranchOfInterlaces nu hnu))
    (gtTransverseTensorEmbedding lam nu hnu hnuGram)
    (normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram).toLinearMap
    (youngClebschLower nu mu
      (by rw [hmunu]; exact sum_raiseWeight nu row) row)
    (Real.sqrt (internalRowLowerGramScalar mu row))⁻¹
  · exact gtFullTransverseEmbedding_range_eq_selectedTransverseTensorEmbedding
      lam nu hnu hn hnu.antitone_ambient hnuGram
  · exact normalizedGTTransversePositiveSector_toLinearMap
      lam mu nu row hmunu hmu hnu hnuGram

theorem gtTransverseNegativeSector_relativeCasimir_mem_axis_sup_sector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu)
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (hstable : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtRelativeCasimir lam
      (normalizedGTTransverseNegativeSector lam mu kappa row
        hnu hnuGram hfinite hraise p) ∈
      LinearMap.range
        (canonicalGelfandTsetlinAxisIsometry
          lam mu hmu hmuGram).toLinearMap ⊔
      LinearMap.range
        (normalizedGTTransverseNegativeSector lam mu kappa row
          hnu hnuGram hfinite hraise).toLinearMap := by
  let hn : 2 * (r + 1) + 5 ≤ n + 1 := by omega
  let A := canonicalGelfandTsetlinAxisIsometry lam mu hmu hmuGram
  let B := normalizedGTTransverseNegativeSector lam mu kappa row
    hnu hnuGram hfinite hraise
  let S := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  change gtRelativeCasimir lam (B p) ∈ S
  apply gtPhysicalTensor_mem_submodule_of_full_axis_transverse_projection
    lam hn hmu.antitone_ambient S (gtRelativeCasimir lam (B p))
  · intro branch
    by_cases hs : fullBranchSignature branch = appendZeroWeight mu
    · have hb :=
        (fullBranch_eq_selected_iff_signature_eq_appendZeroWeight
          mu hmu branch).mpr hs
      subst branch
      apply Submodule.mem_sup_left
      change
        gtFullAxisEmbedding lam hn (fullBranchOfInterlaces mu hmu)
          ((gtFullAxisEmbedding lam hn
            (fullBranchOfInterlaces mu hmu)).toLinearMap.adjoint
              (gtRelativeCasimir lam (B p))) ∈
          LinearMap.range A.toLinearMap
      rw [← gtFullAxisEmbedding_selected_range_eq_canonicalAxis
        lam mu hmu hn hmuGram]
      exact ⟨_, rfl⟩
    · have hz :=
        gtFullAxisEmbedding_adjoint_relativeCasimir_stabilizerSector_eq_zero
          lam mu hmu hstable branch hs B.toLinearMap
          (normalizedGTTransverseNegativeSector_rotation_intertwine
            lam mu kappa row hnu hnuGram hfinite hraise) p
      change gtFullAxisEmbedding lam hn branch
        ((gtFullAxisEmbedding lam hn branch).toLinearMap.adjoint
          (gtRelativeCasimir lam (B p))) ∈ S
      change (gtFullAxisEmbedding lam hn branch).toLinearMap.adjoint
        (gtRelativeCasimir lam (B p)) = 0 at hz
      rw [hz, map_zero]
      exact S.zero_mem
  · intro branch
    by_cases hb : branch =
        fullBranchOfInterlaces (raiseWeight mu row) hnu
    · subst branch
      apply Submodule.mem_sup_right
      apply linearIsometry_projection_mem_range_of_adjoint_scalar
        (gtFullTransverseEmbedding lam hn
          (fullBranchOfInterlaces (raiseWeight mu row) hnu))
        B.toLinearMap
        (normalizedGTTransverseNegativeSector_range_le_selectedFullTransverse
          lam mu kappa row hnu hnuGram hfinite hraise hn)
        (gtRelativeCasimir lam (B p)) p
        (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, false)))
      exact negativeSector_selectedFullTensor_adjoint_eigen
        lam mu kappa row hnu hnuGram hfinite hraise hn p
    · have hz :=
        gtFullTransverseEmbedding_normalizedNegativeRelativeCasimir_eq_zero_of_wrong_branch
          lam mu kappa row hnu hnuGram hfinite hraise hn branch hb p
      change gtFullTransverseEmbedding lam hn branch
        ((gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
          (gtRelativeCasimir lam (B p))) ∈ S
      rw [hz, map_zero]
      exact S.zero_mem

theorem gtTransversePositiveSector_relativeCasimir_mem_axis_sup_sector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hstable : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtRelativeCasimir lam
      (normalizedGTTransversePositiveSector
        lam mu nu row hmunu hmu hnu hnuGram p) ∈
      LinearMap.range
        (canonicalGelfandTsetlinAxisIsometry
          lam mu hmu hmuGram).toLinearMap ⊔
      LinearMap.range
        (normalizedGTTransversePositiveSector
          lam mu nu row hmunu hmu hnu hnuGram).toLinearMap := by
  let hn : 2 * (r + 1) + 5 ≤ n + 1 := by omega
  let A := canonicalGelfandTsetlinAxisIsometry lam mu hmu hmuGram
  let B := normalizedGTTransversePositiveSector
    lam mu nu row hmunu hmu hnu hnuGram
  let S := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  change gtRelativeCasimir lam (B p) ∈ S
  apply gtPhysicalTensor_mem_submodule_of_full_axis_transverse_projection
    lam hn hmu.antitone_ambient S (gtRelativeCasimir lam (B p))
  · intro branch
    by_cases hs : fullBranchSignature branch = appendZeroWeight mu
    · have hb :=
        (fullBranch_eq_selected_iff_signature_eq_appendZeroWeight
          mu hmu branch).mpr hs
      subst branch
      apply Submodule.mem_sup_left
      change
        gtFullAxisEmbedding lam hn (fullBranchOfInterlaces mu hmu)
          ((gtFullAxisEmbedding lam hn
            (fullBranchOfInterlaces mu hmu)).toLinearMap.adjoint
              (gtRelativeCasimir lam (B p))) ∈
          LinearMap.range A.toLinearMap
      rw [← gtFullAxisEmbedding_selected_range_eq_canonicalAxis
        lam mu hmu hn hmuGram]
      exact ⟨_, rfl⟩
    · have hz :=
        gtFullAxisEmbedding_adjoint_relativeCasimir_stabilizerSector_eq_zero
          lam mu hmu hstable branch hs B.toLinearMap
          (normalizedGTTransversePositiveSector_rotation_intertwine
            lam mu nu row hmunu hmu hnu hnuGram) p
      change gtFullAxisEmbedding lam hn branch
        ((gtFullAxisEmbedding lam hn branch).toLinearMap.adjoint
          (gtRelativeCasimir lam (B p))) ∈ S
      change (gtFullAxisEmbedding lam hn branch).toLinearMap.adjoint
        (gtRelativeCasimir lam (B p)) = 0 at hz
      rw [hz, map_zero]
      exact S.zero_mem
  · intro branch
    by_cases hb : branch = fullBranchOfInterlaces nu hnu
    · subst branch
      apply Submodule.mem_sup_right
      apply linearIsometry_projection_mem_range_of_adjoint_scalar
        (gtFullTransverseEmbedding lam hn (fullBranchOfInterlaces nu hnu))
        B.toLinearMap
        (normalizedGTTransversePositiveSector_range_le_selectedFullTransverse
          lam mu nu row hmunu hmu hnu hnuGram hn)
        (gtRelativeCasimir lam (B p)) p
        (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, true)))
      exact positiveSector_selectedFullTensor_adjoint_eigen
        lam mu nu row hmunu hmu hnu hnuGram hn p
    · have hz :=
        gtFullTransverseEmbedding_normalizedPositiveRelativeCasimir_eq_zero_of_wrong_branch
          lam mu nu row hmunu hmu hnu hnuGram hn branch hb p
      change gtFullTransverseEmbedding lam hn branch
        ((gtFullTransverseEmbedding lam hn branch).toLinearMap.adjoint
          (gtRelativeCasimir lam (B p))) ∈ S
      rw [hz, map_zero]
      exact S.zero_mem

end AllRankGTTransverseRetainedTwoBlockClosure

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 700000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAxisCompressedValidNodeRoot

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def signedCharacteristicAdjugate {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ) (T : Module.End ℝ V)
    (z : ℝ) : Module.End ℝ V :=
  ∑ channel : Fin (r + 1) × Bool,
    (Lagrange.nodal
      ((Finset.univ : Finset (Fin (r + 1) × Bool)).erase channel)
      (signedNode L)).eval z •
        signedCharacteristicProjector L T channel

theorem signedCharacteristicAdjugate_resolvent_apply
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ)
    (hL : Function.Injective (signedNode L))
    (T : Module.End ℝ V) (z : ℝ) (v : V)
    (hchar : Polynomial.aeval T (signedAmbientCharacteristic L) v = 0) :
    (z • (LinearMap.id : Module.End ℝ V) - T)
        (signedCharacteristicAdjugate L T z v) =
      (signedAmbientCharacteristic L).eval z • v := by
  classical
  unfold signedCharacteristicAdjugate
  simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sum_apply]
  rw [Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
  have hterm (channel : Fin (r + 1) × Bool) :
      z • ((Lagrange.nodal
          ((Finset.univ : Finset (Fin (r + 1) × Bool)).erase channel)
          (signedNode L)).eval z •
            signedCharacteristicProjector L T channel v) -
        T ((Lagrange.nodal
          ((Finset.univ : Finset (Fin (r + 1) × Bool)).erase channel)
          (signedNode L)).eval z •
            signedCharacteristicProjector L T channel v) =
        (signedAmbientCharacteristic L).eval z •
          signedCharacteristicProjector L T channel v := by
    rw [map_smul,
      signedCharacteristicProjector_eigen_of_aeval_apply
        L T channel v hchar,
      smul_smul, smul_smul, ← sub_smul]
    congr 1
    have hnodal := congrArg (Polynomial.eval z)
      (Lagrange.nodal_eq_mul_nodal_erase
        (s := (Finset.univ : Finset (Fin (r + 1) × Bool)))
        (v := signedNode L) (Finset.mem_univ channel))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hnodal
    change
      z * _ - _ * signedNode L channel =
        (signedAmbientCharacteristic L).eval z
    change
      z * _ - _ * signedNode L channel =
        (Lagrange.nodal Finset.univ (signedNode L)).eval z
    nlinarith
  simp_rw [hterm]
  rw [← Finset.smul_sum]
  congr 1
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (sum_signedCharacteristicProjector L hL T) v

theorem gtAxisCompressedCharacteristicMinor_eval_eq_adjugate_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) (z : ℝ) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval z =
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        signedCharacteristicAdjugate
          (ambientShift (n + 1) lam)
          (gtRelativeCasimir (n := n + 1) lam) z
            (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ := by
  classical
  rw [gtAxisCompressedCharacteristicMinor_eq_sum_nodal_erase
    lam mu h hgram hfinite p q]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, signedCharacteristicAdjugate,
    LinearMap.sum_apply, inner_sum, LinearMap.smul_apply,
    real_inner_smul_right,
    gtAxisCompressedSignedProjectorCoefficient]
  apply Finset.sum_congr rfl
  intro channel _
  ring

theorem gtAxisCompressedCharacteristicMinor_eval_eq_zero_of_arrowhead_operator_row
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (node : ℝ)
    (coupling : Module.End ℝ (HarmonicYoungSpace (n := n) mu))
    (hcoupling : Function.Injective coupling)
    (horth : B.adjoint
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram q) = 0)
    (hchar :
      Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
        (gtChannelCharacteristicPolynomial (n + 1) lam)
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram q) = 0)
    (hrow : ∀ x : SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam,
      B.adjoint (gtRelativeCasimir (n := n + 1) lam x) =
        node • B.adjoint x +
          coupling ((canonicalGelfandTsetlinAxisTensor
            lam mu h hgram).adjoint x)) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval node = 0 := by
  let A := canonicalGelfandTsetlinAxisTensor lam mu h hgram
  let T := gtRelativeCasimir (n := n + 1) lam
  let v := signedCharacteristicAdjugate
    (ambientShift (n + 1) lam) T node (A q)
  have hresolvent := signedCharacteristicAdjugate_resolvent_apply
    (ambientShift (n + 1) lam)
    (signedNode_injective hfinite.ambientShift_pos
      hfinite.ambientShift_strictAnti.injective)
    T node (A q) hchar
  change node • v - T v =
    (gtChannelCharacteristicPolynomial (n + 1) lam).eval node • A q at hresolvent
  have hprojected := congrArg B.adjoint hresolvent
  rw [map_sub, map_smul, map_smul, horth, smul_zero,
    hrow v] at hprojected
  have haxis : A.adjoint v = 0 := by
    apply hcoupling
    simpa [sub_add] using hprojected
  rw [gtAxisCompressedCharacteristicMinor_eval_eq_adjugate_inner
    lam mu h hgram hfinite p q node]
  change ⟪A p, v⟫_ℝ = 0
  rw [← LinearMap.adjoint_inner_right A p v, haxis, inner_zero_right]

end AllRankGTAxisCompressedValidNodeRoot

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankGTCanonicalAxisSignedCharacteristic

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseOrthogonalCompleteness
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

theorem gtChannelCharacteristic_aeval_canonicalAxis_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu) :
    Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
        (gtChannelCharacteristicPolynomial (n + 1) lam)
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) = 0 := by
  simpa using gtChannelCharacteristic_aeval_apply_canonicalAxis_iterate_eq_zero
    lam mu h hgram p
    (canonicalGelfandTsetlinAxisTensor_mem_gtSignedEigenvectorSpan
      lam mu h hn hgram p) 0

end HigherYoungAllRankGTCanonicalAxisSignedCharacteristic

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace AllRankGTAmbientCharacteristicAtTransverseNode

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

theorem signedAmbientCharacteristic_eval_ne_zero_of_forall_ne
    {r : ℕ} (L : Fin (r + 1) → ℝ) (d : ℝ)
    (hnode : ∀ i : Fin (r + 1) × Bool, d ≠ signedNode L i) :
    (signedAmbientCharacteristic L).eval d ≠ 0 := by
  unfold signedAmbientCharacteristic
  apply Lagrange.eval_nodal_not_at_node
  intro i _
  exact hnode i

theorem gtChannelCharacteristicPolynomial_eval_ne_zero_of_forall_ne
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (d : ℝ)
    (hnode : ∀ i : Fin (r + 1) × Bool,
      d ≠ signedNode (ambientShift n lam) i) :
    (gtChannelCharacteristicPolynomial n lam).eval d ≠ 0 :=
  signedAmbientCharacteristic_eval_ne_zero_of_forall_ne
    (ambientShift n lam) d hnode

end AllRankGTAmbientCharacteristicAtTransverseNode

end

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace AllRankGTTransverseCouplingNonzero

theorem polynomial_eigenvector_eq_zero_of_annihilating_eval_ne_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (P : Polynomial ℝ)
    (d : ℝ) (v : V)
    (heigen : T v = d • v)
    (hchar : Polynomial.aeval T P v = 0)
    (heval : P.eval d ≠ 0) : v = 0 := by
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul heigen] at hchar
  exact (smul_eq_zero.mp hchar).resolve_left heval

end AllRankGTTransverseCouplingNonzero

end

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace AllRankGTCartanSpectralCouplingNonvanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAmbientCharacteristicAtTransverseNode
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCouplingNonzero
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

theorem arrowhead_eigen_of_coupling_kernel
    {E F V : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V)
    (B : E →ₗ[ℝ] V) (A : F →ₗ[ℝ] V) (K : E →ₗ[ℝ] F)
    (d : ℝ)
    (hrow : T.comp B = d • B + A.comp K)
    (p : E) (hp : K p = 0) :
    T (B p) = d • B p := by
  have h := LinearMap.congr_fun hrow p
  simpa only [LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, hp, map_zero, add_zero] using h

theorem arrowhead_coupling_eq_zero_of_apply_eq_zero
    {E F V : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V)
    (B : E →ₗ[ℝ] V) (hB : Function.Injective B)
    (A : F →ₗ[ℝ] V) (K : E →ₗ[ℝ] F)
    (P : Polynomial ℝ) (d : ℝ)
    (hrow : T.comp B = d • B + A.comp K)
    (hchar : ∀ p : E, Polynomial.aeval T P (B p) = 0)
    (heval : P.eval d ≠ 0)
    (p : E) (hp : K p = 0) : p = 0 := by
  have heigen := arrowhead_eigen_of_coupling_kernel
    T B A K d hrow p hp
  have hzero := polynomial_eigenvector_eq_zero_of_annihilating_eval_ne_zero
    T P d (B p) heigen (hchar p) heval
  exact hB (by simpa using hzero)

theorem arrowhead_coupling_injective_of_characteristic
    {E F V : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V)
    (B : E →ₗ[ℝ] V) (hB : Function.Injective B)
    (A : F →ₗ[ℝ] V) (K : E →ₗ[ℝ] F)
    (P : Polynomial ℝ) (d : ℝ)
    (hrow : T.comp B = d • B + A.comp K)
    (hchar : ∀ p : E, Polynomial.aeval T P (B p) = 0)
    (heval : P.eval d ≠ 0) :
    Function.Injective K := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply arrowhead_coupling_eq_zero_of_apply_eq_zero
    T B hB A K P d hrow hchar heval (p - q)
  rw [map_sub, hpq, sub_self]

theorem arrowhead_isometric_coupling_injective_of_characteristic
    {E F V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : Module.End ℝ V)
    (B : E →ₗᵢ[ℝ] V)
    (A : F →ₗ[ℝ] V) (K : E →ₗ[ℝ] F)
    (P : Polynomial ℝ) (d : ℝ)
    (hrow : T.comp B.toLinearMap = d • B.toLinearMap + A.comp K)
    (hchar : ∀ p : E, Polynomial.aeval T P (B p) = 0)
    (heval : P.eval d ≠ 0) :
    Function.Injective K :=
  arrowhead_coupling_injective_of_characteristic
    T B.toLinearMap B.injective A K P d hrow hchar heval

theorem gtSignedArrowheadCoupling_injective
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (B : E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam))
    (A : F →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam))
    (K : E →ₗ[ℝ] F) (d : ℝ)
    (hrow :
      (gtRelativeCasimir (n := n) lam).comp B.toLinearMap =
        d • B.toLinearMap + A.comp K)
    (hchar : ∀ p : E,
      Polynomial.aeval (gtRelativeCasimir (n := n) lam)
        (gtChannelCharacteristicPolynomial n lam) (B p) = 0)
    (hnode : ∀ i : Fin (r + 1) × Bool,
      d ≠ signedNode (HigherChannel.ambientShift n lam) i) :
    Function.Injective K := by
  apply arrowhead_isometric_coupling_injective_of_characteristic
    (gtRelativeCasimir (n := n) lam) B A K
    (gtChannelCharacteristicPolynomial n lam) d hrow hchar
  exact gtChannelCharacteristicPolynomial_eval_ne_zero_of_forall_ne
    lam d hnode

end AllRankGTCartanSpectralCouplingNonvanishing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTValidTransverseMinorRoots

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedValidNodeRoot
open MetricCodes.Spherical.HigherYoungAllRankGTCanonicalAxisSignedCharacteristic
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanSpectralCouplingNonvanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseArrowheadRow
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

theorem gtTransverseNegativeSector_adjoint_canonicalAxis_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam mu hmu)
    (q : HarmonicYoungSpace (n := n) mu) :
    (gtTransverseNegativeSector lam mu row hnu hnuGram).adjoint
      (canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram q) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [LinearMap.adjoint_inner_right]
  exact gtTransverseNegativeSector_axis_inner_eq_zero
    lam mu row hnu hnuGram hmu hmuGram _ q

theorem gtTransversePositiveSector_adjoint_canonicalAxis_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam mu hmu)
    (q : HarmonicYoungSpace (n := n) mu) :
    (gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram).adjoint
      (canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram q) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [LinearMap.adjoint_inner_right]
  exact gtTransversePositiveSector_axis_inner_eq_zero
    lam mu nu row hmunu hnu hnuGram hmu hmuGram _ q

private theorem end_adjoint_injective_of_injective_metriccodes2_f07ed3eb
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (K : Module.End ℝ V)
    (hK : Function.Injective K) : Function.Injective K.adjoint := by
  have hsurjective : Function.Surjective K :=
    LinearMap.injective_iff_surjective.mp hK
  have hrange : K.range = ⊤ := LinearMap.range_eq_top.mpr hsurjective
  have horthogonal := LinearMap.orthogonal_range K
  have hkernel : K.adjoint.ker = ⊥ := by
    simpa [hrange] using horthogonal.symm
  exact LinearMap.ker_eq_bot.mp hkernel

private theorem gtActualPhysicalColumn_adjoint_row_metriccodes2_f07ed3eb
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (A B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (node : ℝ) (K : Module.End ℝ (HarmonicYoungSpace (n := n) mu))
    (hcolumn : (gtRelativeCasimir (n := n + 1) lam).comp B =
      node • B + A.comp K) :
    B.adjoint.comp (gtRelativeCasimir (n := n + 1) lam) =
      node • B.adjoint + K.adjoint.comp A.adjoint := by
  have hadjoint := congrArg LinearMap.adjoint hcolumn
  simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
    gtRelativeCasimir_adjoint, map_add, map_smul] using hadjoint

theorem gtAxisCompressedCharacteristicMinor_eval_actualPhysicalNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram
      (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (B : HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (node : ℝ)
    (K : Module.End ℝ (HarmonicYoungSpace (n := n) mu))
    (horthogonal : ∀ p q : HarmonicYoungSpace (n := n) mu,
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        B q⟫_ℝ = 0)
    (hcolumn :
      (gtRelativeCasimir (n := n + 1) lam).comp B.toLinearMap =
        node • B.toLinearMap +
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp K)
    (hsector : ∀ p : HarmonicYoungSpace (n := n) mu,
      Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
        (gtChannelCharacteristicPolynomial (n + 1) lam) (B p) = 0)
    (hnode : ∀ i : Fin (r + 2) × Bool,
      node ≠ signedNode (ambientShift (n + 1) lam) i)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval node = 0 := by
  have hK : Function.Injective K :=
    gtSignedArrowheadCoupling_injective lam B
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram)
      K node hcolumn hsector hnode
  have hKadjoint : Function.Injective K.adjoint :=
    end_adjoint_injective_of_injective_metriccodes2_f07ed3eb K hK
  apply gtAxisCompressedCharacteristicMinor_eval_eq_zero_of_arrowhead_operator_row
    lam mu h hgram hfinite p q B.toLinearMap node K.adjoint hKadjoint
  · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
    exact horthogonal q _
  · exact gtChannelCharacteristic_aeval_canonicalAxis_eq_zero
      lam mu h hn hgram q
  · intro x
    have hrow := LinearMap.congr_fun
      (gtActualPhysicalColumn_adjoint_row_metriccodes2_f07ed3eb lam mu
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram)
        B.toLinearMap node K hcolumn) x
    simpa only [LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply] using hrow

end AllRankGTValidTransverseMinorRoots

end

section

set_option autoImplicit false

namespace AllRankGTAdjacentCommonInterlacing

open MetricCodes.Spherical.HigherChannel

def gtSelectedPrefixWeight {r : ℕ}
    (mu : Fin (r + 1) → ℕ) : Fin r → ℕ :=
  fun j => mu j.castSucc

theorem gtSelectedPrefixWeight_finiteInterlacing
    {r n : ℕ} (mu : Fin (r + 1) → ℕ)
    (hn : 2 * r + 4 ≤ n) (hdom : Antitone mu) :
    FiniteInterlacing n mu (gtSelectedPrefixWeight mu) := by
  refine ⟨hn, ?_⟩
  intro j
  constructor
  · exact le_rfl
  · exact hdom (Fin.castSucc_le_succ j)

theorem gtSelectedPrefixWeight_finiteInterlacing_raise
    {r n : ℕ} (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hn : 2 * r + 4 ≤ n)
    (hdom : Antitone mu)
    (hraiseDom : Antitone (raiseWeight mu row)) :
    FiniteInterlacing n (raiseWeight mu row)
      (gtSelectedPrefixWeight mu) := by
  refine ⟨hn, ?_⟩
  intro j
  constructor
  · change mu j.castSucc ≤ raiseWeight mu row j.castSucc
    by_cases hrow : j.castSucc = row
    · subst row
      simp [raiseWeight]
    · simp [raiseWeight, hrow]
  · by_cases hrow : j.succ = row
    · have hne : j.castSucc ≠ row := by
        intro heq
        have hlt : j.castSucc < j.succ :=
          Fin.castSucc_lt_succ_iff.mpr le_rfl
        rw [heq, hrow] at hlt
        exact (lt_irrefl _ hlt)
      have hle := hraiseDom (Fin.castSucc_le_succ j)
      simpa [gtSelectedPrefixWeight, raiseWeight, hne, hrow] using hle
    · change raiseWeight mu row j.succ ≤ mu j.castSucc
      simpa [raiseWeight, hrow] using hdom (Fin.castSucc_le_succ j)

end AllRankGTAdjacentCommonInterlacing

end

noncomputable section

set_option autoImplicit false

namespace AllRankGTValidTransverseSignedIndex

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def GTValidTransverseSignedIndex {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ) :=
  { z : Fin (r + 1) × Bool //
    match z.2 with
    | false => Interlaces lam (raiseWeight mu z.1)
    | true => 0 < mu z.1 ∧
      Interlaces lam (loweredInternalYoungWeight mu z.1) }

noncomputable instance gtValidTransverseSignedIndexFintype
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ) :
    Fintype (GTValidTransverseSignedIndex lam mu) := by
  classical
  unfold GTValidTransverseSignedIndex
  infer_instance

end AllRankGTValidTransverseSignedIndex

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTValidTransverseSectorFamily

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAdjacentCommonInterlacing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedTransverseSector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseArrowheadRow
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseMinorRoots
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseSignedIndex
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungMixedGapAxisProbability
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem normalizedNegativeSector_canonicalAxis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram (n := n)
      lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram p,
      normalizedGTTransverseNegativeSector
        lam mu kappa row hnu hnuGram hfinite hraise q⟫_ℝ = 0 := by
  change
    ⟪canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram p,
      (normalizedGTTransverseNegativeSector
        lam mu kappa row hnu hnuGram hfinite hraise).toLinearMap q⟫_ℝ = 0
  rw [← LinearMap.adjoint_inner_left
    (normalizedGTTransverseNegativeSector
      lam mu kappa row hnu hnuGram hfinite hraise).toLinearMap q]
  unfold normalizedGTTransverseNegativeSector
  erw [normalizedChannelIsometry_adjoint_apply,
    gtTransverseNegativeSector_adjoint_canonicalAxis_eq_zero
      lam mu row hnu hnuGram hmu hmuGram p,
    smul_zero, inner_zero_left]

theorem normalizedPositiveSector_canonicalAxis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram (n := n) lam nu hnu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram p,
      normalizedGTTransversePositiveSector
        lam mu nu row hmunu hmu hnu hnuGram q⟫_ℝ = 0 := by
  change
    ⟪canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram p,
      (normalizedGTTransversePositiveSector
        lam mu nu row hmunu hmu hnu hnuGram).toLinearMap q⟫_ℝ = 0
  rw [← LinearMap.adjoint_inner_left
    (normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram).toLinearMap q]
  unfold normalizedGTTransversePositiveSector
  erw [normalizedChannelIsometry_adjoint_apply,
    gtTransversePositiveSector_adjoint_canonicalAxis_eq_zero
      lam mu nu row hmunu hnu hnuGram hmu hmuGram p,
    smul_zero, inner_zero_left]

end AllRankGTValidTransverseSectorFamily

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTUnconditionalCharacteristicMinor

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAbsentWallCharacteristicFactor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAdjacentCommonInterlacing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCharacteristicMinorOfValidRoots
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedTransverseCharacteristicAnnihilation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedTransverseSector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedWallCharacteristicAnnihilation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPresentWallSignedNodeSeparation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalWallAdditiveColumn
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCrossBlock
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseEigenNodeSeparation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseRetainedTwoBlockClosure
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseArrowheadRow
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseMinorRoots
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseSectorFamily
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisCompletion
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem isometricSector_operator_column_of_mem_axis_sector
    {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]
    (A B : V →ₗᵢ[ℝ] H) (T : Module.End ℝ H) (d : ℝ)
    (horth : A.toLinearMap.adjoint.comp B.toLinearMap = 0)
    (hdiag : B.toLinearMap.adjoint.comp
      (T.comp B.toLinearMap) = d • LinearMap.id)
    (hclosed : ∀ p : V,
      T (B p) ∈ LinearMap.range A.toLinearMap ⊔
        LinearMap.range B.toLinearMap) :
    T.comp B.toLinearMap = d • B.toLinearMap +
      A.toLinearMap.comp
        (A.toLinearMap.adjoint.comp (T.comp B.toLinearMap)) := by
  have hAB (p : V) : A.toLinearMap.adjoint (B p) = 0 :=
    LinearMap.congr_fun horth p
  have hBA (p : V) : B.toLinearMap.adjoint (A p) = 0 := by
    have hreverse := congrArg LinearMap.adjoint horth
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      map_zero] at hreverse
    exact LinearMap.congr_fun hreverse p
  apply LinearMap.ext
  intro p
  obtain ⟨u, ⟨x, rfl⟩, v, ⟨y, rfl⟩, heq⟩ :=
    Submodule.mem_sup.mp (hclosed p)
  have hx : x = A.toLinearMap.adjoint (T (B p)) := by
    have h := congrArg A.toLinearMap.adjoint heq
    change A.toLinearMap.adjoint (A x + B y) =
      A.toLinearMap.adjoint (T (B p)) at h
    rw [map_add, hAB, add_zero] at h
    have hself := LinearMap.congr_fun A.adjoint_comp_self' x
    change A.toLinearMap.adjoint (A x) = x at hself
    exact hself.symm.trans h
  have hy : y = d • p := by
    have h := congrArg B.toLinearMap.adjoint heq
    change B.toLinearMap.adjoint (A x + B y) =
      B.toLinearMap.adjoint (T (B p)) at h
    rw [map_add, hBA, zero_add] at h
    have hself := LinearMap.congr_fun B.adjoint_comp_self' y
    change B.toLinearMap.adjoint (B y) = y at hself
    rw [hself] at h
    have hdiagonal := LinearMap.congr_fun hdiag p
    change B.toLinearMap.adjoint (T (B p)) = d • p at hdiagonal
    exact h.trans hdiagonal
  change T (B p) = d • B p +
    A (A.toLinearMap.adjoint (T (B p)))
  calc
    T (B p) = A x + B y := heq.symm
    _ = A (A.toLinearMap.adjoint (T (B p))) + B (d • p) := by
      rw [hx, hy]
    _ = d • B p + A (A.toLinearMap.adjoint (T (B p))) := by
      rw [map_smul]
      module

theorem gtAxisCompressedCharacteristicMinor_eval_negativeValidNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
      (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, false))) = 0 := by
  let kappa := gtSelectedPrefixWeight mu
  let hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu :=
    positiveGelfandTsetlinFischerGram (by omega) lam (raiseWeight mu row) hnu
  let hkappa : FiniteInterlacing n mu kappa :=
    gtSelectedPrefixWeight_finiteInterlacing mu (by omega)
      (interlaces_antitone_stabilizer h)
  let hraise : FiniteInterlacing n (raiseWeight mu row) kappa :=
    gtSelectedPrefixWeight_finiteInterlacing_raise
      mu row (by omega) (interlaces_antitone_stabilizer h)
        (interlaces_antitone_stabilizer hnu)
  let A := canonicalGelfandTsetlinAxisIsometry lam mu h hgram
  let B := normalizedGTTransverseNegativeSector
    lam mu kappa row hnu hnuGram hkappa hraise
  let T := gtRelativeCasimir (n := n + 1) lam
  let node := gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
    (stabilizerShift (n + 1) mu) (.inr (row, false))
  have horth : A.toLinearMap.adjoint.comp B.toLinearMap = 0 := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, inner_zero_right]
    rw [LinearMap.adjoint_inner_right]
    exact normalizedNegativeSector_canonicalAxis_inner_eq_zero
      lam mu kappa h hgram row hnu hnuGram hkappa hraise y x
  have hdiag : B.toLinearMap.adjoint.comp (T.comp B.toLinearMap) =
      node • LinearMap.id :=
    normalizedGTTransverseNegativeSector_relativeCasimir_adjoint_compression
      lam mu kappa row hnu hnuGram hkappa hraise
  have hclosed (x : HarmonicYoungSpace (n := n) mu) :
      T (B x) ∈ LinearMap.range A.toLinearMap ⊔
        LinearMap.range B.toLinearMap :=
    gtTransverseNegativeSector_relativeCasimir_mem_axis_sup_sector
      lam mu kappa row h hgram hnu hnuGram hkappa hraise hn x
  let K := A.toLinearMap.adjoint.comp (T.comp B.toLinearMap)
  have hcolumn : T.comp B.toLinearMap = node • B.toLinearMap +
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp K :=
    isometricSector_operator_column_of_mem_axis_sector
      A B T node horth hdiag hclosed
  exact gtAxisCompressedCharacteristicMinor_eval_actualPhysicalNode_eq_zero
    lam mu h hgram hfinite hn B node K
    (fun x y => normalizedNegativeSector_canonicalAxis_inner_eq_zero
      lam mu kappa h hgram row hnu hnuGram hkappa hraise x y)
    hcolumn
    (fun x => normalizedGTTransverseNegativeSector_characteristic_aeval_eq_zero
      hn lam mu kappa row hnu hnuGram hkappa hraise x)
    (negativeStabilizerNode_ne_signedAmbientNode_of_valid_raise
      lam mu hfinite row hnu)
    p q

theorem gtAxisCompressedCharacteristicMinor_eval_positiveValidNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
      (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, true))) = 0 := by
  let hnuGram : PositiveGelfandTsetlinFischerGram (n := n) lam nu hnu :=
    positiveGelfandTsetlinFischerGram (by omega) lam nu hnu
  let A := canonicalGelfandTsetlinAxisIsometry lam mu h hgram
  let B := normalizedGTTransversePositiveSector
    lam mu nu row hmunu h hnu hnuGram
  let T := gtRelativeCasimir (n := n + 1) lam
  let node := gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
    (stabilizerShift (n + 1) mu) (.inr (row, true))
  have horth : A.toLinearMap.adjoint.comp B.toLinearMap = 0 := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, inner_zero_right]
    rw [LinearMap.adjoint_inner_right]
    exact normalizedPositiveSector_canonicalAxis_inner_eq_zero
      lam mu nu row hmunu h hgram hnu hnuGram y x
  have hdiag : B.toLinearMap.adjoint.comp (T.comp B.toLinearMap) =
      node • LinearMap.id :=
    normalizedGTTransversePositiveSector_relativeCasimir_adjoint_compression
      lam mu nu row hmunu h hnu hnuGram
  have hclosed (x : HarmonicYoungSpace (n := n) mu) :
      T (B x) ∈ LinearMap.range A.toLinearMap ⊔
        LinearMap.range B.toLinearMap :=
    gtTransversePositiveSector_relativeCasimir_mem_axis_sup_sector
      lam mu nu row hmunu h hgram hnu hnuGram hn x
  let K := A.toLinearMap.adjoint.comp (T.comp B.toLinearMap)
  have hcolumn : T.comp B.toLinearMap = node • B.toLinearMap +
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp K :=
    isometricSector_operator_column_of_mem_axis_sector
      A B T node horth hdiag hclosed
  exact gtAxisCompressedCharacteristicMinor_eval_actualPhysicalNode_eq_zero
    lam mu h hgram hfinite hn B node K
    (fun x y => normalizedPositiveSector_canonicalAxis_inner_eq_zero
      lam mu nu row hmunu h hgram hnu hnuGram x y)
    hcolumn
    (fun x => normalizedGTTransversePositiveSector_characteristic_aeval_eq_zero
      hn lam mu nu row hmunu h hnu hnuGram x)
    (positiveStabilizerNode_ne_signedAmbientNode_of_valid_lower
      lam mu nu hfinite row hmunu hnu)
    p q

theorem gtAxisCompressedCharacteristicMinor_eval_wallNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
      (-(wallShift (n + 1) (r + 1))) = 0 := by
  by_cases hlast : lam (Fin.last (r + 1)) = 0
  · exact gtAxisCompressedCharacteristicMinor_eval_neg_wallShift_eq_zero_of_last_eq_zero
      lam mu h hgram hfinite hlast p q
  · have hpos : 0 < lam (Fin.last (r + 1)) := Nat.pos_of_ne_zero hlast
    let hw : 2 * (r + 1) + 5 ≤ n + 1 := by omega
    let B := normalizedGTTransverseWallSector lam mu h hw hpos
    let K := gtTransverseAxisCrossBlock lam mu h hgram B.toLinearMap
    exact gtAxisCompressedCharacteristicMinor_eval_actualPhysicalNode_eq_zero
      lam mu h hgram hfinite hn B (-(wallShift (n + 1) (r + 1))) K
      (fun x y => canonicalAxis_inner_normalizedGTTransverseWallSector_eq_zero
        lam mu h hw hpos hgram x y)
      (gtRelativeCasimir_normalizedWallSector_additiveColumn
        lam mu h hgram hn hpos)
      (fun x => normalizedGTTransverseWallSector_characteristic_aeval_eq_zero
        lam mu h hw hn hpos x)
      (presentWall_ne_signedAmbientNode hfinite hpos)
      p q

theorem gtAxisCompressedCharacteristicMinor_eq_channelNumerator
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p q : HarmonicYoungSpace (n := n) mu) :
    gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) := by
  apply gtAxisCompressedCharacteristicMinor_eq_channelNumerator_of_validRoots
    lam mu h hgram hfinite hn p q
  · exact gtAxisCompressedCharacteristicMinor_eval_wallNode_eq_zero
      lam mu h hgram hfinite hn p q
  · intro row hnu
    exact gtAxisCompressedCharacteristicMinor_eval_negativeValidNode_eq_zero
      lam mu h hgram hfinite hn row hnu p q
  · intro row hpos hnu
    exact gtAxisCompressedCharacteristicMinor_eval_positiveValidNode_eq_zero
      lam mu (loweredInternalYoungWeight mu row) h hgram hfinite hn row
      (raiseWeight_loweredInternalYoungWeight mu row hpos).symm hnu p q

theorem fixedLevelHierarchyCodeBound : FixedLevelHierarchyCodeBound := by
  apply fixedLevelHierarchyCodeBound_of_actualCharacteristicMinor
  intro r m n a b _ _ hn hstable low p q
  exact gtAxisCompressedCharacteristicMinor_eq_channelNumerator
    (boxSignature (m := m) a (n + 1) low)
    (Weyl.flooredWeight b (n + 1))
    (boxSignature_interlaces a b hstable low)
    (canonicalBoxPositiveFischerGram a b hstable low)
    (hstable
      ((Fintype.equivFin (RectangularVertices.Vertex (r + 1) m)).symm low))
    hn p q

#print axioms fixedLevelHierarchyCodeBound

end AllRankGTUnconditionalCharacteristicMinor

end

end HigherHarmonicYoung
end Spherical
end MetricCodes

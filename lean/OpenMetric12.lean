/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 73383–75979.
-/
import OpenMetric11

set_option maxHeartbeats 800000


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MetricCodes

namespace Spherical

namespace HigherHarmonicYoung

noncomputable section

open scoped BigOperators InnerProductSpace TensorProduct

namespace ArbitraryRowRaisingSchurTraceGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem youngClebschRaise_scalar_eq_lower_dimension_ratio
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (raisingGram loweringGram : ℝ)
    (hraise :
      (youngClebschRaise (n := n) high low hdeg row).adjoint.comp
          (youngClebschRaise (n := n) high low hdeg row) =
        raisingGram • LinearMap.id)
    (hlower :
      (youngClebschLower (n := n) low high hdeg row).adjoint.comp
          (youngClebschLower (n := n) low high hdeg row) =
        loweringGram • LinearMap.id)
    (hlow : 0 < Module.finrank ℝ (HarmonicYoungSpace (n := n) low)) :
    raisingGram = loweringGram *
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) high) : ℝ) /
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) low) : ℝ) := by
  have htrace := youngClebschRaiseLower_trace (n := n)
    high low hdeg row
  rw [hraise, hlower] at htrace
  simp only [map_smul, LinearMap.trace_id, smul_eq_mul] at htrace
  have hlowR :
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) low) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hlow)
  apply (eq_div_iff hlowR).2
  simpa [mul_comm] using htrace

theorem youngClebschRaise_gram_rotation_intertwine
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (a b : Fin n) :
    ((youngClebschRaise (n := n) high low hdeg row).adjoint.comp
        (youngClebschRaise (n := n) high low hdeg row)).comp
      (youngAmbientRotation low a b) =
    (youngAmbientRotation low a b).comp
      ((youngClebschRaise (n := n) high low hdeg row).adjoint.comp
        (youngClebschRaise (n := n) high low hdeg row)) := by
  exact crossGram_intertwines_of_skew
    (youngClebschRaise (n := n) high low hdeg row)
    (youngClebschRaise (n := n) high low hdeg row)
    (youngAmbientRotation low a b)
    (youngAmbientRotation low a b)
    (tensorAmbientRotation high a b)
    (youngAmbientRotation_adjoint low a b)
    (tensorAmbientRotation_adjoint high a b)
    (youngClebschRaise_rotation_intertwine high low hdeg row a b)
    (youngClebschRaise_rotation_intertwine high low hdeg row a b)

theorem youngClebschRaise_gram_scalar_of_dominantCyclicHighest
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1))
    (hn : 2 * (r + 1) ≤ n) (hdom : Antitone low)
    (c : ℂ)
    (hreal :
      ((youngClebschRaise (n := n) high low hdeg row).adjoint.comp
        (youngClebschRaise (n := n) high low hdeg row))
          (dominantHighestRealVector hn low hdom) =
        c.re • dominantHighestRealVector hn low hdom -
          c.im • dominantHighestImaginaryVector hn low hdom)
    (himaginary :
      ((youngClebschRaise (n := n) high low hdeg row).adjoint.comp
        (youngClebschRaise (n := n) high low hdeg row))
          (dominantHighestImaginaryVector hn low hdom) =
        c.im • dominantHighestRealVector hn low hdom +
          c.re • dominantHighestImaginaryVector hn low hdom)
    (hcyclic : dominantHighestRotationWordSpan hn low hdom = ⊤) :
    (youngClebschRaise (n := n) high low hdeg row).adjoint.comp
        (youngClebschRaise (n := n) high low hdeg row) =
      c.re • LinearMap.id := by
  apply youngSymmetricRotationIntertwiner_eq_smul_id_of_dominantCyclicHighest
    hn low hdom
    ((youngClebschRaise (n := n) high low hdeg row).adjoint.comp
      (youngClebschRaise (n := n) high low hdeg row))
    (LinearMap.isSymmetric_adjoint_comp_self
      (youngClebschRaise (n := n) high low hdeg row))
  · exact youngClebschRaise_gram_rotation_intertwine high low hdeg row
  · exact hreal
  · exact himaginary
  · exact hcyclic

def arbitraryRowRaisingGramScalar {r n : ℕ}
    (high : Fin (r + 1) → ℕ) (row : Fin (r + 1)) : ℝ :=
  internalRowLowerGramScalar high row *
    (Module.finrank ℝ (HarmonicYoungSpace (n := n) high) : ℝ) /
    (Module.finrank ℝ
      (HarmonicYoungSpace (n := n)
        (loweredInternalYoungWeight high row)) : ℝ)

theorem youngClebschRaise_arbitrary_inner_of_dominantCyclicHighest
    {r n : ℕ} (high : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (ha : 0 < high row)
    (hn : 2 * (r + 1) ≤ n)
    (hdomhigh : Antitone high)
    (hdomlow : Antitone (loweredInternalYoungWeight high row))
    (c : ℂ)
    (hreal :
      ((youngClebschRaise (n := n) high
        (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row).adjoint.comp
        (youngClebschRaise (n := n) high
          (loweredInternalYoungWeight high row)
          (loweredInternalYoungWeight_sum_add_one high row ha) row))
          (dominantHighestRealVector hn
            (loweredInternalYoungWeight high row) hdomlow) =
        c.re • dominantHighestRealVector hn
          (loweredInternalYoungWeight high row) hdomlow -
          c.im • dominantHighestImaginaryVector hn
            (loweredInternalYoungWeight high row) hdomlow)
    (himaginary :
      ((youngClebschRaise (n := n) high
        (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row).adjoint.comp
        (youngClebschRaise (n := n) high
          (loweredInternalYoungWeight high row)
          (loweredInternalYoungWeight_sum_add_one high row ha) row))
          (dominantHighestImaginaryVector hn
            (loweredInternalYoungWeight high row) hdomlow) =
        c.im • dominantHighestRealVector hn
          (loweredInternalYoungWeight high row) hdomlow +
          c.re • dominantHighestImaginaryVector hn
            (loweredInternalYoungWeight high row) hdomlow)
    (hcyclic : dominantHighestRotationWordSpan hn
      (loweredInternalYoungWeight high row) hdomlow = ⊤)
    (p q : HarmonicYoungSpace (n := n)
      (loweredInternalYoungWeight high row)) :
    ⟪youngClebschRaise high (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row p,
      youngClebschRaise high (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row q⟫_ℝ =
      arbitraryRowRaisingGramScalar (n := n) high row * ⟪p, q⟫_ℝ := by
  let low := loweredInternalYoungWeight high row
  let hdeg := loweredInternalYoungWeight_sum_add_one high row ha
  have hscalar :
      (youngClebschRaise (n := n) high low hdeg row).adjoint.comp
          (youngClebschRaise (n := n) high low hdeg row) =
        c.re • LinearMap.id := by
    exact youngClebschRaise_gram_scalar_of_dominantCyclicHighest
      high low hdeg row hn hdomlow c hreal himaginary hcyclic
  have hlower :
      (youngClebschLower (n := n) low high hdeg row).adjoint.comp
          (youngClebschLower (n := n) low high hdeg row) =
        internalRowLowerGramScalar high row • LinearMap.id := by
    exact youngClebschLower_arbitrary_adjoint_comp_self
      high row ha hdomhigh
  have hfin : 0 < Module.finrank ℝ (HarmonicYoungSpace (n := n) low) :=
    finrank_harmonicYoung_pos_of_antitone hn low hdomlow
  have hc : c.re = arbitraryRowRaisingGramScalar (n := n) high row := by
    exact youngClebschRaise_scalar_eq_lower_dimension_ratio
      high low hdeg row c.re (internalRowLowerGramScalar high row)
      hscalar hlower hfin
  calc
    ⟪youngClebschRaise high low hdeg row p,
      youngClebschRaise high low hdeg row q⟫_ℝ =
        ⟪p, ((youngClebschRaise high low hdeg row).adjoint.comp
          (youngClebschRaise high low hdeg row)) q⟫_ℝ := by
      rw [LinearMap.comp_apply]
      exact (LinearMap.adjoint_inner_right
        (youngClebschRaise high low hdeg row) p
        (youngClebschRaise high low hdeg row q)).symm
    _ = c.re * ⟪p, q⟫_ℝ := by
      rw [hscalar]
      change ⟪p, c.re • q⟫_ℝ = c.re * ⟪p, q⟫_ℝ
      exact real_inner_smul_right p q c.re
    _ = arbitraryRowRaisingGramScalar (n := n) high row *
      ⟪p, q⟫_ℝ := by rw [hc]

end ArbitraryRowRaisingSchurTraceGram

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace IsotropicAmbientHighestLine

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine

theorem rowDerivation_nullSubstitution_sourceRowRoot
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (i j : Fin (r + 1))
    (q : SourceMatrix (r + 1)) :
    rowDerivation i j (nullSubstitution h q) =
      nullSubstitution h (sourceRowRoot i j q) := by
  rw [← complexPolarization_eq_rowDerivation,
    complexPolarization_nullSubstitution]
  congr 1
  exact (sourceRowRoot_apply i j q).symm

theorem ambientPositiveRoot_nullSubstitution_sourceColumnRoot
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (i j : Fin (r + 1))
    (q : SourceMatrix (r + 1)) :
    ambientPositiveRoot h i j (nullSubstitution h q) =
      (2 : ℂ) • nullSubstitution h (sourceColumnRoot i j q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
      simp [nullSubstitution]
  | add p q hp hq =>
      simp only [map_add, hp, hq, smul_add]
  | mul_X q z hq =>
      rcases z with ⟨a, b⟩
      rw [map_mul, (ambientPositiveRoot h i j).leibniz,
        (sourceColumnRoot i j).leibniz]
      simp only [Algebra.smul_def, map_add, map_mul,
        nullSubstitution_X]
      rw [hq]
      rw [← isotropicVariable_eq_nullRowLinearForm,
        ambientPositiveRoot_isotropicVariable,
        sourceColumnRoot_X]
      by_cases hjb : j = b
      · subst b
        simp [Algebra.smul_def, isotropicVariable_eq_nullRowLinearForm]
        ring
      · simp [hjb, Algebra.smul_def,
          isotropicVariable_eq_nullRowLinearForm]
        ring

theorem ambientCartan_nullSubstitution_sourceColumnRoot
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (i : Fin (r + 1)) (q : SourceMatrix (r + 1)) :
    ambientCartan h i (nullSubstitution h q) =
      (2 : ℂ) • nullSubstitution h (sourceColumnRoot i i q) :=
  ambientPositiveRoot_nullSubstitution_sourceColumnRoot h i i q

def sourceMatrixHighestSubmodule {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Submodule ℂ (SourceMatrix (r + 1)) :=
  (⨅ i : Fin (r + 1), LinearMap.ker
    ((sourceRowRoot i i).toLinearMap -
      (lam i : ℂ) • LinearMap.id)) ⊓
  (⨅ i : Fin (r + 1), LinearMap.ker
    ((sourceColumnRoot i i).toLinearMap -
      (lam i : ℂ) • LinearMap.id)) ⊓
  (⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1), ⨅ (_ : i < j),
    LinearMap.ker (sourceRowRoot i j).toLinearMap)

theorem mem_sourceMatrixHighestSubmodule {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (q : SourceMatrix (r + 1)) :
    q ∈ sourceMatrixHighestSubmodule lam ↔
      (∀ i, sourceRowRoot i i q = (lam i : ℂ) • q) ∧
      (∀ i, sourceColumnRoot i i q = (lam i : ℂ) • q) ∧
      (∀ i j, i < j → sourceRowRoot i j q = 0) := by
  simp only [sourceMatrixHighestSubmodule, Submodule.mem_inf,
    Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  aesop

def ambientIsotropicHighestSubmodule {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (lam : Fin (r + 1) → ℕ) :
    Submodule ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  LinearMap.range (nullSubstitution h).toLinearMap ⊓
  (⨅ i : Fin (r + 1), LinearMap.ker
    ((rowDerivation i i).toLinearMap -
      (lam i : ℂ) • LinearMap.id)) ⊓
  (⨅ i : Fin (r + 1), LinearMap.ker
    ((ambientCartan h i).toLinearMap -
      ((2 * lam i : ℕ) : ℂ) • LinearMap.id)) ⊓
  (⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1), ⨅ (_ : i < j),
    LinearMap.ker (rowDerivation i j).toLinearMap)

theorem mem_ambientIsotropicHighestSubmodule {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (lam : Fin (r + 1) → ℕ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    f ∈ ambientIsotropicHighestSubmodule h lam ↔
      (∃ q : SourceMatrix (r + 1), nullSubstitution h q = f) ∧
      (∀ i, rowDerivation i i f = (lam i : ℂ) • f) ∧
      (∀ i, ambientCartan h i f = ((2 * lam i : ℕ) : ℂ) • f) ∧
      (∀ i j, i < j → rowDerivation i j f = 0) := by
  simp only [ambientIsotropicHighestSubmodule, Submodule.mem_inf,
    Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
    LinearMap.mem_range]
  aesop

theorem sourceRowRoot_eigen_of_ambient
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (i : Fin (r + 1)) (q : SourceMatrix (r + 1)) (c : ℂ)
    (heigen : rowDerivation i i (nullSubstitution h q) =
      c • nullSubstitution h q) :
    sourceRowRoot i i q = c • q := by
  apply nullSubstitution_injective h
  rw [map_smul, ← rowDerivation_nullSubstitution_sourceRowRoot]
  exact heigen

theorem sourceColumnRoot_eigen_of_ambient
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (i : Fin (r + 1)) (q : SourceMatrix (r + 1)) (k : ℕ)
    (heigen : ambientCartan h i (nullSubstitution h q) =
      ((2 * k : ℕ) : ℂ) • nullSubstitution h q) :
    sourceColumnRoot i i q = (k : ℂ) • q := by
  rw [ambientCartan_nullSubstitution_sourceColumnRoot] at heigen
  have hcast : ((2 * k : ℕ) : ℂ) = (2 : ℂ) * (k : ℂ) := by
    norm_num
  rw [hcast, mul_smul] at heigen
  have hzero : (2 : ℂ) •
      (nullSubstitution h (sourceColumnRoot i i q) -
        (k : ℂ) • nullSubstitution h q) = 0 := by
    rw [smul_sub, heigen, sub_self]
  have hcancel :
      nullSubstitution h (sourceColumnRoot i i q) =
        (k : ℂ) • nullSubstitution h q :=
    sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
  apply nullSubstitution_injective h
  rw [map_smul]
  exact hcancel

theorem ambientIsotropicHighestSubmodule_eq_map_source
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) :
    ambientIsotropicHighestSubmodule h lam =
      Submodule.map (nullSubstitution h).toLinearMap
        (sourceMatrixHighestSubmodule lam) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨⟨q, rfl⟩, hrow, hcartan, hupper⟩ :=
      (mem_ambientIsotropicHighestSubmodule h lam f).mp hf
    refine ⟨q, (mem_sourceMatrixHighestSubmodule lam q).mpr
      ⟨?_, ?_, ?_⟩, rfl⟩
    · intro i
      exact sourceRowRoot_eigen_of_ambient h i q (lam i) (hrow i)
    · intro i
      exact sourceColumnRoot_eigen_of_ambient h i q (lam i)
        (hcartan i)
    · intro i j hij
      apply nullSubstitution_injective h
      rw [map_zero, ← rowDerivation_nullSubstitution_sourceRowRoot]
      exact hupper i j hij
  · rintro f ⟨q, hq, rfl⟩
    obtain ⟨hrow, hcol, hupper⟩ :=
      (mem_sourceMatrixHighestSubmodule lam q).mp hq
    apply (mem_ambientIsotropicHighestSubmodule h lam _).mpr
    refine ⟨⟨q, rfl⟩, ?_, ?_, ?_⟩
    · intro i
      change rowDerivation i i (nullSubstitution h q) =
        (lam i : ℂ) • nullSubstitution h q
      rw [rowDerivation_nullSubstitution_sourceRowRoot,
        hrow i, map_smul]
    · intro i
      change ambientCartan h i (nullSubstitution h q) =
        ((2 * lam i : ℕ) : ℂ) • nullSubstitution h q
      rw [ambientCartan_nullSubstitution_sourceColumnRoot,
        hcol i, map_smul, ← mul_smul]
      norm_num
    · intro i j hij
      change rowDerivation i j (nullSubstitution h q) = _
      rw [rowDerivation_nullSubstitution_sourceRowRoot,
        hupper i j hij, map_zero]

theorem finrank_ambientIsotropicHighestSubmodule_eq_source
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℂ (ambientIsotropicHighestSubmodule h lam) =
      Module.finrank ℂ (sourceMatrixHighestSubmodule lam) := by
  rw [ambientIsotropicHighestSubmodule_eq_map_source]
  exact (Submodule.equivMapOfInjective
    (nullSubstitution h).toLinearMap
    (nullSubstitution_injective h)
    (sourceMatrixHighestSubmodule lam)).finrank_eq.symm

theorem sourceHighestWeightPolynomial_mem_sourceMatrixHighestSubmodule
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    sourceHighestWeightPolynomial (signatureExponent lam) ∈
      sourceMatrixHighestSubmodule lam := by
  rw [mem_sourceMatrixHighestSubmodule]
  have hsig := determinantWeight_signatureExponent lam hdom
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [sourceRowRoot_sourceHighestWeightPolynomial_self,
      congrFun hsig i]
  · intro i
    rw [sourceColumnRoot_sourceHighestWeightPolynomial_self,
      congrFun hsig i]
  · intro i j hij
    exact sourceRowRoot_sourceHighestWeightPolynomial_upper
      (signatureExponent lam) i j hij

theorem sourceHighestWeightPolynomial_ne_zero
    {r : ℕ} (lam : Fin (r + 1) → ℕ) :
    sourceHighestWeightPolynomial (signatureExponent lam) ≠ 0 := by
  intro hzero
  have heval := eval_sourceHighestWeightPolynomial (signatureExponent lam)
  simp [hzero] at heval

theorem ambientIsotropicHighestSubmodule_eq_span_iff_source_finrank
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    ambientIsotropicHighestSubmodule h lam =
      Submodule.span ℂ
        {highestWeightPolynomial h (signatureExponent lam)} ↔
      Module.finrank ℂ (sourceMatrixHighestSubmodule lam) = 1 := by
  constructor
  · intro hline
    rw [← finrank_ambientIsotropicHighestSubmodule_eq_source h lam,
      hline]
    exact finrank_span_singleton
      (highestWeightPolynomial_ne_zero h (signatureExponent lam))
  · intro hdim
    rw [ambientIsotropicHighestSubmodule_eq_map_source]
    have hsource : sourceMatrixHighestSubmodule lam =
        Submodule.span ℂ
          {sourceHighestWeightPolynomial (signatureExponent lam)} :=
      eq_span_singleton_of_mem_of_finrank_eq_one hdim
        (sourceHighestWeightPolynomial_mem_sourceMatrixHighestSubmodule
          lam hdom)
        (sourceHighestWeightPolynomial_ne_zero lam)
    rw [hsource, LinearMap.map_span]
    simp [nullSubstitution_sourceHighestWeightPolynomial]

end IsotropicAmbientHighestLine

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators

namespace HigherYoungAllRankSourceHighestKernel

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine

theorem sourceColumnRoot_sourceLeadingMinor_upper {r : ℕ}
    (i j : Fin (r + 1)) (hij : i < j) (k : Fin (r + 1)) :
    sourceColumnRoot i j (sourceLeadingMinor k) = 0 := by
  classical
  unfold sourceLeadingMinor
  by_cases hj : j.val ≤ k.val
  · let jj : Fin (k.val + 1) := ⟨j.val, by omega⟩
    let ii : Fin (k.val + 1) := ⟨i.val, by
      have hijv : i.val < j.val := hij
      omega⟩
    have hjj : minorIndex k jj = j := Fin.ext rfl
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [derivation_det_singleColumn (sourceColumnRoot i j)
      (fun a b : Fin (k.val + 1) =>
        MvPolynomial.X (minorIndex k a, minorIndex k b)) jj]
    · have hcol :
          (fun a : Fin (k.val + 1) =>
            sourceColumnRoot i j
              (MvPolynomial.X (minorIndex k a, minorIndex k jj))) =
          (fun a : Fin (k.val + 1) =>
            MvPolynomial.X (minorIndex k a, minorIndex k ii)) := by
        funext a
        rw [sourceColumnRoot_X, hjj, hii, if_pos rfl]
      rw [hcol]
      apply Matrix.det_updateCol_eq_zero
      intro heq
      have hv := congrArg Fin.val heq
      have hijv : i.val < j.val := hij
      change i.val = j.val at hv
      omega
    · intro a b hab
      rw [sourceColumnRoot_X]
      have hne : j ≠ minorIndex k b := by
        intro heq
        apply hab
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change j.val = b.val at hv
        exact hv.symm
      simp [hne]
  · apply derivation_det_eq_zero
    intro a b
    rw [sourceColumnRoot_X]
    have hne : j ≠ minorIndex k b := by
      intro heq
      have hv := congrArg Fin.val heq
      change j.val = b.val at hv
      have hb := b.isLt
      omega
    simp [hne]

theorem sourceColumnRoot_sourceHighestWeightPolynomial_upper {r : ℕ}
    (e : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i < j) :
    sourceColumnRoot i j (sourceHighestWeightPolynomial e) = 0 := by
  classical
  unfold sourceHighestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(sourceColumnRoot i j).leibniz_pow,
    sourceColumnRoot_sourceLeadingMinor_upper i j hij k]
  simp

def sourceHighestKernel {r : ℕ} (lam : Fin (r + 1) → ℕ) :
    Submodule ℂ (SourceMatrix (r + 1)) :=
  (⨅ i : Fin (r + 1), LinearMap.ker
      ((sourceRowRoot i i).toLinearMap -
        (lam i : ℂ) • LinearMap.id)) ⊓
    (⨅ i : Fin (r + 1), LinearMap.ker
      ((sourceColumnRoot i i).toLinearMap -
        (lam i : ℂ) • LinearMap.id)) ⊓
    (⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1), ⨅ (_ : i < j),
      LinearMap.ker (sourceRowRoot i j).toLinearMap) ⊓
    (⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1), ⨅ (_ : i < j),
      LinearMap.ker (sourceColumnRoot i j).toLinearMap)

theorem mem_sourceHighestKernel {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (q : SourceMatrix (r + 1)) :
    q ∈ sourceHighestKernel lam ↔
      (∀ i : Fin (r + 1), sourceRowRoot i i q = (lam i : ℂ) • q) ∧
      (∀ i : Fin (r + 1), sourceColumnRoot i i q = (lam i : ℂ) • q) ∧
      (∀ i j : Fin (r + 1), i < j → sourceRowRoot i j q = 0) ∧
      (∀ i j : Fin (r + 1), i < j → sourceColumnRoot i j q = 0) := by
  simp only [sourceHighestKernel, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  aesop

theorem sourceHighestWeightPolynomial_mem_sourceHighestKernel
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    sourceHighestWeightPolynomial (signatureExponent lam) ∈
      sourceHighestKernel lam := by
  rw [mem_sourceHighestKernel]
  have hweight := determinantWeight_signatureExponent lam hdom
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [sourceRowRoot_sourceHighestWeightPolynomial_self,
      congrFun hweight i]
  · intro i
    rw [sourceColumnRoot_sourceHighestWeightPolynomial_self,
      congrFun hweight i]
  · exact sourceRowRoot_sourceHighestWeightPolynomial_upper
      (signatureExponent lam)
  · exact sourceColumnRoot_sourceHighestWeightPolynomial_upper
      (signatureExponent lam)

end HigherYoungAllRankSourceHighestKernel

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HigherYoungAllRankSourceDiagonalBalance

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine

def sourceDiagonalExponent {m : ℕ} (lam : Fin m → ℕ) :
    Fin m × Fin m →₀ ℕ :=
  ∑ i : Fin m, Finsupp.single (i, i) (lam i)

@[simp] theorem sourceDiagonalExponent_apply {m : ℕ}
    (lam : Fin m → ℕ) (i j : Fin m) :
    sourceDiagonalExponent lam (i, j) =
      if i = j then lam i else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp [sourceDiagonalExponent, Finsupp.single_apply]
  · simp [sourceDiagonalExponent, Finsupp.single_apply, hij]

theorem rowWeightedEntry_le_columnWeightedEntry {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ)
    (hbelow : ∀ i j : Fin m, j < i → d (i, j) = 0)
    (i j : Fin m) :
    i.val * d (i, j) ≤ j.val * d (i, j) := by
  by_cases hji : j < i
  · simp [hbelow i j hji]
  · exact Nat.mul_le_mul_right (d (i, j))
      (show i.val ≤ j.val from Fin.le_iff_val_le_val.mp (le_of_not_gt hji))

theorem rowWeightedMass_eq_columnWeightedMass {m : ℕ}
    (lam : Fin m → ℕ) (d : Fin m × Fin m →₀ ℕ)
    (hrow : ∀ i : Fin m, sourceRowDegree d i = lam i)
    (hcolumn : ∀ i : Fin m, sourceColumnDegree d i = lam i) :
    (∑ i : Fin m, ∑ j : Fin m, i.val * d (i, j)) =
      ∑ i : Fin m, ∑ j : Fin m, j.val * d (i, j) := by
  calc
    (∑ i : Fin m, ∑ j : Fin m, i.val * d (i, j)) =
        ∑ i : Fin m, i.val * sourceRowDegree d i := by
          simp [sourceRowDegree, Finset.mul_sum]
    _ = ∑ i : Fin m, i.val * lam i := by simp_rw [hrow]
    _ = ∑ j : Fin m, j.val * sourceColumnDegree d j := by
          simp_rw [hcolumn]
    _ = ∑ j : Fin m, ∑ i : Fin m, j.val * d (i, j) := by
          simp [sourceColumnDegree, Finset.mul_sum]
    _ = ∑ i : Fin m, ∑ j : Fin m, j.val * d (i, j) := by
          rw [Finset.sum_comm]

theorem rowWeightedEntry_eq_columnWeightedEntry_of_balance {m : ℕ}
    (lam : Fin m → ℕ) (d : Fin m × Fin m →₀ ℕ)
    (hrow : ∀ i : Fin m, sourceRowDegree d i = lam i)
    (hcolumn : ∀ i : Fin m, sourceColumnDegree d i = lam i)
    (hbelow : ∀ i j : Fin m, j < i → d (i, j) = 0)
    (i j : Fin m) :
    i.val * d (i, j) = j.val * d (i, j) := by
  have hmass := rowWeightedMass_eq_columnWeightedMass
    lam d hrow hcolumn
  have hroweq : ∀ a : Fin m,
      (∑ b : Fin m, a.val * d (a, b)) =
        ∑ b : Fin m, b.val * d (a, b) := by
    intro a
    exact (Finset.sum_eq_sum_iff_of_le (fun b _ =>
      Finset.sum_le_sum (fun c _ =>
        rowWeightedEntry_le_columnWeightedEntry d hbelow b c))).mp
          hmass a (Finset.mem_univ a)
  exact (Finset.sum_eq_sum_iff_of_le (fun b _ =>
    rowWeightedEntry_le_columnWeightedEntry d hbelow i b)).mp
      (hroweq i) j (Finset.mem_univ j)

theorem sourceExponent_above_eq_zero_of_diagonalBalance {m : ℕ}
    (lam : Fin m → ℕ) (d : Fin m × Fin m →₀ ℕ)
    (hrow : ∀ i : Fin m, sourceRowDegree d i = lam i)
    (hcolumn : ∀ i : Fin m, sourceColumnDegree d i = lam i)
    (hbelow : ∀ i j : Fin m, j < i → d (i, j) = 0)
    (i j : Fin m) (hij : i < j) : d (i, j) = 0 := by
  by_contra hnonzero
  have hpositive : 0 < d (i, j) := Nat.pos_of_ne_zero hnonzero
  have hstrict : i.val * d (i, j) < j.val * d (i, j) :=
    Nat.mul_lt_mul_of_pos_right (show i.val < j.val from hij) hpositive
  exact (Nat.ne_of_lt hstrict)
    (rowWeightedEntry_eq_columnWeightedEntry_of_balance
      lam d hrow hcolumn hbelow i j)

theorem sourceExponent_offDiagonal_eq_zero_of_diagonalBalance {m : ℕ}
    (lam : Fin m → ℕ) (d : Fin m × Fin m →₀ ℕ)
    (hrow : ∀ i : Fin m, sourceRowDegree d i = lam i)
    (hcolumn : ∀ i : Fin m, sourceColumnDegree d i = lam i)
    (hbelow : ∀ i j : Fin m, j < i → d (i, j) = 0)
    (i j : Fin m) (hij : i ≠ j) : d (i, j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact sourceExponent_above_eq_zero_of_diagonalBalance
      lam d hrow hcolumn hbelow i j hlt
  · exact hbelow i j hgt

theorem sourceExponent_diagonal_eq_of_diagonalBalance {m : ℕ}
    (lam : Fin m → ℕ) (d : Fin m × Fin m →₀ ℕ)
    (hrow : ∀ i : Fin m, sourceRowDegree d i = lam i)
    (hcolumn : ∀ i : Fin m, sourceColumnDegree d i = lam i)
    (hbelow : ∀ i j : Fin m, j < i → d (i, j) = 0)
    (i : Fin m) : d (i, i) = lam i := by
  calc
    d (i, i) = sourceRowDegree d i := by
      unfold sourceRowDegree
      symm
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact sourceExponent_offDiagonal_eq_zero_of_diagonalBalance
          lam d hrow hcolumn hbelow i j (Ne.symm hji)
      · simp
    _ = lam i := hrow i

theorem sourceExponent_eq_diagonal_of_upperTriangular
    {m : ℕ} (lam : Fin m → ℕ) (d : Fin m × Fin m →₀ ℕ)
    (hrow : ∀ i : Fin m, sourceRowDegree d i = lam i)
    (hcolumn : ∀ i : Fin m, sourceColumnDegree d i = lam i)
    (hbelow : ∀ i j : Fin m, j < i → d (i, j) = 0) :
    d = sourceDiagonalExponent lam := by
  ext z
  rcases z with ⟨i, j⟩
  by_cases hij : i = j
  · subst j
    simpa using sourceExponent_diagonal_eq_of_diagonalBalance
      lam d hrow hcolumn hbelow i
  · simp [hij, sourceExponent_offDiagonal_eq_zero_of_diagonalBalance
      lam d hrow hcolumn hbelow i j hij]

end HigherYoungAllRankSourceDiagonalBalance

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace HigherYoungAllRankSourceCoefficientStraightening

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherYoungAllRankSourceHighestKernel
open MetricCodes.Spherical.HigherYoungAllRankSourceDiagonalBalance

def belowDiagonalWeight {m : ℕ} (z : Fin m × Fin m) : ℕ :=
  z.1.val - z.2.val

def belowDiagonalMass {m : ℕ} (d : Fin m × Fin m →₀ ℕ) : ℕ :=
  ∑ z : Fin m × Fin m, belowDiagonalWeight z * d z

theorem belowDiagonalMass_add_single {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (z : Fin m × Fin m) (k : ℕ) :
    belowDiagonalMass (d + Finsupp.single z k) =
      belowDiagonalMass d + belowDiagonalWeight z * k := by
  classical
  unfold belowDiagonalMass
  simp_rw [Finsupp.add_apply, Finsupp.single_apply, mul_add,
    Finset.sum_add_distrib]
  simp

theorem belowDiagonalMass_sub_single_add {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (z : Fin m × Fin m)
    (hz : 0 < d z) :
    belowDiagonalMass (d - Finsupp.single z 1) +
        belowDiagonalWeight z = belowDiagonalMass d := by
  have heq : d - Finsupp.single z 1 + Finsupp.single z 1 = d := by
    ext w
    by_cases hw : w = z
    · subst w
      simp [Nat.sub_add_cancel hz]
    · simp [Finsupp.single_eq_of_ne hw]
  have hmass := belowDiagonalMass_add_single
    (d - Finsupp.single z 1) z 1
  simpa [heq] using hmass.symm

def upperRootTargetExponent {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m) :
    Fin m × Fin m →₀ ℕ :=
  d - Finsupp.single (j, i) 1 + Finsupp.single (i, i) 1

def upperRootSourceExponent {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j k : Fin m) :
    Fin m × Fin m →₀ ℕ :=
  upperRootTargetExponent d i j -
    Finsupp.single (i, k) 1 + Finsupp.single (j, k) 1

theorem upperRootSourceExponent_self {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m)
    (hij : i < j) (hpositive : 0 < d (j, i)) :
    upperRootSourceExponent d i j i = d := by
  ext z
  by_cases hji : z = (j, i)
  · subst z
    simp [upperRootSourceExponent, upperRootTargetExponent,
      ne_of_gt hij, Nat.sub_add_cancel hpositive]
  · by_cases hii : z = (i, i)
    · subst z
      simp [upperRootSourceExponent, upperRootTargetExponent,
        ne_of_lt hij]
    · simp [upperRootSourceExponent, upperRootTargetExponent,
        Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hii]

theorem upperRootTarget_coefficient_eq_zero {m : ℕ}
    (p : SourceMatrix m) (i j : Fin m) (hij : i < j)
    (d : Fin m × Fin m →₀ ℕ)
    (hhighest : sourceRowRoot i j p = 0) :
    (∑ k : Fin m,
      if upperRootTargetExponent d i j (i, k) = 0 then 0
      else (upperRootTargetExponent d i j (j, k) + 1 : ℕ) •
        p.coeff (upperRootSourceExponent d i j k)) = 0 := by
  have hcoeff := congrArg
    ((fun p => AddMonoidAlgebra.coeff p (upperRootTargetExponent d i j))) hhighest
  rw [sourceRowRoot_apply, MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_zero] at hcoeff
  convert hcoeff using 1
  apply Finset.sum_congr rfl
  intro k _
  exact (coeff_X_mul_pderiv_ne p (i, k) (j, k)
    (by intro heq; exact (ne_of_lt hij) (Prod.mk.inj heq).1)
    (upperRootTargetExponent d i j)).symm

theorem belowDiagonalMass_upperRootTarget_add {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m)
    (hij : i < j) (hpositive : 0 < d (j, i)) :
    belowDiagonalMass (upperRootTargetExponent d i j) +
      (j.val - i.val) = belowDiagonalMass d := by
  unfold upperRootTargetExponent
  rw [belowDiagonalMass_add_single]
  have hweight : belowDiagonalWeight (i, i) = 0 := by
    simp [belowDiagonalWeight]
  rw [hweight]
  simp only [zero_mul, add_zero]
  simpa [belowDiagonalWeight] using
    belowDiagonalMass_sub_single_add d (j, i) hpositive

theorem belowDiagonalMass_upperRootSource_lt {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j k : Fin m)
    (hij : i < j) (hik : i < k)
    (hpositive : 0 < d (j, i))
    (htarget : 0 < upperRootTargetExponent d i j (i, k)) :
    belowDiagonalMass (upperRootSourceExponent d i j k) <
      belowDiagonalMass d := by
  let e := upperRootTargetExponent d i j
  have hremove := belowDiagonalMass_sub_single_add e (i, k) htarget
  have hzero : belowDiagonalWeight (i, k) = 0 := by
    simp [belowDiagonalWeight]
    omega
  rw [hzero, add_zero] at hremove
  have hadd := belowDiagonalMass_add_single
    (e - Finsupp.single (i, k) 1) (j, k) 1
  have htargetmass := belowDiagonalMass_upperRootTarget_add
    d i j hij hpositive
  change belowDiagonalMass e + (j.val - i.val) =
    belowDiagonalMass d at htargetmass
  change belowDiagonalMass
      (e - Finsupp.single (i, k) 1 + Finsupp.single (j, k) 1) <
    belowDiagonalMass d
  rw [hadd]
  simp only [mul_one]
  rw [hremove]
  have hweight : belowDiagonalWeight (j, k) < j.val - i.val := by
    change j.val - k.val < j.val - i.val
    have hijv : i.val < j.val := hij
    have hikv : i.val < k.val := hik
    omega
  omega

@[simp] theorem upperRootTargetExponent_diagonal {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m) (hij : i < j) :
    upperRootTargetExponent d i j (i, i) = d (i, i) + 1 := by
  simp [upperRootTargetExponent, ne_of_lt hij]

theorem upperRootTargetExponent_below_add_one {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m)
    (hij : i < j) (hpositive : 0 < d (j, i)) :
    upperRootTargetExponent d i j (j, i) + 1 = d (j, i) := by
  simp [upperRootTargetExponent, ne_of_gt hij,
    Nat.sub_add_cancel hpositive]

theorem upperRootTargetExponent_earlierRow_of_ne {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j k : Fin m)
    (hij : i < j) (hki : k ≠ i) :
    upperRootTargetExponent d i j (i, k) = d (i, k) := by
  simp [upperRootTargetExponent, ne_of_lt hij, hki]

theorem upperRootTargetExponent_eq_zero_of_earlierColumn {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j k : Fin m)
    (hij : i < j) (hki : k < i)
    (hminimal : ∀ a b : Fin m, b < i → b < a → d (a, b) = 0) :
    upperRootTargetExponent d i j (i, k) = 0 := by
  rw [upperRootTargetExponent_earlierRow_of_ne d i j k hij
    (ne_of_lt hki)]
  exact hminimal i k hki hki

theorem coeff_eq_zero_of_minimalBelowColumn
    {m : ℕ} (p : SourceMatrix m)
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m)
    (hij : i < j) (hpositive : 0 < d (j, i))
    (hminimal : ∀ a b : Fin m, b < i → b < a → d (a, b) = 0)
    (hhighest : sourceRowRoot i j p = 0)
    (hinduction : ∀ e : Fin m × Fin m →₀ ℕ,
      belowDiagonalMass e < belowDiagonalMass d → p.coeff e = 0) :
    p.coeff d = 0 := by
  classical
  have hsum := upperRootTarget_coefficient_eq_zero p i j hij d hhighest
  have hcollapse :
      (∑ k : Fin m,
        if upperRootTargetExponent d i j (i, k) = 0 then 0
        else (upperRootTargetExponent d i j (j, k) + 1 : ℕ) •
          p.coeff (upperRootSourceExponent d i j k)) =
        (d (j, i) : ℕ) • p.coeff d := by
    rw [Finset.sum_eq_single i]
    · have hii : upperRootTargetExponent d i j (i, i) ≠ 0 := by
        rw [upperRootTargetExponent_diagonal d i j hij]
        omega
      simp only [hii, ↓reduceIte,
        upperRootSourceExponent_self d i j hij hpositive,
        upperRootTargetExponent_below_add_one d i j hij hpositive]
    · intro k _ hki
      rcases (lt_or_gt_of_ne hki) with hless | hgreater
      · rw [upperRootTargetExponent_eq_zero_of_earlierColumn
          d i j k hij hless hminimal]
        simp
      · by_cases htarget : upperRootTargetExponent d i j (i, k) = 0
        · simp [htarget]
        · have hlt := belowDiagonalMass_upperRootSource_lt
            d i j k hij hgreater hpositive
            (Nat.pos_of_ne_zero htarget)
          simp [htarget, hinduction _ hlt]
    · simp
  rw [hcollapse] at hsum
  have hscalar : (d (j, i) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hpositive
  simpa [nsmul_eq_mul, hscalar] using hsum

theorem exists_minimalBelowColumn_of_mass_pos {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ)
    (hmass : 0 < belowDiagonalMass d) :
    ∃ i j : Fin m, i < j ∧ 0 < d (j, i) ∧
      ∀ a b : Fin m, b < i → b < a → d (a, b) = 0 := by
  classical
  have hterm : ∃ z : Fin m × Fin m,
      0 < belowDiagonalWeight z * d z := by
    unfold belowDiagonalMass at hmass
    obtain ⟨z, _, hz⟩ := Finset.sum_pos_iff.mp hmass
    exact ⟨z, hz⟩
  obtain ⟨⟨j, i⟩, hterm⟩ := hterm
  have hweight : 0 < belowDiagonalWeight (j, i) := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hterm
  have hpositive : 0 < d (j, i) := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hterm
  have hij : i < j := by
    change i.val < j.val
    change 0 < j.val - i.val at hweight
    omega
  let P : ℕ → Prop := fun k =>
    ∃ a b : Fin m, b.val = k ∧ b < a ∧ 0 < d (a, b)
  have hex : ∃ k : ℕ, P k :=
    ⟨i.val, j, i, rfl, hij, hpositive⟩
  obtain ⟨j', i', hi', hij', hpositive'⟩ := Nat.find_spec hex
  refine ⟨i', j', hij', hpositive', ?_⟩
  intro a b hbi hba
  by_contra hzero
  have hpos : 0 < d (a, b) := Nat.pos_of_ne_zero hzero
  have hcandidate : P b.val := ⟨a, b, rfl, hba, hpos⟩
  have hleast : Nat.find hex ≤ b.val := Nat.find_min' hex hcandidate
  have hlt : b.val < i'.val := hbi
  omega

theorem eq_zero_of_upperRoots_of_massZero_coeff
    {m : ℕ} (p : SourceMatrix m)
    (hhighest : ∀ i j : Fin m, i < j → sourceRowRoot i j p = 0)
    (hzero : ∀ d : Fin m × Fin m →₀ ℕ,
      belowDiagonalMass d = 0 → p.coeff d = 0) :
    p = 0 := by
  have hcoeff : ∀ k : ℕ, ∀ d : Fin m × Fin m →₀ ℕ,
      belowDiagonalMass d = k → p.coeff d = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro d hd
        by_cases hk : k = 0
        · apply hzero d
          omega
        · have hmass : 0 < belowDiagonalMass d := by omega
          obtain ⟨i, j, hij, hpos, hminimal⟩ :=
            exists_minimalBelowColumn_of_mass_pos d hmass
          apply coeff_eq_zero_of_minimalBelowColumn
            p d i j hij hpos hminimal (hhighest i j hij)
          intro e he
          exact ih (belowDiagonalMass e) (by omega) e rfl
  apply MvPolynomial.ext
  intro d
  simpa using hcoeff (belowDiagonalMass d) d rfl

theorem belowDiagonal_entry_eq_zero_of_mass_eq_zero {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ)
    (hmass : belowDiagonalMass d = 0)
    (i j : Fin m) (hji : j < i) : d (i, j) = 0 := by
  classical
  have hle : belowDiagonalWeight (i, j) * d (i, j) ≤
      belowDiagonalMass d := by
    unfold belowDiagonalMass
    exact Finset.single_le_sum
      (f := fun z : Fin m × Fin m => belowDiagonalWeight z * d z)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (i, j))
  rw [hmass] at hle
  have hproduct : belowDiagonalWeight (i, j) * d (i, j) = 0 := by omega
  have hweight : belowDiagonalWeight (i, j) ≠ 0 := by
    change i.val - j.val ≠ 0
    have hvals : j.val < i.val := hji
    omega
  exact (mul_eq_zero.mp hproduct).resolve_left hweight

theorem sourceHighest_eq_zero_of_diagonalCoeff_eq_zero
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : SourceMatrix (r + 1))
    (hrow : ∀ i : Fin (r + 1),
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hcolumn : ∀ i : Fin (r + 1),
      sourceColumnRoot i i p = (lam i : ℂ) • p)
    (hhighest : ∀ i j : Fin (r + 1), i < j →
      sourceRowRoot i j p = 0)
    (hdiagonal : p.coeff (sourceDiagonalExponent lam) = 0) :
    p = 0 := by
  apply eq_zero_of_upperRoots_of_massZero_coeff p hhighest
  intro d hmass
  by_cases hcoeff : p.coeff d = 0
  · exact hcoeff
  · have hrowDegree : ∀ i : Fin (r + 1),
        sourceRowDegree d i = lam i := by
        intro i
        exact sourceRowDegree_eq_of_coeff_ne_zero
          p lam hrow d hcoeff i
    have hcolumnDegree : ∀ i : Fin (r + 1),
        sourceColumnDegree d i = lam i := by
        intro i
        exact sourceColumnDegree_eq_of_coeff_ne_zero
          p lam hcolumn d hcoeff i
    have hbelow : ∀ i j : Fin (r + 1), j < i → d (i, j) = 0 := by
      intro i j hji
      exact belowDiagonal_entry_eq_zero_of_mass_eq_zero d hmass i j hji
    have hdiag := sourceExponent_eq_diagonal_of_upperTriangular
      lam d hrowDegree hcolumnDegree hbelow
    exact (hcoeff (hdiag.symm ▸ hdiagonal)).elim

theorem sourceHighest_eq_of_diagonalCoeff_eq
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : SourceMatrix (r + 1))
    (hrowp : ∀ i : Fin (r + 1),
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hcolumnp : ∀ i : Fin (r + 1),
      sourceColumnRoot i i p = (lam i : ℂ) • p)
    (hhighestp : ∀ i j : Fin (r + 1), i < j →
      sourceRowRoot i j p = 0)
    (hrowq : ∀ i : Fin (r + 1),
      sourceRowRoot i i q = (lam i : ℂ) • q)
    (hcolumnq : ∀ i : Fin (r + 1),
      sourceColumnRoot i i q = (lam i : ℂ) • q)
    (hhighestq : ∀ i j : Fin (r + 1), i < j →
      sourceRowRoot i j q = 0)
    (hdiagonal : p.coeff (sourceDiagonalExponent lam) =
      q.coeff (sourceDiagonalExponent lam)) :
    p = q := by
  apply sub_eq_zero.mp
  apply sourceHighest_eq_zero_of_diagonalCoeff_eq_zero lam (p - q)
  · intro i
    rw [map_sub, hrowp i, hrowq i, smul_sub]
  · intro i
    rw [map_sub, hcolumnp i, hcolumnq i, smul_sub]
  · intro i j hij
    rw [map_sub, hhighestp i j hij, hhighestq i j hij, sub_self]
  · simp [hdiagonal]

theorem sourceHighestWeightPolynomial_diagonal_coeff_ne_zero
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    (sourceHighestWeightPolynomial (signatureExponent lam)).coeff
      (sourceDiagonalExponent lam) ≠ 0 := by
  intro hzero
  have hw := (mem_sourceHighestKernel lam
    (sourceHighestWeightPolynomial (signatureExponent lam))).mp
      (sourceHighestWeightPolynomial_mem_sourceHighestKernel lam hdom)
  have hpoly := sourceHighest_eq_zero_of_diagonalCoeff_eq_zero
    lam (sourceHighestWeightPolynomial (signatureExponent lam))
    hw.1 hw.2.1 hw.2.2.1 hzero
  have heval := eval_sourceHighestWeightPolynomial (signatureExponent lam)
  simp [hpoly] at heval

end HigherYoungAllRankSourceCoefficientStraightening

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators

namespace HigherYoungAllRankIsotropicHighestMultiplicityOne

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherYoungAllRankSourceHighestKernel
open MetricCodes.Spherical.HigherYoungAllRankSourceCoefficientStraightening
open MetricCodes.Spherical.HigherYoungAllRankSourceDiagonalBalance

theorem sourceMatrixHighestSubmodule_eq_span
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    sourceMatrixHighestSubmodule lam =
      Submodule.span ℂ
        {sourceHighestWeightPolynomial (signatureExponent lam)} := by
  apply le_antisymm
  · intro p hp
    obtain ⟨hrowp, hcolumnp, hhighestp⟩ :=
      (mem_sourceMatrixHighestSubmodule lam p).mp hp
    let w := sourceHighestWeightPolynomial (signatureExponent lam)
    have hw := (mem_sourceMatrixHighestSubmodule lam w).mp
      (sourceHighestWeightPolynomial_mem_sourceMatrixHighestSubmodule
        lam hdom)
    let d := sourceDiagonalExponent lam
    have hwd : w.coeff d ≠ 0 :=
      sourceHighestWeightPolynomial_diagonal_coeff_ne_zero lam hdom
    let c : ℂ := p.coeff d / w.coeff d
    have hrow : ∀ i : Fin (r + 1),
        sourceRowRoot i i (c • w) = (lam i : ℂ) • (c • w) := by
      intro i
      rw [(sourceRowRoot i i).map_smul, hw.1 i]
      module
    have hcolumn : ∀ i : Fin (r + 1),
        sourceColumnRoot i i (c • w) = (lam i : ℂ) • (c • w) := by
      intro i
      rw [(sourceColumnRoot i i).map_smul, hw.2.1 i]
      module
    have hupper : ∀ i j : Fin (r + 1), i < j →
        sourceRowRoot i j (c • w) = 0 := by
      intro i j hij
      rw [(sourceRowRoot i j).map_smul, hw.2.2 i j hij, smul_zero]
    have hdiag : p.coeff d = (c • w).coeff d := by
      rw [MvPolynomial.coeff_smul]
      change p.coeff d = c * w.coeff d
      dsimp [c]
      field_simp
    have heq := sourceHighest_eq_of_diagonalCoeff_eq lam p (c • w)
      hrowp hcolumnp hhighestp hrow hcolumn hupper hdiag
    rw [heq]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le]
    exact Set.singleton_subset_iff.mpr
      (sourceHighestWeightPolynomial_mem_sourceMatrixHighestSubmodule
        lam hdom)

theorem finrank_sourceMatrixHighestSubmodule
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Module.finrank ℂ (sourceMatrixHighestSubmodule lam) = 1 := by
  rw [sourceMatrixHighestSubmodule_eq_span lam hdom]
  exact finrank_span_singleton
    (IsotropicAmbientHighestLine.sourceHighestWeightPolynomial_ne_zero lam)

theorem ambientIsotropicHighestSubmodule_eq_determinant_span
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    ambientIsotropicHighestSubmodule h lam =
      Submodule.span ℂ
        {highestWeightPolynomial h (signatureExponent lam)} :=
  (ambientIsotropicHighestSubmodule_eq_span_iff_source_finrank
    h lam hdom).mpr (finrank_sourceMatrixHighestSubmodule lam hdom)

theorem finrank_ambientIsotropicHighestSubmodule
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Module.finrank ℂ (ambientIsotropicHighestSubmodule h lam) = 1 := by
  rw [finrank_ambientIsotropicHighestSubmodule_eq_source]
  exact finrank_sourceMatrixHighestSubmodule lam hdom

theorem ambientIsotropicHighest_eq_diagonal_smul
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ ambientIsotropicHighestSubmodule h lam) :
    f = MvPolynomial.eval diagonalEvaluation f •
      highestWeightPolynomial h (signatureExponent lam) := by
  rw [ambientIsotropicHighestSubmodule_eq_determinant_span h lam hdom] at hf
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
  have heval : MvPolynomial.eval diagonalEvaluation f = c := by
    rw [← hc]
    simp [Algebra.smul_def,
      eval_highestWeightPolynomial h (signatureExponent lam)]
  rw [heval]
  exact hc.symm

end HigherYoungAllRankIsotropicHighestMultiplicityOne

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators InnerProductSpace

namespace HigherYoungArbitraryRankGelfandTsetlinHighestEigenpair

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankIsotropicHighestMultiplicityOne
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

def youngEndomorphismHighestPolynomial
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  polynomialComplexification
      ((A (dominantHighestRealVector hn mu hdom) :
        HarmonicYoungSpace (n := n) mu) : PolynomialSpace r n) +
    Complex.I • polynomialComplexification
      ((A (dominantHighestImaginaryVector hn mu hdom) :
        HarmonicYoungSpace (n := n) mu) : PolynomialSpace r n)

theorem polynomialRealPart_youngEndomorphismHighestPolynomial
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu) :
    polynomialRealPart
        (youngEndomorphismHighestPolynomial hn mu hdom A) =
      ((A (dominantHighestRealVector hn mu hdom) :
        HarmonicYoungSpace (n := n) mu) : PolynomialSpace r n) := by
  unfold youngEndomorphismHighestPolynomial
  rw [map_add, polynomialRealPart_complex_smul,
    polynomialRealPart_complexification,
    polynomialRealPart_complexification,
    polynomialImaginaryPart_complexification]
  simp

theorem polynomialImaginaryPart_youngEndomorphismHighestPolynomial
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu) :
    polynomialImaginaryPart
        (youngEndomorphismHighestPolynomial hn mu hdom A) =
      ((A (dominantHighestImaginaryVector hn mu hdom) :
        HarmonicYoungSpace (n := n) mu) : PolynomialSpace r n) := by
  unfold youngEndomorphismHighestPolynomial
  rw [map_add, polynomialImaginaryPart_complex_smul,
    polynomialImaginaryPart_complexification,
    polynomialImaginaryPart_complexification,
    polynomialRealPart_complexification]
  simp

theorem youngEndomorphism_dominantHighest_eigenpair
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu)
    (hhighest : youngEndomorphismHighestPolynomial hn mu hdom A ∈
      ambientIsotropicHighestSubmodule hn mu) :
    ∃ c : ℂ,
      A (dominantHighestRealVector hn mu hdom) =
          c.re • dominantHighestRealVector hn mu hdom -
            c.im • dominantHighestImaginaryVector hn mu hdom ∧
        A (dominantHighestImaginaryVector hn mu hdom) =
          c.im • dominantHighestRealVector hn mu hdom +
            c.re • dominantHighestImaginaryVector hn mu hdom := by
  let f := youngEndomorphismHighestPolynomial hn mu hdom A
  let c := MvPolynomial.eval diagonalEvaluation f
  have hline : f = c • highestWeightPolynomial hn (signatureExponent mu) :=
    ambientIsotropicHighest_eq_diagonal_smul hn mu hdom hhighest
  refine ⟨c, ?_, ?_⟩
  · apply Subtype.ext
    have hreal := congrArg polynomialRealPart hline
    rw [polynomialRealPart_youngEndomorphismHighestPolynomial,
      polynomialRealPart_complex_smul] at hreal
    exact hreal
  · apply Subtype.ext
    have himag := congrArg polynomialImaginaryPart hline
    rw [polynomialImaginaryPart_youngEndomorphismHighestPolynomial,
      polynomialImaginaryPart_complex_smul] at himag
    exact himag.trans (add_comm _ _)

end HigherYoungArbitraryRankGelfandTsetlinHighestEigenpair

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherHarmonicYoung.ArbitraryRowRaiseLowerTensorTrace

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def arbitraryRowRaiseTensorGramScalar
    {r n : ℕ} (high : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) : ℝ :=
  internalRowLowerGramScalar high row *
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) high) : ℝ) /
    (Module.finrank ℝ
      (HarmonicYoungSpace (n := n)
        (loweredInternalYoungWeight high row)) : ℝ)

theorem arbitraryRowRaiseTensorGramScalar_pos
    {r n : ℕ} (high : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hn : 2 * (r + 1) ≤ n)
    (hrow : 0 < high row)
    (hdomhigh : Antitone high)
    (hdomlow : Antitone (loweredInternalYoungWeight high row))
    (hstrict : ∀ j : Fin (r + 1),
      j.val = row.val + 1 → high j < high row) :
    0 < arbitraryRowRaiseTensorGramScalar (n := n) high row := by
  unfold arbitraryRowRaiseTensorGramScalar
  apply div_pos
  · apply mul_pos
    · exact internalRowLowerGramScalar_pos high row hrow hstrict
    · exact_mod_cast finrank_harmonicYoung_pos_of_antitone
        hn high hdomhigh
  · exact_mod_cast finrank_harmonicYoung_pos_of_antitone
      hn (loweredInternalYoungWeight high row) hdomlow

end HigherHarmonicYoung.ArbitraryRowRaiseLowerTensorTrace

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators

namespace HigherYoungAmbientCartanIsotropicEigenvalues

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

theorem pderiv_even_conjugateIsotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then 1 else 0 := by
  classical
  simp [conjugateIsotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff, evenCoordinate_inj,
    evenCoordinate_ne_oddCoordinate, Ne.symm
      (evenCoordinate_ne_oddCoordinate h p j), eq_comm]

theorem pderiv_odd_conjugateIsotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then -MvPolynomial.C Complex.I else 0 := by
  classical
  simp [conjugateIsotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff, oddCoordinate_inj,
    evenCoordinate_ne_oddCoordinate,
    Ne.symm (evenCoordinate_ne_oddCoordinate h j p), eq_comm]
  split_ifs <;> simp

theorem ambientCartan_conjugateIsotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p i j : Fin (r + 1)) :
    ambientCartan h p (conjugateIsotropicVariable h i j) =
      if p = j then (-2 : ℂ) • conjugateIsotropicVariable h i j else 0 := by
  classical
  change ambientPositiveRoot h p p
    (conjugateIsotropicVariable h i j) = _
  rw [ambientPositiveRoot_apply]
  simp_rw [pderiv_even_conjugateIsotropicVariable,
    pderiv_odd_conjugateIsotropicVariable]
  by_cases hpj : p = j
  · subst j
    simp only [and_true, ↓reduceIte]
    have hterm (a : Fin (r + 1)) :
        (isotropicVariable h a p *
          ((if a = i then 1 else 0) -
            MvPolynomial.C Complex.I *
              (if a = i then -MvPolynomial.C Complex.I else 0)) -
          conjugateIsotropicVariable h a p *
          ((if a = i then 1 else 0) +
            MvPolynomial.C Complex.I *
              (if a = i then -MvPolynomial.C Complex.I else 0))) =
          if a = i then (-2 : ℂ) • conjugateIsotropicVariable h i p
          else 0 := by
      by_cases hai : a = i
      · subst a
        simp [Algebra.smul_def, ← map_mul, Complex.I_mul_I]
        rw [map_ofNat (MvPolynomial.C :
          ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
        ring
      · simp [hai]
    simp_rw [hterm]
    simp
  · simp [hpj]

theorem ambientCartan_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientCartan h p
      (MvPolynomial.X (variableIndex a t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
  classical
  change ambientPositiveRoot h p p
    (MvPolynomial.X (variableIndex a t)) = 0
  rw [ambientPositiveRoot_apply]
  apply Finset.sum_eq_zero
  intro b _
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
  simp [MvPolynomial.pderiv_X, Pi.single_apply,
    DeterminantVectors.variableIndex_eq_iff, he, ho, Ne.symm he, Ne.symm ho]

def totalAmbientCartan {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ p : Fin (r + 1), ambientCartan h p

@[simp] theorem totalAmbientCartan_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    totalAmbientCartan h f = ∑ p : Fin (r + 1), ambientCartan h p f := by
  change (Derivation.coeFnAddMonoidHom
    (∑ p : Fin (r + 1), ambientCartan h p)) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem totalAmbientCartan_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    totalAmbientCartan h (isotropicVariable h i j) =
      (2 : ℂ) • isotropicVariable h i j := by
  rw [totalAmbientCartan_apply]
  simp_rw [ambientCartan_isotropicVariable]
  simp

theorem totalAmbientCartan_conjugateIsotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    totalAmbientCartan h (conjugateIsotropicVariable h i j) =
      (-2 : ℂ) • conjugateIsotropicVariable h i j := by
  rw [totalAmbientCartan_apply]
  simp_rw [ambientCartan_conjugateIsotropicVariable]
  simp

theorem totalAmbientCartan_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    totalAmbientCartan h
      (MvPolynomial.X (variableIndex a t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
  rw [totalAmbientCartan_apply]
  simp [ambientCartan_X_unused h _ a t ht]

end HigherYoungAmbientCartanIsotropicEigenvalues

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HigherYoungAmbientRootRotationDecomposition

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem complexAmbientRotation_apply {r n : ℕ} (a b : Fin n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexAmbientRotation (r := r) a b f =
      ∑ i : Fin (r + 1),
        (MvPolynomial.X (variableIndex i a) *
          MvPolynomial.pderiv (variableIndex i b) f -
          MvPolynomial.X (variableIndex i b) *
            MvPolynomial.pderiv (variableIndex i a) f) := by
  change complexAmbientCoordinateDerivation (r := r) a b f -
      complexAmbientCoordinateDerivation (r := r) b a f = _
  rw [complexAmbientCoordinateDerivation_apply,
    complexAmbientCoordinateDerivation_apply, Finset.sum_sub_distrib]

theorem complexAmbientRotation_youngComplexPolynomialSpan_mem
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W)
    (a b : Fin n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ youngComplexPolynomialSpan lam W) :
    complexAmbientRotation (r := r) a b f ∈
      youngComplexPolynomialSpan lam W := by
  apply complexSpan_invariant
    (polynomialComplexification (r := r) (n := n))
    (fun ab : Fin n × Fin n =>
      (ambientRotation (r := r) ab.1 ab.2).toLinearMap)
    (fun ab : Fin n × Fin n =>
      (complexAmbientRotation (r := r) ab.1 ab.2).toLinearMap)
    (fun ab p => complexAmbientRotation_complexification ab.1 ab.2 p)
    (youngRealPolynomialImage lam W) ?_ (a, b) f hf
  rintro ⟨c, d⟩ p ⟨q, hq, hqp⟩
  subst p
  refine ⟨youngAmbientRotation lam c d q, hW (c, d) q hq, ?_⟩
  rfl

theorem ambientPositiveRoot_eq_complexRotations {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    ambientPositiveRoot h p q =
      complexAmbientRotation (r := r) (evenCoordinate h p) (evenCoordinate h q) +
        complexAmbientRotation (r := r) (oddCoordinate h p) (oddCoordinate h q) +
        Complex.I • complexAmbientRotation (r := r)
          (oddCoordinate h p) (evenCoordinate h q) +
        Complex.I • complexAmbientRotation (r := r)
          (oddCoordinate h q) (evenCoordinate h p) := by
  apply Derivation.ext
  intro f
  change ambientPositiveRoot h p q f =
    complexAmbientRotation (r := r) (evenCoordinate h p) (evenCoordinate h q) f +
      complexAmbientRotation (r := r) (oddCoordinate h p) (oddCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate h p) (evenCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate h q) (evenCoordinate h p) f
  simp only [ambientPositiveRoot_apply,
    complexAmbientRotation_apply, isotropicVariable,
    conjugateIsotropicVariable, Algebra.smul_def]
  simp_rw [Finset.mul_sum]
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [MvPolynomial.algebraMap_eq]
  have hI : (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
    rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  ring_nf
  rw [hI]
  ring

theorem ambientPositiveRoot_youngComplexPolynomialSpan_mem
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W)
    (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ youngComplexPolynomialSpan lam W) :
    ambientPositiveRoot h p q f ∈ youngComplexPolynomialSpan lam W := by
  rw [ambientPositiveRoot_eq_complexRotations]
  change
    complexAmbientRotation (r := r)
        (evenCoordinate h p) (evenCoordinate h q) f +
      complexAmbientRotation (r := r)
        (oddCoordinate h p) (oddCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate h p) (evenCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate h q) (evenCoordinate h p) f ∈
      youngComplexPolynomialSpan lam W
  exact (youngComplexPolynomialSpan lam W).add_mem
    ((youngComplexPolynomialSpan lam W).add_mem
      ((youngComplexPolynomialSpan lam W).add_mem
        (complexAmbientRotation_youngComplexPolynomialSpan_mem
          lam W hW _ _ f hf)
        (complexAmbientRotation_youngComplexPolynomialSpan_mem
          lam W hW _ _ f hf))
      ((youngComplexPolynomialSpan lam W).smul_mem Complex.I
        (complexAmbientRotation_youngComplexPolynomialSpan_mem
          lam W hW _ _ f hf)))
    ((youngComplexPolynomialSpan lam W).smul_mem Complex.I
      (complexAmbientRotation_youngComplexPolynomialSpan_mem
        lam W hW _ _ f hf))

theorem ambientSumPositiveRoot_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientSumPositiveRoot h p q f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h q)) f +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h q)) f) -
        isotropicVariable h a q *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)) := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1),
      (isotropicVariable h a p • antiholomorphicDerivative h a q -
        isotropicVariable h a q • antiholomorphicDerivative h a p))) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem ambientSumPositiveRoot_eq_complexRotations {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q =
      complexAmbientRotation (r := r) (evenCoordinate h p) (evenCoordinate h q) -
        complexAmbientRotation (r := r) (oddCoordinate h p) (oddCoordinate h q) +
        Complex.I • complexAmbientRotation (r := r)
          (evenCoordinate h p) (oddCoordinate h q) +
        Complex.I • complexAmbientRotation (r := r)
          (oddCoordinate h p) (evenCoordinate h q) := by
  apply Derivation.ext
  intro f
  change ambientSumPositiveRoot h p q f =
    complexAmbientRotation (r := r) (evenCoordinate h p) (evenCoordinate h q) f -
      complexAmbientRotation (r := r) (oddCoordinate h p) (oddCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (evenCoordinate h p) (oddCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate h p) (evenCoordinate h q) f
  simp only [ambientSumPositiveRoot_apply,
    complexAmbientRotation_apply, isotropicVariable, Algebra.smul_def]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [MvPolynomial.algebraMap_eq]
  have hI : (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
    rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  ring_nf
  rw [hI]
  ring

theorem ambientSumPositiveRoot_youngComplexPolynomialSpan_mem
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W)
    (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ youngComplexPolynomialSpan lam W) :
    ambientSumPositiveRoot h p q f ∈ youngComplexPolynomialSpan lam W := by
  rw [ambientSumPositiveRoot_eq_complexRotations]
  change
    complexAmbientRotation (r := r)
        (evenCoordinate h p) (evenCoordinate h q) f -
      complexAmbientRotation (r := r)
        (oddCoordinate h p) (oddCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (evenCoordinate h p) (oddCoordinate h q) f +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate h p) (evenCoordinate h q) f ∈
      youngComplexPolynomialSpan lam W
  exact (youngComplexPolynomialSpan lam W).add_mem
    ((youngComplexPolynomialSpan lam W).add_mem
      ((youngComplexPolynomialSpan lam W).sub_mem
        (complexAmbientRotation_youngComplexPolynomialSpan_mem
          lam W hW _ _ f hf)
        (complexAmbientRotation_youngComplexPolynomialSpan_mem
          lam W hW _ _ f hf))
      ((youngComplexPolynomialSpan lam W).smul_mem Complex.I
        (complexAmbientRotation_youngComplexPolynomialSpan_mem
          lam W hW _ _ f hf)))
    ((youngComplexPolynomialSpan lam W).smul_mem Complex.I
      (complexAmbientRotation_youngComplexPolynomialSpan_mem
        lam W hW _ _ f hf))

theorem ambientShortPositiveRoot_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) (t : Fin n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientShortPositiveRoot h p t f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p * MvPolynomial.pderiv (variableIndex a t) f -
          MvPolynomial.X (variableIndex a t) *
            (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)) := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1),
      (isotropicVariable h a p •
        (MvPolynomial.pderiv (variableIndex a t) :
          Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
            (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
        MvPolynomial.X (variableIndex a t) •
          antiholomorphicDerivative h a p))) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem ambientShortPositiveRoot_eq_complexRotations {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) (t : Fin n) :
    ambientShortPositiveRoot h p t =
      complexAmbientRotation (r := r) (evenCoordinate h p) t +
        Complex.I • complexAmbientRotation (r := r) (oddCoordinate h p) t := by
  apply Derivation.ext
  intro f
  change ambientShortPositiveRoot h p t f =
    complexAmbientRotation (r := r) (evenCoordinate h p) t f +
      Complex.I • complexAmbientRotation (r := r) (oddCoordinate h p) t f
  simp only [ambientShortPositiveRoot_apply,
    complexAmbientRotation_apply, isotropicVariable, Algebra.smul_def]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [MvPolynomial.algebraMap_eq]
  ring

theorem ambientShortPositiveRoot_youngComplexPolynomialSpan_mem
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W)
    (p : Fin (r + 1)) (t : Fin n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ youngComplexPolynomialSpan lam W) :
    ambientShortPositiveRoot h p t f ∈ youngComplexPolynomialSpan lam W := by
  rw [ambientShortPositiveRoot_eq_complexRotations]
  change
    complexAmbientRotation (r := r) (evenCoordinate h p) t f +
      Complex.I • complexAmbientRotation (r := r) (oddCoordinate h p) t f ∈
      youngComplexPolynomialSpan lam W
  exact (youngComplexPolynomialSpan lam W).add_mem
    (complexAmbientRotation_youngComplexPolynomialSpan_mem
      lam W hW _ _ f hf)
    ((youngComplexPolynomialSpan lam W).smul_mem Complex.I
      (complexAmbientRotation_youngComplexPolynomialSpan_mem
        lam W hW _ _ f hf))

theorem ambientCartan_youngComplexPolynomialSpan_mem
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W)
    (p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ youngComplexPolynomialSpan lam W) :
    ambientCartan h p f ∈ youngComplexPolynomialSpan lam W :=
  ambientPositiveRoot_youngComplexPolynomialSpan_mem
    h lam W hW p p f hf

end HigherYoungAmbientRootRotationDecomposition

end

namespace HigherYoungAmbientRootNilpotence

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

def weightedPolynomialFiltration {σ : Type*} (weight : σ → ℕ) (k : ℕ) :
    Submodule ℂ (MvPolynomial σ ℂ) :=
  MvPolynomial.restrictSupport ℂ
    {d : σ →₀ ℕ | Finsupp.weight weight d ≤ k}

theorem mem_weightedPolynomialFiltration {σ : Type*}
    (weight : σ → ℕ) (k : ℕ) (p : MvPolynomial σ ℂ) :
    p ∈ weightedPolynomialFiltration weight k ↔
      ∀ d : σ →₀ ℕ, p.coeff d ≠ 0 → Finsupp.weight weight d ≤ k := by
  change (∀ d ∈ p.support, d ∈ ({d : σ →₀ ℕ | Finsupp.weight weight d ≤ k} : Set (σ →₀ ℕ))) ↔ _
  simp [MvPolynomial.mem_support_iff]

theorem monomial_mem_weightedPolynomialFiltration {σ : Type*}
    (weight : σ → ℕ) (d : σ →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c ∈
      weightedPolynomialFiltration weight (Finsupp.weight weight d) := by
  classical
  rw [mem_weightedPolynomialFiltration]
  intro e he
  rw [MvPolynomial.coeff_monomial] at he
  split_ifs at he with hed
  · simpa [hed]
  · exact (he rfl).elim

def strictWeightedPolynomialFiltration {σ : Type*}
    (weight : σ → ℕ) (k : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  MvPolynomial.restrictSupport ℂ
    {d : σ →₀ ℕ | Finsupp.weight weight d + 1 ≤ k}

theorem mem_strictWeightedPolynomialFiltration {σ : Type*}
    (weight : σ → ℕ) (k : ℕ) (p : MvPolynomial σ ℂ) :
    p ∈ strictWeightedPolynomialFiltration weight k ↔
      ∀ d : σ →₀ ℕ, p.coeff d ≠ 0 →
        Finsupp.weight weight d + 1 ≤ k := by
  change (∀ d ∈ p.support,
    d ∈ ({d : σ →₀ ℕ | Finsupp.weight weight d + 1 ≤ k} :
      Set (σ →₀ ℕ))) ↔ _
  simp [MvPolynomial.mem_support_iff]

theorem strictWeightedPolynomialFiltration_mono {σ : Type*}
    (weight : σ → ℕ) {k l : ℕ} (h : k ≤ l) :
    strictWeightedPolynomialFiltration weight k ≤
      strictWeightedPolynomialFiltration weight l := by
  intro p hp
  rw [mem_strictWeightedPolynomialFiltration] at hp ⊢
  exact fun d hd => (hp d hd).trans h

theorem mul_mem_strictWeightedPolynomialFiltration {σ : Type*}
    (weight : σ → ℕ) {k l : ℕ} {p q : MvPolynomial σ ℂ}
    (hp : p ∈ weightedPolynomialFiltration weight k)
    (hq : q ∈ strictWeightedPolynomialFiltration weight l) :
    p * q ∈ strictWeightedPolynomialFiltration weight (k + l) := by
  classical
  rw [mem_weightedPolynomialFiltration] at hp
  rw [mem_strictWeightedPolynomialFiltration] at hq ⊢
  intro d hd
  have hs : d ∈ (p * q).support := MvPolynomial.mem_support_iff.mpr hd
  have hsum := MvPolynomial.support_mul p q hs
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hsum
  subst d
  rw [map_add]
  have hpa := hp a (MvPolynomial.mem_support_iff.mp ha)
  have hqb := hq b (MvPolynomial.mem_support_iff.mp hb)
  omega

theorem derivation_mem_strictWeightedPolynomialFiltration
    {σ : Type*} (weight : σ → ℕ)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ i : σ, ∀ e : σ →₀ ℕ,
      (D (MvPolynomial.X i)).coeff e ≠ 0 →
        Finsupp.weight weight e + 1 ≤ weight i)
    {k : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p ∈ weightedPolynomialFiltration weight k) :
    D p ∈ strictWeightedPolynomialFiltration weight k := by
  classical
  have hrepr : D = MvPolynomial.mkDerivation ℂ
      (fun i : σ => D (MvPolynomial.X i)) := by
    apply MvPolynomial.derivation_ext
    intro i
    simp
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [hrepr, MvPolynomial.mkDerivation_monomial]
  apply Submodule.smul_mem
  change (∑ i ∈ d.support,
    MvPolynomial.monomial (d - Finsupp.single i 1)
      (d i : ℂ) • D (MvPolynomial.X i)) ∈
      strictWeightedPolynomialFiltration weight k
  apply Submodule.sum_mem
  intro i hi
  have hi0 : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hweight := Finsupp.weight_sub_single_add (w := weight) hi0
  have hsource : Finsupp.weight weight d ≤ k :=
    (mem_weightedPolynomialFiltration weight k p).mp hp d
      (MvPolynomial.mem_support_iff.mp hd)
  have hgen : D (MvPolynomial.X i) ∈
      strictWeightedPolynomialFiltration weight (weight i) :=
    (mem_strictWeightedPolynomialFiltration weight (weight i) _).mpr
      (hD i)
  have hmono := monomial_mem_weightedPolynomialFiltration
    weight (d - Finsupp.single i 1) (d i : ℂ)
  have hproduct := mul_mem_strictWeightedPolynomialFiltration
    weight hmono hgen
  have hbound : Finsupp.weight weight
      (d - Finsupp.single i 1) + weight i ≤ k := by
    omega
  apply strictWeightedPolynomialFiltration_mono weight hbound hproduct

theorem derivation_eq_zero_of_mem_weightedPolynomialFiltration_zero
    {σ : Type*} (weight : σ → ℕ)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ i : σ, ∀ e : σ →₀ ℕ,
      (D (MvPolynomial.X i)).coeff e ≠ 0 →
        Finsupp.weight weight e + 1 ≤ weight i)
    {p : MvPolynomial σ ℂ}
    (hp : p ∈ weightedPolynomialFiltration weight 0) : D p = 0 := by
  have hstrict := derivation_mem_strictWeightedPolynomialFiltration
    weight D hD hp
  apply MvPolynomial.ext
  intro d
  by_contra hd
  have h := (mem_strictWeightedPolynomialFiltration
    weight 0 (D p)).mp hstrict d hd
  omega

theorem strictWeightedPolynomialFiltration_le_weighted_pred
    {σ : Type*} (weight : σ → ℕ) (k : ℕ) :
    strictWeightedPolynomialFiltration weight (k + 1) ≤
      weightedPolynomialFiltration weight k := by
  intro p hp
  rw [mem_strictWeightedPolynomialFiltration] at hp
  rw [mem_weightedPolynomialFiltration]
  intro d hd
  have h := hp d hd
  omega

theorem derivation_mem_weightedPolynomialFiltration_succ
    {σ : Type*} (weight : σ → ℕ)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ i : σ, ∀ e : σ →₀ ℕ,
      (D (MvPolynomial.X i)).coeff e ≠ 0 →
        Finsupp.weight weight e + 1 ≤ weight i)
    {k : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p ∈ weightedPolynomialFiltration weight (k + 1)) :
    D p ∈ weightedPolynomialFiltration weight k :=
  strictWeightedPolynomialFiltration_le_weighted_pred weight k
    (derivation_mem_strictWeightedPolynomialFiltration weight D hD hp)

theorem triangular_rootOperatorWord_eq_zero_of_length_gt
    {σ J : Type*} (weight : σ → ℕ)
    (D : J → Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ (j : J) (i : σ) (e : σ →₀ ℕ),
      ((D j) (MvPolynomial.X i)).coeff e ≠ 0 →
        Finsupp.weight weight e + 1 ≤ weight i)
    (word : List J) {k : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p ∈ weightedPolynomialFiltration weight k)
    (hlen : k < word.length) :
    rootOperatorWord (fun j => (D j).toLinearMap) word p = 0 := by
  induction word generalizing p k with
  | nil => simp at hlen
  | cons j word ih =>
      cases k with
      | zero =>
          have hz := derivation_eq_zero_of_mem_weightedPolynomialFiltration_zero
            weight (D j) (hD j) hp
          simp [rootOperatorWord_cons_apply, hz]
      | succ k =>
          change rootOperatorWord (fun j => (D j).toLinearMap) word
            (D j p) = 0
          apply ih
          · exact derivation_mem_weightedPolynomialFiltration_succ
              weight (D j) (hD j) hp
          · simp only [List.length_cons] at hlen
            omega

theorem finsupp_weight_le_degree_mul
    {σ : Type*} (weight : σ → ℕ) (bound : ℕ)
    (hweight : ∀ i : σ, weight i ≤ bound)
    (d : σ →₀ ℕ) :
    Finsupp.weight weight d ≤ d.degree * bound := by
  classical
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simpa [nsmul_eq_mul] using Nat.mul_le_mul_left (d i) (hweight i)

theorem homogeneous_mem_weightedPolynomialFiltration
    {σ : Type*} (weight : σ → ℕ) (bound m : ℕ)
    (hweight : ∀ i : σ, weight i ≤ bound)
    {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous m) :
    p ∈ weightedPolynomialFiltration weight (m * bound) := by
  rw [mem_weightedPolynomialFiltration]
  intro d hd
  have hdeg : d.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp hd
  simpa [hdeg] using finsupp_weight_le_degree_mul weight bound hweight d

theorem triangular_rootOperatorWord_eq_zero_of_isHomogeneous
    {σ J : Type*} (weight : σ → ℕ) (bound : ℕ)
    (hweight : ∀ i : σ, weight i ≤ bound)
    (D : J → Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ (j : J) (i : σ) (e : σ →₀ ℕ),
      ((D j) (MvPolynomial.X i)).coeff e ≠ 0 →
        Finsupp.weight weight e + 1 ≤ weight i)
    {m : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous m)
    (word : List J) (hlen : m * bound < word.length) :
    rootOperatorWord (fun j => (D j).toLinearMap) word p = 0 :=
  triangular_rootOperatorWord_eq_zero_of_length_gt weight D hD word
    (homogeneous_mem_weightedPolynomialFiltration weight bound m hweight hp) hlen

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

def ambientPairIndex {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a : Fin n) (ha : a.val < 2 * (r + 1)) : Fin (r + 1) :=
  ⟨a.val / 2, by omega⟩

@[simp] theorem ambientPairIndex_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) :
    ambientPairIndex h (evenCoordinate h a)
      (by have := a.isLt; simp [evenCoordinate]; omega) = a := by
  apply Fin.ext
  simp [ambientPairIndex, evenCoordinate]

@[simp] theorem ambientPairIndex_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) :
    ambientPairIndex h (oddCoordinate h a)
      (by have := a.isLt; simp [oddCoordinate]; omega) = a := by
  apply Fin.ext
  simp [ambientPairIndex, oddCoordinate]
  omega

def isotropicCoordinateGenerator {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (v : Fin ((r + 1) * n)) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  let a := ((finProdFinEquiv (m := r + 1) (n := n)).symm v).1
  let t := ((finProdFinEquiv (m := r + 1) (n := n)).symm v).2
  if ht : t.val < 2 * (r + 1) then
    if he : t.val % 2 = 0 then
      isotropicVariable h a (ambientPairIndex h t ht)
    else
      conjugateIsotropicVariable h a (ambientPairIndex h t ht)
  else MvPolynomial.X v

@[simp] theorem isotropicCoordinateGenerator_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    isotropicCoordinateGenerator h
      (variableIndex a (evenCoordinate h p)) =
      isotropicVariable h a p := by
  have hcut : (evenCoordinate h p).val < 2 * (r + 1) := by
    simp [evenCoordinate]
    have := p.isLt
    omega
  simp only [isotropicCoordinateGenerator, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [evenCoordinate_val, ambientPairIndex_even]

@[simp] theorem isotropicCoordinateGenerator_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    isotropicCoordinateGenerator h
      (variableIndex a (oddCoordinate h p)) =
      conjugateIsotropicVariable h a p := by
  have hcut : (oddCoordinate h p).val < 2 * (r + 1) := by
    simp [oddCoordinate]
    have := p.isLt
    omega
  simp only [isotropicCoordinateGenerator, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [oddCoordinate_val, ambientPairIndex_odd]

@[simp] theorem isotropicCoordinateGenerator_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    isotropicCoordinateGenerator h (variableIndex a t) =
      MvPolynomial.X (variableIndex a t) := by
  simp [isotropicCoordinateGenerator, variableIndex, not_lt_of_ge ht]

def inverseIsotropicCoordinateGenerator {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (v : Fin ((r + 1) * n)) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  let a := ((finProdFinEquiv (m := r + 1) (n := n)).symm v).1
  let t := ((finProdFinEquiv (m := r + 1) (n := n)).symm v).2
  if ht : t.val < 2 * (r + 1) then
    let p := ambientPairIndex h t ht
    if he : t.val % 2 = 0 then
      ((2 : ℂ)⁻¹) •
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)) +
          MvPolynomial.X (variableIndex a (oddCoordinate h p)))
    else
      (-(Complex.I / 2)) •
        MvPolynomial.X (variableIndex a (evenCoordinate h p)) +
      (Complex.I / 2) •
        MvPolynomial.X (variableIndex a (oddCoordinate h p))
  else MvPolynomial.X v

@[simp] theorem inverseIsotropicCoordinateGenerator_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    inverseIsotropicCoordinateGenerator h
      (variableIndex a (evenCoordinate h p)) =
      ((2 : ℂ)⁻¹) •
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)) +
          MvPolynomial.X (variableIndex a (oddCoordinate h p))) := by
  have hcut : (evenCoordinate h p).val < 2 * (r + 1) := by
    simp [evenCoordinate]
    have := p.isLt
    omega
  simp only [inverseIsotropicCoordinateGenerator, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [evenCoordinate_val, ambientPairIndex_even]

@[simp] theorem inverseIsotropicCoordinateGenerator_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    inverseIsotropicCoordinateGenerator h
      (variableIndex a (oddCoordinate h p)) =
      (-(Complex.I / 2)) •
        MvPolynomial.X (variableIndex a (evenCoordinate h p)) +
      (Complex.I / 2) •
        MvPolynomial.X (variableIndex a (oddCoordinate h p)) := by
  have hcut : (oddCoordinate h p).val < 2 * (r + 1) := by
    simp [oddCoordinate]
    have := p.isLt
    omega
  simp only [inverseIsotropicCoordinateGenerator, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [oddCoordinate_val, ambientPairIndex_odd]

@[simp] theorem inverseIsotropicCoordinateGenerator_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    inverseIsotropicCoordinateGenerator h (variableIndex a t) =
      MvPolynomial.X (variableIndex a t) := by
  simp [inverseIsotropicCoordinateGenerator, variableIndex,
    not_lt_of_ge ht]

def isotropicCoordinateHom {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.aeval (isotropicCoordinateGenerator h)

def inverseIsotropicCoordinateHom {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.aeval (inverseIsotropicCoordinateGenerator h)

@[simp] theorem isotropicCoordinateHom_X {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (v : Fin ((r + 1) * n)) :
    isotropicCoordinateHom h (MvPolynomial.X v) =
      isotropicCoordinateGenerator h v := by
  simp [isotropicCoordinateHom]

@[simp] theorem inverseIsotropicCoordinateHom_X {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (v : Fin ((r + 1) * n)) :
    inverseIsotropicCoordinateHom h (MvPolynomial.X v) =
      inverseIsotropicCoordinateGenerator h v := by
  simp [inverseIsotropicCoordinateHom]

lemma isotropic_inverse_even_identity
    {V : Type*} [AddCommGroup V] [Module ℂ V] (x y : V) :
    ((2 : ℂ)⁻¹) • ((x + Complex.I • y) + (x - Complex.I • y)) = x := by
  module

lemma isotropic_inverse_odd_identity
    {V : Type*} [AddCommGroup V] [Module ℂ V] (x y : V) :
    (-(Complex.I / 2)) • (x + Complex.I • y) +
      (Complex.I / 2) • (x - Complex.I • y) = y := by
  rw [smul_add, smul_sub, smul_smul, smul_smul]
  have hI : (-(Complex.I / 2)) * Complex.I = (2 : ℂ)⁻¹ := by
    rw [neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]
    norm_num
  have hI2 : (Complex.I / 2) * Complex.I = -((2 : ℂ)⁻¹) := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I]
    norm_num
  rw [hI, hI2]
  module

lemma isotropic_forward_even_identity
    {V : Type*} [AddCommGroup V] [Module ℂ V] (x y : V) :
    ((2 : ℂ)⁻¹) • (x + y) +
      Complex.I • ((-(Complex.I / 2)) • x + (Complex.I / 2) • y) = x := by
  rw [smul_add, smul_add, smul_smul, smul_smul]
  have hI : Complex.I * (-(Complex.I / 2)) = (2 : ℂ)⁻¹ := by
    calc
      Complex.I * (-(Complex.I / 2)) = -(Complex.I * Complex.I) / 2 := by ring
      _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; norm_num
  have hI2 : Complex.I * (Complex.I / 2) = -((2 : ℂ)⁻¹) := by
    calc
      Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = -((2 : ℂ)⁻¹) := by rw [Complex.I_mul_I]; norm_num
  rw [hI, hI2]
  module

lemma isotropic_forward_odd_identity
    {V : Type*} [AddCommGroup V] [Module ℂ V] (x y : V) :
    ((2 : ℂ)⁻¹) • (x + y) -
      Complex.I • ((-(Complex.I / 2)) • x + (Complex.I / 2) • y) = y := by
  rw [smul_add, smul_add, smul_smul, smul_smul]
  have hI : Complex.I * (-(Complex.I / 2)) = (2 : ℂ)⁻¹ := by
    calc
      Complex.I * (-(Complex.I / 2)) = -(Complex.I * Complex.I) / 2 := by ring
      _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; norm_num
  have hI2 : Complex.I * (Complex.I / 2) = -((2 : ℂ)⁻¹) := by
    calc
      Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = -((2 : ℂ)⁻¹) := by rw [Complex.I_mul_I]; norm_num
  rw [hI, hI2]
  module

theorem isotropicCoordinateHom_comp_inverse {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    (isotropicCoordinateHom h).comp
      (inverseIsotropicCoordinateHom h) =
        AlgHom.id ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro v
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  simp only [AlgHom.comp_apply, AlgHom.id_apply,
    inverseIsotropicCoordinateHom_X]
  change isotropicCoordinateHom h
      (inverseIsotropicCoordinateGenerator h (variableIndex a t)) =
      MvPolynomial.X (variableIndex a t)
  by_cases ht : t.val < 2 * (r + 1)
  · let p := ambientPairIndex h t ht
    by_cases he : t.val % 2 = 0
    · have hpair : evenCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      rw [← hpair, inverseIsotropicCoordinateGenerator_even]
      simp only [map_smul, map_add, isotropicCoordinateHom_X,
        isotropicCoordinateGenerator_even, isotropicCoordinateGenerator_odd]
      simpa [isotropicVariable, conjugateIsotropicVariable,
        MvPolynomial.C_mul'] using
        (isotropic_inverse_even_identity
          (V := MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial.X (variableIndex a (evenCoordinate h p)))
          (MvPolynomial.X (variableIndex a (oddCoordinate h p))))
    · have hpair : oddCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      rw [← hpair, inverseIsotropicCoordinateGenerator_odd]
      simp only [map_add, map_smul, isotropicCoordinateHom_X,
        isotropicCoordinateGenerator_even, isotropicCoordinateGenerator_odd]
      simpa [isotropicVariable, conjugateIsotropicVariable,
        MvPolynomial.C_mul'] using
        (isotropic_inverse_odd_identity
          (V := MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial.X (variableIndex a (evenCoordinate h p)))
          (MvPolynomial.X (variableIndex a (oddCoordinate h p))))
  · have htge : 2 * (r + 1) ≤ t.val := Nat.le_of_not_gt ht
    rw [inverseIsotropicCoordinateGenerator_unused h a t htge,
      isotropicCoordinateHom_X,
      isotropicCoordinateGenerator_unused h a t htge]

theorem inverseIsotropicCoordinateHom_comp {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    (inverseIsotropicCoordinateHom h).comp
      (isotropicCoordinateHom h) =
        AlgHom.id ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro v
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  simp only [AlgHom.comp_apply, AlgHom.id_apply,
    isotropicCoordinateHom_X]
  change inverseIsotropicCoordinateHom h
      (isotropicCoordinateGenerator h (variableIndex a t)) =
      MvPolynomial.X (variableIndex a t)
  by_cases ht : t.val < 2 * (r + 1)
  · let p := ambientPairIndex h t ht
    by_cases he : t.val % 2 = 0
    · have hpair : evenCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      rw [← hpair, isotropicCoordinateGenerator_even]
      simp only [isotropicVariable, MvPolynomial.C_mul', map_add,
        map_smul, inverseIsotropicCoordinateHom_X,
        inverseIsotropicCoordinateGenerator_even,
        inverseIsotropicCoordinateGenerator_odd]
      exact isotropic_forward_even_identity
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)))
        (MvPolynomial.X (variableIndex a (oddCoordinate h p)))
    · have hpair : oddCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      rw [← hpair, isotropicCoordinateGenerator_odd]
      simp only [conjugateIsotropicVariable, MvPolynomial.C_mul', map_sub,
        map_smul, inverseIsotropicCoordinateHom_X,
        inverseIsotropicCoordinateGenerator_even,
        inverseIsotropicCoordinateGenerator_odd]
      exact isotropic_forward_odd_identity
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)))
        (MvPolynomial.X (variableIndex a (oddCoordinate h p)))
  · have htge : 2 * (r + 1) ≤ t.val := Nat.le_of_not_gt ht
    rw [isotropicCoordinateGenerator_unused h a t htge,
      inverseIsotropicCoordinateHom_X,
      inverseIsotropicCoordinateGenerator_unused h a t htge]

def isotropicCoordinateEquiv {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ ≃ₐ[ℂ]
      MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  AlgEquiv.ofAlgHom (isotropicCoordinateHom h)
    (inverseIsotropicCoordinateHom h)
    (isotropicCoordinateHom_comp_inverse h)
    (inverseIsotropicCoordinateHom_comp h)

@[simp] theorem isotropicCoordinateEquiv_X {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (v : Fin ((r + 1) * n)) :
    isotropicCoordinateEquiv h (MvPolynomial.X v) =
      isotropicCoordinateGenerator h v :=
  isotropicCoordinateHom_X h v

@[simp] theorem isotropicCoordinateEquiv_X_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    isotropicCoordinateEquiv h
      (MvPolynomial.X (variableIndex a (evenCoordinate h p))) =
      isotropicVariable h a p := by
  simp

@[simp] theorem isotropicCoordinateEquiv_X_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    isotropicCoordinateEquiv h
      (MvPolynomial.X (variableIndex a (oddCoordinate h p))) =
      conjugateIsotropicVariable h a p := by
  simp

@[simp] theorem isotropicCoordinateEquiv_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    isotropicCoordinateEquiv h (MvPolynomial.X (variableIndex a t)) =
      MvPolynomial.X (variableIndex a t) := by
  simp [isotropicCoordinateGenerator_unused h a t ht]

end

end HigherYoungAmbientRootNilpotence

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HigherYoungAmbientPositiveRootGeneratorAction

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition

theorem holomorphicDerivative_conjugateIsotropicVariable
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (conjugateIsotropicVariable h i j) -
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (conjugateIsotropicVariable h i j) = 0 := by
  rw [pderiv_even_conjugateIsotropicVariable,
    pderiv_odd_conjugateIsotropicVariable]
  split_ifs with hp
  · simp [← map_mul, Complex.I_mul_I]
  · simp

theorem antiholomorphicDerivative_conjugateIsotropicVariable
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    antiholomorphicDerivative h a p
        (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then 2 else 0 := by
  change MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
      (conjugateIsotropicVariable h i j) +
    MvPolynomial.C Complex.I *
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (conjugateIsotropicVariable h i j) = _
  rw [pderiv_even_conjugateIsotropicVariable,
    pderiv_odd_conjugateIsotropicVariable]
  split_ifs with hp
  · simp [← map_mul, Complex.I_mul_I]
    norm_num
  · simp

theorem ambientPositiveRoot_conjugateIsotropicVariable
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q i j : Fin (r + 1)) :
    ambientPositiveRoot h p q (conjugateIsotropicVariable h i j) =
      if p = j then (-2 : ℂ) • conjugateIsotropicVariable h i q else 0 := by
  classical
  rw [ambientPositiveRoot_apply]
  have hfirst (a : Fin (r + 1)) :
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h q))
          (conjugateIsotropicVariable h i j) -
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h q))
            (conjugateIsotropicVariable h i j) = 0 :=
    holomorphicDerivative_conjugateIsotropicVariable h a q i j
  have hsecond (a : Fin (r + 1)) :
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
          (conjugateIsotropicVariable h i j) +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
            (conjugateIsotropicVariable h i j) =
        if a = i ∧ p = j then 2 else 0 :=
    antiholomorphicDerivative_conjugateIsotropicVariable h a p i j
  simp_rw [hfirst, hsecond]
  by_cases hp : p = j
  · subst j
    simp [Algebra.smul_def]
    rw [map_ofNat (MvPolynomial.C :
      ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
    ring
  · simp [hp]

theorem ambientSumPositiveRoot_conjugateIsotropicVariable
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q i j : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (conjugateIsotropicVariable h i j) =
      (if q = j then (2 : ℂ) • isotropicVariable h i p else 0) -
        (if p = j then (2 : ℂ) • isotropicVariable h i q else 0) := by
  classical
  rw [ambientSumPositiveRoot_apply]
  have hterm (a k : Fin (r + 1)) :
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h k))
          (conjugateIsotropicVariable h i j) +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h k))
            (conjugateIsotropicVariable h i j) =
        if a = i ∧ k = j then 2 else 0 :=
    antiholomorphicDerivative_conjugateIsotropicVariable h a k i j
  simp_rw [hterm]
  by_cases hp : p = j <;> by_cases hq : q = j <;>
    simp [hp, hq, Algebra.smul_def]
  all_goals
    rw [map_ofNat (MvPolynomial.C :
      ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
    ring

end HigherYoungAmbientPositiveRootGeneratorAction

namespace HigherYoungAmbientPositiveRootUnusedGeneratorAction

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAmbientPositiveRootGeneratorAction

theorem pderiv_even_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
      (MvPolynomial.X (variableIndex i t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
  have he : evenCoordinate h p ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [evenCoordinate_val] at hv
    have hp := p.isLt
    omega
  simp [MvPolynomial.pderiv_X, Pi.single_apply,
    DeterminantVectors.variableIndex_eq_iff, he]

theorem pderiv_odd_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
      (MvPolynomial.X (variableIndex i t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
  have ho : oddCoordinate h p ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [oddCoordinate_val] at hv
    have hp := p.isLt
    omega
  simp [MvPolynomial.pderiv_X, Pi.single_apply,
    DeterminantVectors.variableIndex_eq_iff, ho]

theorem pderiv_unused_conjugateIsotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a i j : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a t)
      (conjugateIsotropicVariable h i j) = 0 := by
  have he : evenCoordinate h j ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [evenCoordinate_val] at hv
    have hj := j.isLt
    omega
  have ho : oddCoordinate h j ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [oddCoordinate_val] at hv
    have hj := j.isLt
    omega
  simp [conjugateIsotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    Ne.symm he, Ne.symm ho]

theorem ambientPositiveRoot_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p q i : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientPositiveRoot h p q
      (MvPolynomial.X (variableIndex i t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
  rw [ambientPositiveRoot_apply]
  simp_rw [pderiv_even_X_unused h _ _ i t ht,
    pderiv_odd_X_unused h _ _ i t ht]
  simp

theorem ambientSumPositiveRoot_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p q i : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientSumPositiveRoot h p q
      (MvPolynomial.X (variableIndex i t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
  rw [ambientSumPositiveRoot_apply]
  simp_rw [pderiv_even_X_unused h _ _ i t ht,
    pderiv_odd_X_unused h _ _ i t ht]
  simp

theorem ambientShortPositiveRoot_conjugateIsotropicVariable
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p i j : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t
      (conjugateIsotropicVariable h i j) =
      if p = j then (-2 : ℂ) •
        (MvPolynomial.X (variableIndex i t) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ)
      else 0 := by
  classical
  rw [ambientShortPositiveRoot_apply]
  have hplus (a : Fin (r + 1)) :
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
          (conjugateIsotropicVariable h i j) +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
            (conjugateIsotropicVariable h i j) =
        if a = i ∧ p = j then 2 else 0 :=
    antiholomorphicDerivative_conjugateIsotropicVariable h a p i j
  simp_rw [pderiv_unused_conjugateIsotropicVariable h _ i j t ht,
    hplus]
  by_cases hp : p = j
  · subst j
    simp [Algebra.smul_def]
    rw [map_ofNat (MvPolynomial.C :
      ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
    ring
  · simp [hp]

theorem ambientShortPositiveRoot_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p i : Fin (r + 1)) (t u : Fin n)
    (ht : 2 * (r + 1) ≤ t.val)
    (hu : 2 * (r + 1) ≤ u.val) :
    ambientShortPositiveRoot h p t
      (MvPolynomial.X (variableIndex i u) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      if t = u then isotropicVariable h i p else 0 := by
  classical
  rw [ambientShortPositiveRoot_apply]
  simp_rw [pderiv_even_X_unused h _ p i u hu,
    pderiv_odd_X_unused h _ p i u hu]
  have hderiv (a : Fin (r + 1)) :
      MvPolynomial.pderiv (variableIndex a t)
        (MvPolynomial.X (variableIndex i u) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) =
        if a = i ∧ t = u then 1 else 0 := by
    simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff, eq_comm]
  simp_rw [hderiv]
  by_cases htu : t = u <;> simp [htu]

end HigherYoungAmbientPositiveRootUnusedGeneratorAction

namespace HigherYoungIsotropicCoordinateHomogeneity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence

theorem inverseIsotropicCoordinateGenerator_isHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (v : Fin ((r + 1) * n)) :
    (inverseIsotropicCoordinateGenerator h v).IsHomogeneous 1 := by
  have hsmul (c : ℂ)
      (p : MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (hp : p.IsHomogeneous 1) : (c • p).IsHomogeneous 1 := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact hp.C_mul c
  unfold inverseIsotropicCoordinateGenerator
  dsimp only
  split_ifs
  · exact hsmul _ _
      ((MvPolynomial.isHomogeneous_X _ _).add
        (MvPolynomial.isHomogeneous_X _ _))
  · exact (hsmul _ _ (MvPolynomial.isHomogeneous_X _ _)).add
      (hsmul _ _ (MvPolynomial.isHomogeneous_X _ _))
  · exact MvPolynomial.isHomogeneous_X _ _

theorem isotropicCoordinateEquiv_symm_isHomogeneous
    {r n m : ℕ} (h : 2 * (r + 1) ≤ n)
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hp : p.IsHomogeneous m) :
    ((isotropicCoordinateEquiv h).symm p).IsHomogeneous m := by
  change
    (MvPolynomial.aeval (inverseIsotropicCoordinateGenerator h) p).IsHomogeneous m
  simpa using hp.aeval (inverseIsotropicCoordinateGenerator h)
    (inverseIsotropicCoordinateGenerator_isHomogeneous h)

#print axioms isotropicCoordinateEquiv_symm_isHomogeneous

end HigherYoungIsotropicCoordinateHomogeneity

end

end Spherical

end MetricCodes

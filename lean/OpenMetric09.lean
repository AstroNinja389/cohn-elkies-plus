/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 62331–66195.
-/
import OpenMetric08
import Mathlib.RingTheory.Derivation.Lie

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungMixedGapAxisProbability

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherChannel

theorem normalizedChannelIsometry_adjoint_apply
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (c : ℝ) (hc : 0 < c)
    (h : ∀ p q : E, ⟪A p, A q⟫_ℝ = c * ⟪p, q⟫_ℝ)
    (y : F) :
    (SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
      A c hc h).adjoint y =
        (Real.sqrt c)⁻¹ • A.adjoint y := by
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right]
  change ⟪(Real.sqrt c)⁻¹ • A x, y⟫_ℝ =
    ⟪x, (Real.sqrt c)⁻¹ • A.adjoint y⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right,
    LinearMap.adjoint_inner_right]

end HigherYoungMixedGapAxisProbability

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace MixedSignature

def ambientCoordinateDerivation {r n : ℕ} (a b : Fin n) :
    Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n) :=
  ∑ i : Fin (r + 1),
    (MvPolynomial.X (variableIndex i a) : PolynomialSpace r n) •
      (MvPolynomial.pderiv (variableIndex i b) :
        Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n))

@[simp] theorem ambientCoordinateDerivation_apply {r n : ℕ}
    (a b : Fin n) (p : PolynomialSpace r n) :
    ambientCoordinateDerivation (r := r) a b p =
      ∑ i : Fin (r + 1),
        MvPolynomial.X (variableIndex i a) *
          MvPolynomial.pderiv (variableIndex i b) p := by
  change
    (Derivation.coeFnAddMonoidHom
      (∑ i : Fin (r + 1),
        (MvPolynomial.X (variableIndex i a) : PolynomialSpace r n) •
          (MvPolynomial.pderiv (variableIndex i b) :
            Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n)))) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

@[simp] theorem ambientCoordinateDerivation_X {r n : ℕ}
    (a b c : Fin n) (i : Fin (r + 1)) :
    ambientCoordinateDerivation (r := r) a b
      (MvPolynomial.X (variableIndex i c)) =
        if b = c then MvPolynomial.X (variableIndex i a) else 0 := by
  classical
  rw [ambientCoordinateDerivation_apply]
  by_cases h : b = c
  · subst c
    simp [MvPolynomial.pderiv_X, Pi.single_apply]
  · have h' : c ≠ b := Ne.symm h
    simp [MvPolynomial.pderiv_X, h, h']

def ambientRotation {r n : ℕ} (a b : Fin n) :
    Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n) :=
  ambientCoordinateDerivation (r := r) a b -
    ambientCoordinateDerivation (r := r) b a

@[simp] theorem ambientRotation_apply {r n : ℕ}
    (a b : Fin n) (p : PolynomialSpace r n) :
    ambientRotation (r := r) a b p =
      ambientCoordinateDerivation (r := r) a b p -
        ambientCoordinateDerivation (r := r) b a p := rfl

def rowPolarizationDerivation {r n : ℕ} (i j : Fin (r + 1)) :
    Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n) :=
  ∑ a : Fin n,
    (MvPolynomial.X (variableIndex i a) : PolynomialSpace r n) •
      (MvPolynomial.pderiv (variableIndex j a) :
        Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n))

@[simp] theorem rowPolarizationDerivation_apply {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowPolarizationDerivation i j p = polarization r n i j p := by
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin n,
        (MvPolynomial.X (variableIndex i a) : PolynomialSpace r n) •
          (MvPolynomial.pderiv (variableIndex j a) :
            Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n)))) p = _
  rw [map_sum, Finset.sum_apply, polarization_apply]
  rfl

@[simp] theorem rowPolarizationDerivation_X {r n : ℕ}
    (i j k : Fin (r + 1)) (a : Fin n) :
    rowPolarizationDerivation i j
      (MvPolynomial.X (variableIndex k a)) =
        if j = k then MvPolynomial.X (variableIndex i a) else 0 := by
  rw [rowPolarizationDerivation_apply]
  exact polarization_X_euler i j k a

theorem ambientCoordinateDerivation_rowPolarization_commutator {r n : ℕ}
    (a b : Fin n) (i j : Fin (r + 1)) :
    ⁅ambientCoordinateDerivation (r := r) a b,
        rowPolarizationDerivation (n := n) i j⁆ = 0 := by
  classical
  apply MvPolynomial.derivation_ext
  have hcoordinate (k : Fin (r + 1)) (c : Fin n) :
      ⁅ambientCoordinateDerivation (r := r) a b,
          rowPolarizationDerivation (n := n) i j⁆
            (MvPolynomial.X (variableIndex k c)) =
        (0 : Derivation ℝ (PolynomialSpace r n) (PolynomialSpace r n))
          (MvPolynomial.X (variableIndex k c)) := by
    simp only [Derivation.commutator_apply,
      rowPolarizationDerivation_X, ambientCoordinateDerivation_X,
      Derivation.zero_apply]
    split_ifs <;>
      simp_all only [rowPolarizationDerivation_X,
        ambientCoordinateDerivation_X, map_zero, sub_self,
        ite_true, ite_false]
  intro x
  let k := ((finProdFinEquiv (m := r + 1) (n := n)).symm x).1
  let c := ((finProdFinEquiv (m := r + 1) (n := n)).symm x).2
  have hx : variableIndex k c = x := by
    exact (finProdFinEquiv (m := r + 1) (n := n)).apply_symm_apply x
  simpa only [hx] using hcoordinate k c

theorem ambientCoordinateDerivation_polarization_comm {r n : ℕ}
    (a b : Fin n) (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    ambientCoordinateDerivation (r := r) a b
        (polarization r n i j p) =
      polarization r n i j
        (ambientCoordinateDerivation (r := r) a b p) := by
  have h := congrArg (fun D : Derivation ℝ (PolynomialSpace r n)
      (PolynomialSpace r n) => D p)
    (ambientCoordinateDerivation_rowPolarization_commutator a b i j)
  have hcomm :
      ambientCoordinateDerivation (r := r) a b
          (rowPolarizationDerivation (n := n) i j p) =
        rowPolarizationDerivation (n := n) i j
          (ambientCoordinateDerivation (r := r) a b p) := by
    apply sub_eq_zero.mp
    simpa only [Derivation.commutator_apply,
      Derivation.zero_apply] using h
  simpa only [rowPolarizationDerivation_apply] using hcomm

theorem ambientRotation_polarization_comm {r n : ℕ}
    (a b : Fin n) (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    ambientRotation (r := r) a b (polarization r n i j p) =
      polarization r n i j (ambientRotation (r := r) a b p) := by
  simp only [ambientRotation_apply, map_sub,
    ambientCoordinateDerivation_polarization_comm]

theorem ambientRotation_rowEuler_comm {r n : ℕ}
    (a b : Fin n) (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    ambientRotation (r := r) a b (rowEuler r n i p) =
      rowEuler r n i (ambientRotation (r := r) a b p) := by
  simpa [← polarization_self] using
    ambientRotation_polarization_comm a b i i p

theorem traceOperator_ambientCoordinateDerivation {r n : ℕ}
    (i j : Fin (r + 1)) (a b : Fin n) (p : PolynomialSpace r n) :
    traceOperator r n i j
        (ambientCoordinateDerivation (r := r) a b p) =
      ambientCoordinateDerivation (r := r) a b
          (traceOperator r n i j p) +
        MvPolynomial.pderiv (variableIndex j a)
          (MvPolynomial.pderiv (variableIndex i b) p) +
        MvPolynomial.pderiv (variableIndex i a)
          (MvPolynomial.pderiv (variableIndex j b) p) := by
  classical
  rw [ambientCoordinateDerivation_apply, map_sum]
  simp_rw [MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity.traceOperator_X_mul_coordinate,
    traceOperator_pderiv_comm]
  rw [ambientCoordinateDerivation_apply]
  simp [Finset.sum_add_distrib]

theorem ambientRotation_traceOperator_comm {r n : ℕ}
    (a b : Fin n) (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator r n i j (ambientRotation (r := r) a b p) =
      ambientRotation (r := r) a b (traceOperator r n i j p) := by
  rw [ambientRotation_apply, map_sub,
    traceOperator_ambientCoordinateDerivation,
    traceOperator_ambientCoordinateDerivation,
    ambientRotation_apply]
  have hfirst := SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex j a) (variableIndex i b) p
  have hsecond := SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex i a) (variableIndex j b) p
  rw [hfirst, hsecond]
  abel

theorem ambientRotation_mem_harmonicYoungSubmodule {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (a b : Fin n)
    {p : PolynomialSpace r n} (hp : p ∈ harmonicYoungSubmodule lam) :
    ambientRotation (r := r) a b p ∈ harmonicYoungSubmodule lam := by
  have hp' := (mem_harmonicYoungSubmodule lam p).mp hp
  have hweight : ∀ i : Fin (r + 1),
      rowEuler r n i (ambientRotation (r := r) a b p) =
        (lam i : ℝ) • ambientRotation (r := r) a b p := by
    intro i
    rw [← ambientRotation_rowEuler_comm, hp'.2.1 i,
      Derivation.map_smul]
  have hmulti : ambientRotation (r := r) a b p ∈
      youngMultihomogeneousSubmodule n lam :=
    (mem_youngMultihomogeneousSubmodule_iff_rowEuler lam _).mpr hweight
  apply (mem_harmonicYoungSubmodule lam _).mpr
  refine ⟨youngMultihomogeneous_isHomogeneous lam ⟨_, hmulti⟩,
    hweight, ?_, ?_⟩
  · intro i j
    rw [ambientRotation_traceOperator_comm, hp'.2.2.1 i j, map_zero]
  · intro i j hij
    rw [← ambientRotation_polarization_comm, hp'.2.2.2 i j hij,
      map_zero]

def youngAmbientRotation {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam where
  toFun p := ⟨ambientRotation (r := r) a b p,
    ambientRotation_mem_harmonicYoungSubmodule lam a b p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact Derivation.map_add (ambientRotation (r := r) a b)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact Derivation.map_smul (ambientRotation (r := r) a b) c
      (p : PolynomialSpace r n)

@[simp] theorem youngAmbientRotation_apply_coe {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (a b : Fin n)
    (p : HarmonicYoungSpace (n := n) lam) :
    ((youngAmbientRotation lam a b p : HarmonicYoungSpace lam) :
      PolynomialSpace r n) = ambientRotation (r := r) a b p := rfl

theorem ambientCoordinateDerivation_polynomialInner {r n : ℕ}
    (a b : Fin n) (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (ambientCoordinateDerivation (r := r) a b p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (ambientCoordinateDerivation (r := r) b a q) := by
  classical
  rw [ambientCoordinateDerivation_apply,
    ambientCoordinateDerivation_apply,
    SpherePacking.Fischer.polynomialInner_sum_left,
    SpherePacking.Fischer.polynomialInner_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  calc
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.X (variableIndex i a) *
          MvPolynomial.pderiv (variableIndex i b) p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i b) p)
        (MvPolynomial.pderiv (variableIndex i a) q) :=
      SpherePacking.Fischer.polynomialInner_X_mul ((r + 1) * n)
        (variableIndex i a)
          (MvPolynomial.pderiv (variableIndex i b) p) q
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i a) q)
        (MvPolynomial.pderiv (variableIndex i b) p) :=
      SpherePacking.Fischer.polynomialInner_comm ((r + 1) * n) _ _
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.X (variableIndex i b) *
          MvPolynomial.pderiv (variableIndex i a) q) p :=
      (SpherePacking.Fischer.polynomialInner_X_mul ((r + 1) * n)
        (variableIndex i b)
          (MvPolynomial.pderiv (variableIndex i a) q) p).symm
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (MvPolynomial.X (variableIndex i b) *
          MvPolynomial.pderiv (variableIndex i a) q) :=
      SpherePacking.Fischer.polynomialInner_comm ((r + 1) * n) _ _

theorem youngAmbientRotation_inner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (a b : Fin n)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngAmbientRotation lam a b p, q⟫_ℝ =
      -⟪p, youngAmbientRotation lam a b q⟫_ℝ := by
  rw [young_inner_eq_polynomialInner,
    young_inner_eq_polynomialInner,
    youngAmbientRotation_apply_coe,
    youngAmbientRotation_apply_coe,
    ambientRotation_apply, ambientRotation_apply,
    SpherePacking.fischer_polynomialInner_sub_left]
  rw [ambientCoordinateDerivation_polynomialInner,
    ambientCoordinateDerivation_polynomialInner]
  have hright :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p : PolynomialSpace r n)
          (ambientCoordinateDerivation (r := r) a b q -
            ambientCoordinateDerivation (r := r) b a q) =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (ambientCoordinateDerivation (r := r) a b q) -
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (ambientCoordinateDerivation (r := r) b a q) := by
    rw [SpherePacking.Fischer.polynomialInner_comm _
      (p : PolynomialSpace r n),
      SpherePacking.fischer_polynomialInner_sub_left]
    rw [SpherePacking.Fischer.polynomialInner_comm _
      (ambientCoordinateDerivation (r := r) a b q),
      SpherePacking.Fischer.polynomialInner_comm _
      (ambientCoordinateDerivation (r := r) b a q)]
  rw [hright]
  ring

theorem youngAmbientRotation_adjoint {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (youngAmbientRotation lam a b).adjoint =
      -(youngAmbientRotation lam a b) := by
  apply LinearMap.ext
  intro p
  apply ext_inner_right ℝ
  intro q
  calc
    ⟪(youngAmbientRotation lam a b).adjoint p, q⟫_ℝ =
        ⟪p, youngAmbientRotation lam a b q⟫_ℝ :=
      LinearMap.adjoint_inner_left (youngAmbientRotation lam a b) q p
    _ = -⟪youngAmbientRotation lam a b p, q⟫_ℝ := by
      linarith [youngAmbientRotation_inner lam a b p q]
    _ = ⟪-(youngAmbientRotation lam a b) p, q⟫_ℝ := by
      exact (inner_neg_left (youngAmbientRotation lam a b p) q).symm

end MixedSignature

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

theorem youngClebschLower_adjoint_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschLower mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q) =
      projectedCoordinateRaise lam mu hdeg row v q := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : (∑ j : Fin n, v j • b j) = v := by
    simpa [b] using b.sum_repr v
  calc
    (youngClebschLower mu lam hdeg row).adjoint (v ⊗ₜ[ℝ] q) =
        (youngClebschLower mu lam hdeg row).adjoint
          ((∑ j : Fin n, v j • b j) ⊗ₜ[ℝ] q) := by rw [hv]
    _ = ∑ j : Fin n,
        v j • (youngClebschLower mu lam hdeg row).adjoint
          (b j ⊗ₜ[ℝ] q) := by
      rw [TensorProduct.sum_tmul, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← TensorProduct.smul_tmul', map_smul]
    _ = ∑ j : Fin n,
        v j • projectedCoordinateRaise lam mu hdeg row (b j) q := by
      apply Finset.sum_congr rfl
      intro j _
      rw [youngClebschLower_adjoint_basis_tmul]
    _ = projectedCoordinateRaiseAxis lam mu hdeg row q
          (∑ j : Fin n, v j • b j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    _ = projectedCoordinateRaise lam mu hdeg row v q := by rw [hv]; rfl

namespace ClebschRotation

open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature

def euclideanAmbientRotation {n : ℕ} (a b : Fin n) :
    SpherePacking.Euclidean n →ₗ[ℝ] SpherePacking.Euclidean n where
  toFun v :=
    v b • EuclideanSpace.basisFun (Fin n) ℝ a -
      v a • EuclideanSpace.basisFun (Fin n) ℝ b
  map_add' v w := by
    simp [add_smul]
    module
  map_smul' c v := by
    simp [mul_smul]
    module

@[simp] theorem euclideanAmbientRotation_apply {n : ℕ}
    (a b : Fin n) (v : SpherePacking.Euclidean n) :
    euclideanAmbientRotation a b v =
      v b • EuclideanSpace.basisFun (Fin n) ℝ a -
        v a • EuclideanSpace.basisFun (Fin n) ℝ b := rfl

theorem euclideanAmbientRotation_inner {n : ℕ}
    (a b : Fin n) (v w : SpherePacking.Euclidean n) :
    ⟪euclideanAmbientRotation a b v, w⟫_ℝ =
      -⟪v, euclideanAmbientRotation a b w⟫_ℝ := by
  simp [euclideanAmbientRotation_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  ring

theorem euclideanAmbientRotation_adjoint {n : ℕ}
    (a b : Fin n) :
    (euclideanAmbientRotation a b).adjoint =
      -(euclideanAmbientRotation a b) := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  calc
    ⟪(euclideanAmbientRotation a b).adjoint v, w⟫_ℝ =
        ⟪v, euclideanAmbientRotation a b w⟫_ℝ :=
      LinearMap.adjoint_inner_left (euclideanAmbientRotation a b) w v
    _ = -⟪euclideanAmbientRotation a b v, w⟫_ℝ := by
      linarith [euclideanAmbientRotation_inner a b v w]
    _ = ⟪-(euclideanAmbientRotation a b) v, w⟫_ℝ := by
      exact (inner_neg_left (euclideanAmbientRotation a b v) w).symm

theorem ambientRotation_polynomialInner {r n : ℕ}
    (a b : Fin n) (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (ambientRotation (r := r) a b p) q =
      -SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (ambientRotation (r := r) a b q) := by
  rw [ambientRotation_apply, ambientRotation_apply,
    SpherePacking.fischer_polynomialInner_sub_left]
  rw [ambientCoordinateDerivation_polynomialInner,
    ambientCoordinateDerivation_polynomialInner,
    MetricCodes.Spherical.AssociatedOverlap.polynomialInner_sub_right]
  ring

theorem ambientRotation_rowAxisPolynomial {r n : ℕ}
    (a b : Fin n) (row : Fin (r + 1))
    (v : SpherePacking.Euclidean n) :
    ambientRotation (r := r) a b (rowAxisPolynomial row v) =
      rowAxisPolynomial row (euclideanAmbientRotation a b v) := by
  classical
  have hterm (c d k : Fin n) :
      ambientCoordinateDerivation (r := r) c d
          (MvPolynomial.C (v k) *
            MvPolynomial.X (variableIndex row k)) =
        MvPolynomial.C (v k) *
          (if d = k then MvPolynomial.X (variableIndex row c) else 0) := by
    rw [Derivation.leibniz, ambientCoordinateDerivation_X]
    simp [Algebra.smul_def]
  have haxis (k : Fin n) :
      rowAxisPolynomial row (EuclideanSpace.basisFun (Fin n) ℝ k) =
        MvPolynomial.X (variableIndex row k) := by
    simp [rowAxisPolynomial_eq_sum, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
  have hsub (x y : SpherePacking.Euclidean n) :
      rowAxisPolynomial row (x - y) =
        rowAxisPolynomial row x - rowAxisPolynomial row y := by
    simp [rowAxisPolynomial_eq_sum, PiLp.sub_apply, map_sub,
      sub_mul, Finset.sum_sub_distrib]
  rw [ambientRotation_apply, rowAxisPolynomial_eq_sum, map_sum, map_sum]
  simp_rw [hterm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [euclideanAmbientRotation_apply, hsub,
    rowAxisPolynomial_smul, rowAxisPolynomial_smul,
    haxis, haxis]
  simp [Algebra.smul_def]

def tensorAmbientRotation {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (a b : Fin n) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) mu) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) :=
  TensorProduct.map (euclideanAmbientRotation a b) LinearMap.id +
    TensorProduct.map LinearMap.id (youngAmbientRotation mu a b)

@[simp] theorem tensorAmbientRotation_tmul {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (a b : Fin n)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) mu) :
    tensorAmbientRotation mu a b (v ⊗ₜ[ℝ] p) =
      (euclideanAmbientRotation a b v) ⊗ₜ[ℝ] p +
        v ⊗ₜ[ℝ] (youngAmbientRotation mu a b p) := by
  simp [tensorAmbientRotation, TensorProduct.map_tmul]

theorem tensorAmbientRotation_adjoint {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (a b : Fin n) :
    (tensorAmbientRotation mu a b).adjoint =
      -(tensorAmbientRotation mu a b) := by
  simp only [tensorAmbientRotation, map_add,
    TensorProduct.adjoint_map, LinearMap.adjoint_id,
    euclideanAmbientRotation_adjoint, youngAmbientRotation_adjoint]
  change
    (-(euclideanAmbientRotation a b)).rTensor
        (HarmonicYoungSpace (n := n) mu) +
      (-(youngAmbientRotation mu a b)).lTensor
        (SpherePacking.Euclidean n) =
      -((euclideanAmbientRotation a b).rTensor
          (HarmonicYoungSpace (n := n) mu) +
        (youngAmbientRotation mu a b).lTensor
          (SpherePacking.Euclidean n))
  rw [LinearMap.rTensor_neg, LinearMap.lTensor_neg]
  module

theorem projectedCoordinateRaise_rotation {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (a b : Fin n)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    youngAmbientRotation mu a b
        (projectedCoordinateRaise mu lam hdeg row v p) =
      projectedCoordinateRaise mu lam hdeg row
          (euclideanAmbientRotation a b v) p +
        projectedCoordinateRaise mu lam hdeg row v
          (youngAmbientRotation lam a b p) := by
  apply ext_inner_right ℝ
  intro q
  calc
    ⟪youngAmbientRotation mu a b
        (projectedCoordinateRaise mu lam hdeg row v p), q⟫_ℝ =
      -⟪projectedCoordinateRaise mu lam hdeg row v p,
        youngAmbientRotation mu a b q⟫_ℝ :=
      youngAmbientRotation_inner mu a b _ q
    _ = -SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (rowAxisPolynomial row v * (p : PolynomialSpace r n))
        (ambientRotation (r := r) a b (q : PolynomialSpace r n)) := by
      unfold projectedCoordinateRaise
      change
        -⟪youngHomogeneousProjection mu
            (rowAxisHomogeneous mu lam hdeg row v p),
          youngAmbientRotation mu a b q⟫_ℝ = _
      rw [youngHomogeneousProjection_inner]
      rfl
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (ambientRotation (r := r) a b
          (rowAxisPolynomial row v * (p : PolynomialSpace r n)))
        (q : PolynomialSpace r n) := by
      rw [ambientRotation_polynomialInner]
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (rowAxisPolynomial row (euclideanAmbientRotation a b v) *
            (p : PolynomialSpace r n) +
          rowAxisPolynomial row v *
            (youngAmbientRotation lam a b p : PolynomialSpace r n))
        (q : PolynomialSpace r n) := by
      congr 1
      rw [Derivation.leibniz, ambientRotation_rowAxisPolynomial]
      simp [Algebra.smul_def]
      ring
    _ = ⟪projectedCoordinateRaise mu lam hdeg row
          (euclideanAmbientRotation a b v) p +
        projectedCoordinateRaise mu lam hdeg row v
          (youngAmbientRotation lam a b p), q⟫_ℝ := by
      calc
        _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
              (rowAxisPolynomial row (euclideanAmbientRotation a b v) *
                (p : PolynomialSpace r n))
              (q : PolynomialSpace r n) +
            SpherePacking.Fischer.polynomialInner ((r + 1) * n)
              (rowAxisPolynomial row v *
                (youngAmbientRotation lam a b p : PolynomialSpace r n))
              (q : PolynomialSpace r n) :=
          SpherePacking.Fischer.polynomialInner_add_left _ _ _ _
        _ = ⟪projectedCoordinateRaise mu lam hdeg row
                (euclideanAmbientRotation a b v) p, q⟫_ℝ +
              ⟪projectedCoordinateRaise mu lam hdeg row v
                (youngAmbientRotation lam a b p), q⟫_ℝ := by
          congr 1
          · exact (youngHomogeneousProjection_inner mu
              (rowAxisHomogeneous mu lam hdeg row
                (euclideanAmbientRotation a b v) p) q).symm
          · exact (youngHomogeneousProjection_inner mu
              (rowAxisHomogeneous mu lam hdeg row v
                (youngAmbientRotation lam a b p)) q).symm
        _ = _ := (inner_add_left _ _ _).symm

theorem projectedCoordinateLower_rotation {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (a b : Fin n)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    youngAmbientRotation mu a b
        (projectedCoordinateLower mu lam hdeg row v p) =
      projectedCoordinateLower mu lam hdeg row
          (euclideanAmbientRotation a b v) p +
        projectedCoordinateLower mu lam hdeg row v
          (youngAmbientRotation lam a b p) := by
  have hpair (w : SpherePacking.Euclidean n)
      (x : HarmonicYoungSpace (n := n) lam)
      (z : HarmonicYoungSpace (n := n) mu) :
      ⟪projectedCoordinateLower mu lam hdeg row w x, z⟫_ℝ =
        ⟪x, projectedCoordinateRaise lam mu hdeg row w z⟫_ℝ := by
    calc
      ⟪projectedCoordinateLower mu lam hdeg row w x, z⟫_ℝ =
        ⟪z, projectedCoordinateLower mu lam hdeg row w x⟫_ℝ :=
        real_inner_comm _ _
      _ = ⟪projectedCoordinateRaise lam mu hdeg row w z, x⟫_ℝ :=
        (projectedCoordinateRaise_inner lam mu hdeg row w z x).symm
      _ = ⟪x, projectedCoordinateRaise lam mu hdeg row w z⟫_ℝ :=
        real_inner_comm _ _
  apply ext_inner_right ℝ
  intro q
  calc
    ⟪youngAmbientRotation mu a b
        (projectedCoordinateLower mu lam hdeg row v p), q⟫_ℝ =
      -⟪projectedCoordinateLower mu lam hdeg row v p,
        youngAmbientRotation mu a b q⟫_ℝ :=
      youngAmbientRotation_inner mu a b _ q
    _ = -⟪p, projectedCoordinateRaise lam mu hdeg row v
        (youngAmbientRotation mu a b q)⟫_ℝ := by
      rw [hpair]
    _ = ⟪youngAmbientRotation lam a b p,
          projectedCoordinateRaise lam mu hdeg row v q⟫_ℝ +
        ⟪p, projectedCoordinateRaise lam mu hdeg row
          (euclideanAmbientRotation a b v) q⟫_ℝ := by
      have hrotation :
          ⟪p, youngAmbientRotation lam a b
            (projectedCoordinateRaise lam mu hdeg row v q)⟫_ℝ =
            ⟪p, projectedCoordinateRaise lam mu hdeg row
              (euclideanAmbientRotation a b v) q⟫_ℝ +
            ⟪p, projectedCoordinateRaise lam mu hdeg row v
              (youngAmbientRotation mu a b q)⟫_ℝ := by
        calc
          _ = ⟪p,
              projectedCoordinateRaise lam mu hdeg row
                (euclideanAmbientRotation a b v) q +
              projectedCoordinateRaise lam mu hdeg row v
                (youngAmbientRotation mu a b q)⟫_ℝ := by
            rw [projectedCoordinateRaise_rotation]
          _ = _ := inner_add_right _ _ _
      have hskew := youngAmbientRotation_inner lam a b p
        (projectedCoordinateRaise lam mu hdeg row v q)
      linarith
    _ = ⟪projectedCoordinateLower mu lam hdeg row
          (euclideanAmbientRotation a b v) p +
        projectedCoordinateLower mu lam hdeg row v
          (youngAmbientRotation lam a b p), q⟫_ℝ := by
      calc
        _ = ⟪projectedCoordinateLower mu lam hdeg row v
              (youngAmbientRotation lam a b p), q⟫_ℝ +
            ⟪projectedCoordinateLower mu lam hdeg row
              (euclideanAmbientRotation a b v) p, q⟫_ℝ := by
          rw [hpair, hpair]
        _ = _ := by
          calc
            _ = ⟪projectedCoordinateLower mu lam hdeg row
                  (euclideanAmbientRotation a b v) p, q⟫_ℝ +
                ⟪projectedCoordinateLower mu lam hdeg row v
                  (youngAmbientRotation lam a b p), q⟫_ℝ := by
              ring
            _ = _ := (inner_add_left _ _ _).symm

theorem channel_rotation_intertwine_of_adjoint {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (T : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (a b : Fin n)
    (hT : ∀ (v : SpherePacking.Euclidean n)
        (q : HarmonicYoungSpace (n := n) mu),
      youngAmbientRotation lam a b (T.adjoint (v ⊗ₜ[ℝ] q)) =
        T.adjoint (tensorAmbientRotation mu a b (v ⊗ₜ[ℝ] q))) :
    T.comp (youngAmbientRotation lam a b) =
      (tensorAmbientRotation mu a b).comp T := by
  apply LinearMap.ext
  intro p
  apply TensorProduct.ext_iff_inner_right.mpr
  intro v q
  change
    ⟪T (youngAmbientRotation lam a b p), v ⊗ₜ[ℝ] q⟫_ℝ =
      ⟪tensorAmbientRotation mu a b (T p), v ⊗ₜ[ℝ] q⟫_ℝ
  calc
    ⟪T (youngAmbientRotation lam a b p), v ⊗ₜ[ℝ] q⟫_ℝ =
      ⟪youngAmbientRotation lam a b p,
        T.adjoint (v ⊗ₜ[ℝ] q)⟫_ℝ :=
      (LinearMap.adjoint_inner_right T
        (youngAmbientRotation lam a b p) (v ⊗ₜ[ℝ] q)).symm
    _ = -⟪p, youngAmbientRotation lam a b
      (T.adjoint (v ⊗ₜ[ℝ] q))⟫_ℝ :=
      youngAmbientRotation_inner lam a b p _
    _ = -⟪p, T.adjoint
      (tensorAmbientRotation mu a b (v ⊗ₜ[ℝ] q))⟫_ℝ := by
      rw [hT]
    _ = -⟪T p, tensorAmbientRotation mu a b
      (v ⊗ₜ[ℝ] q)⟫_ℝ := by
      exact congrArg Neg.neg
        (LinearMap.adjoint_inner_right T p
          (tensorAmbientRotation mu a b (v ⊗ₜ[ℝ] q)))
    _ = ⟪T p,
      (tensorAmbientRotation mu a b).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ := by
      rw [tensorAmbientRotation_adjoint]
      exact (inner_neg_right (T p)
        (tensorAmbientRotation mu a b (v ⊗ₜ[ℝ] q))).symm
    _ = ⟪tensorAmbientRotation mu a b (T p), v ⊗ₜ[ℝ] q⟫_ℝ :=
      LinearMap.adjoint_inner_right (tensorAmbientRotation mu a b)
        (T p) (v ⊗ₜ[ℝ] q)

theorem youngClebschRaise_rotation_intertwine {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (a b : Fin n) :
    (youngClebschRaise mu lam hdeg row).comp
        (youngAmbientRotation lam a b) =
      (tensorAmbientRotation mu a b).comp
        (youngClebschRaise mu lam hdeg row) := by
  apply channel_rotation_intertwine_of_adjoint mu lam _ a b
  intro v q
  rw [youngClebschRaise_adjoint_tmul,
    tensorAmbientRotation_tmul, map_add,
    youngClebschRaise_adjoint_tmul,
    youngClebschRaise_adjoint_tmul]
  exact projectedCoordinateLower_rotation lam mu hdeg row a b v q

theorem youngClebschLower_rotation_intertwine {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (a b : Fin n) :
    (youngClebschLower mu lam hdeg row).comp
        (youngAmbientRotation lam a b) =
      (tensorAmbientRotation mu a b).comp
        (youngClebschLower mu lam hdeg row) := by
  apply channel_rotation_intertwine_of_adjoint mu lam _ a b
  intro v q
  rw [youngClebschLower_adjoint_tmul,
    tensorAmbientRotation_tmul, map_add,
    youngClebschLower_adjoint_tmul,
    youngClebschLower_adjoint_tmul]
  exact projectedCoordinateRaise_rotation lam mu hdeg row a b v q

end ClebschRotation

namespace TwoRowAxisChannelCoherence

open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankClebschBranchCoherence
open MetricCodes.Spherical.HigherYoungMixedGapAxisProbability
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres

def phaseNegatedChannel
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗᵢ[ℝ] F) : E →ₗᵢ[ℝ] F :=
  A.comp (LinearIsometryEquiv.neg ℝ).toLinearIsometry

@[simp] theorem phaseNegatedChannel_apply
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗᵢ[ℝ] F) (x : E) :
    phaseNegatedChannel A x = -A x := by
  change A (-x) = -A x
  exact A.map_neg x

@[simp] theorem phaseNegatedChannel_toLinearMap
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗᵢ[ℝ] F) :
    (phaseNegatedChannel A).toLinearMap = (-1 : ℝ) • A.toLinearMap := by
  apply LinearMap.ext
  intro x
  simp [phaseNegatedChannel_apply]

@[simp] theorem phaseNegatedChannel_adjoint_apply
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗᵢ[ℝ] F) (y : F) :
    (phaseNegatedChannel A).adjoint y = -A.adjoint y := by
  apply ext_inner_left ℝ
  intro x
  calc
    ⟪x, (phaseNegatedChannel A).adjoint y⟫_ℝ =
        ⟪phaseNegatedChannel A x, y⟫_ℝ :=
      LinearMap.adjoint_inner_right
        (phaseNegatedChannel A).toLinearMap x y
    _ = -⟪A x, y⟫_ℝ := by simp
    _ = -⟪x, A.adjoint y⟫_ℝ := by
      rw [LinearMap.adjoint_inner_right A.toLinearMap]
      rfl
    _ = ⟪x, -A.adjoint y⟫_ℝ := by simp

end TwoRowAxisChannelCoherence

end

namespace MixedSignature

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def youngAmbientCasimir {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam :=
  (2 : ℝ)⁻¹ •
    ∑ a : Fin n, ∑ b : Fin n,
      -((youngAmbientRotation lam a b).comp
        (youngAmbientRotation lam a b))

def ambientCasimirPolynomial {r n : ℕ} (p : PolynomialSpace r n) :
    PolynomialSpace r n :=
  (2 : ℝ)⁻¹ •
    ∑ a : Fin n, ∑ b : Fin n,
      -(ambientRotation (r := r) a b
        (ambientRotation (r := r) a b p))

@[simp] theorem youngAmbientCasimir_apply_coe {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    ((youngAmbientCasimir lam p : HarmonicYoungSpace lam) :
      PolynomialSpace r n) = ambientCasimirPolynomial
        (p : PolynomialSpace r n) := by
  simp only [youngAmbientCasimir, ambientCasimirPolynomial,
    LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.neg_apply, LinearMap.comp_apply,
    Submodule.coe_smul, Submodule.coe_sum, Submodule.coe_neg,
    youngAmbientRotation_apply_coe]

theorem ambientCasimirPolynomial_eq_coordinateDerivations {r n : ℕ}
    (p : PolynomialSpace r n) :
    ambientCasimirPolynomial p =
      (∑ a : Fin n, ∑ b : Fin n,
        ambientCoordinateDerivation (r := r) a b
          (ambientCoordinateDerivation (r := r) b a p)) -
      (∑ a : Fin n, ∑ b : Fin n,
        ambientCoordinateDerivation (r := r) a b
          (ambientCoordinateDerivation (r := r) a b p)) := by
  classical
  have hsame :
      (∑ a : Fin n, ∑ b : Fin n,
        ambientCoordinateDerivation (r := r) b a
          (ambientCoordinateDerivation (r := r) b a p)) =
      ∑ a : Fin n, ∑ b : Fin n,
        ambientCoordinateDerivation (r := r) a b
          (ambientCoordinateDerivation (r := r) a b p) := by
    rw [Finset.sum_comm]
  have hcross :
      (∑ a : Fin n, ∑ b : Fin n,
        ambientCoordinateDerivation (r := r) b a
          (ambientCoordinateDerivation (r := r) a b p)) =
      ∑ a : Fin n, ∑ b : Fin n,
        ambientCoordinateDerivation (r := r) a b
          (ambientCoordinateDerivation (r := r) b a p) := by
    rw [Finset.sum_comm]
  unfold ambientCasimirPolynomial
  simp only [ambientRotation_apply, Derivation.map_sub, neg_sub]
  simp_rw [Finset.sum_sub_distrib]
  rw [hsame, hcross]
  module

theorem ambientCoordinateDerivation_comp_apply_diagonal
    {r n : ℕ} (a b c d : Fin n) (p : PolynomialSpace r n) :
    ambientCoordinateDerivation (r := r) a b
        (ambientCoordinateDerivation (r := r) c d p) =
      (if b = c then ambientCoordinateDerivation (r := r) a d p else 0) +
        ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          MvPolynomial.X (variableIndex i a) *
            MvPolynomial.X (variableIndex j c) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.pderiv (variableIndex j d) p) := by
  classical
  rw [ambientCoordinateDerivation_apply c d, map_sum]
  simp_rw [Derivation.leibniz, ambientCoordinateDerivation_X,
    ambientCoordinateDerivation_apply]
  by_cases h : b = c
  · subst c
    simp only [ite_true, smul_eq_mul, Finset.sum_add_distrib]
    have hdelta :
        (∑ j : Fin (r + 1),
          MvPolynomial.pderiv (variableIndex j d) p *
            MvPolynomial.X (variableIndex j a)) =
          ∑ i : Fin (r + 1),
            MvPolynomial.X (variableIndex i a) *
              MvPolynomial.pderiv (variableIndex i d) p := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsecond :
        (∑ j : Fin (r + 1),
          MvPolynomial.X (variableIndex j b) *
            ∑ i : Fin (r + 1),
              MvPolynomial.X (variableIndex i a) *
                MvPolynomial.pderiv (variableIndex i b)
                  (MvPolynomial.pderiv (variableIndex j d) p)) =
        ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          MvPolynomial.X (variableIndex i a) *
            MvPolynomial.X (variableIndex j b) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.pderiv (variableIndex j d) p) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hdelta, hsecond]
    abel
  · simp only [h, ite_false, smul_eq_mul, mul_zero, add_zero,
      zero_add]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem ambientCoordinateDerivation_sum_same {r n : ℕ}
    (p : PolynomialSpace r n) :
    (∑ a : Fin n, ∑ b : Fin n,
      ambientCoordinateDerivation (r := r) a b
        (ambientCoordinateDerivation (r := r) a b p)) =
      (∑ i : Fin (r + 1), rowEuler r n i p) +
        ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          rowPairingPolynomial (n := n) i j *
            traceOperator r n i j p := by
  classical
  simp_rw [ambientCoordinateDerivation_comp_apply_diagonal]
  simp_rw [Finset.sum_add_distrib]
  have heuler :
      (∑ a : Fin n, ∑ b : Fin n,
        if b = a then ambientCoordinateDerivation (r := r) a b p
        else 0) =
        ∑ i : Fin (r + 1), rowEuler r n i p := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ambientCoordinateDerivation_apply, rowEuler_apply]
    rw [Finset.sum_comm]
  rw [heuler]
  congr 1
  calc
    (∑ a : Fin n, ∑ b : Fin n,
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        MvPolynomial.X (variableIndex i a) *
          MvPolynomial.X (variableIndex j a) *
            MvPolynomial.pderiv (variableIndex i b)
              (MvPolynomial.pderiv (variableIndex j b) p)) =
      ∑ a : Fin n, ∑ i : Fin (r + 1),
        ∑ b : Fin n, ∑ j : Fin (r + 1),
          MvPolynomial.X (variableIndex i a) *
            MvPolynomial.X (variableIndex j a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.pderiv (variableIndex j b) p) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (r + 1), ∑ a : Fin n,
        ∑ b : Fin n, ∑ j : Fin (r + 1),
          MvPolynomial.X (variableIndex i a) *
            MvPolynomial.X (variableIndex j a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.pderiv (variableIndex j b) p) := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (r + 1), ∑ a : Fin n,
        ∑ j : Fin (r + 1), ∑ b : Fin n,
          MvPolynomial.X (variableIndex i a) *
            MvPolynomial.X (variableIndex j a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.pderiv (variableIndex j b) p) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        ∑ a : Fin n, ∑ b : Fin n,
          MvPolynomial.X (variableIndex i a) *
            MvPolynomial.X (variableIndex j a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.pderiv (variableIndex j b) p) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        rowPairingPolynomial (n := n) i j *
          traceOperator r n i j p := by
      simp only [rowPairingPolynomial, traceOperator_apply,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

theorem polarization_cross_square_expand {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n i j (polarization r n j i p) =
      rowEuler r n i p +
        ∑ a : Fin n,
          MvPolynomial.X (variableIndex i a) *
            polarization r n j i
              (MvPolynomial.pderiv (variableIndex j a) p) := by
  rw [polarization_apply]
  simp_rw [pderiv_polarization_harmonicLift]
  simp only [ite_true, mul_add, Finset.sum_add_distrib]
  rw [← rowEuler_apply]

theorem ambientCoordinateCrossPair {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    (∑ a : Fin n, ∑ b : Fin n,
      MvPolynomial.X (variableIndex i a) *
        MvPolynomial.pderiv (variableIndex i b)
          (MvPolynomial.X (variableIndex j b) *
            MvPolynomial.pderiv (variableIndex j a) p)) =
      (if i = j then (n : ℝ) • rowEuler r n i p else 0) +
        polarization r n i j (polarization r n j i p) -
          rowEuler r n i p := by
  have hpol := polarization_cross_square_expand i j p
  have hrem :
      (∑ a : Fin n, ∑ b : Fin n,
        MvPolynomial.X (variableIndex i a) *
          (MvPolynomial.X (variableIndex j b) *
            MvPolynomial.pderiv (variableIndex i b)
              (MvPolynomial.pderiv (variableIndex j a) p))) =
        ∑ a : Fin n,
          MvPolynomial.X (variableIndex i a) *
            polarization r n j i
              (MvPolynomial.pderiv (variableIndex j a) p) := by
    simp only [polarization_apply, Finset.mul_sum]
  by_cases hij : i = j
  · subst j
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, variableIndex_eq_iff_harmonicLift,
      and_self, ↓reduceIte, one_mul, mul_add,
      Finset.sum_add_distrib, ite_true]
    have hfirst :
        (∑ a : Fin n, ∑ _b : Fin n,
          MvPolynomial.X (variableIndex i a) *
            MvPolynomial.pderiv (variableIndex i a) p) =
          (n : ℝ) • rowEuler r n i p := by
      rw [rowEuler_apply]
      simp [Nat.cast_smul_eq_nsmul, Finset.smul_sum]
    rw [hfirst, hrem, hpol]
    abel
  · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, variableIndex_eq_iff_harmonicLift,
      hij, Ne.symm hij, false_and, ↓reduceIte, zero_mul, zero_add,
      ite_false, zero_add]
    rw [hrem, hpol]
    abel

theorem ambientCoordinateDerivation_sum_swap_eq_rowPolarizations
    {r n : ℕ} (p : PolynomialSpace r n) :
    (∑ a : Fin n, ∑ b : Fin n,
      ambientCoordinateDerivation (r := r) a b
        (ambientCoordinateDerivation (r := r) b a p)) =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        ((if i = j then (n : ℝ) • rowEuler r n i p else 0) +
          polarization r n i j (polarization r n j i p) -
            rowEuler r n i p) := by
  calc
    (∑ a : Fin n, ∑ b : Fin n,
      ambientCoordinateDerivation (r := r) a b
        (ambientCoordinateDerivation (r := r) b a p)) =
        ∑ a : Fin n, ∑ b : Fin n,
          ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            MvPolynomial.X (variableIndex i a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.X (variableIndex j b) *
                  MvPolynomial.pderiv (variableIndex j a) p) := by
      simp only [ambientCoordinateDerivation_apply, map_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = ∑ a : Fin n, ∑ i : Fin (r + 1),
          ∑ b : Fin n, ∑ j : Fin (r + 1),
            MvPolynomial.X (variableIndex i a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.X (variableIndex j b) *
                  MvPolynomial.pderiv (variableIndex j a) p) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (r + 1), ∑ a : Fin n,
          ∑ b : Fin n, ∑ j : Fin (r + 1),
            MvPolynomial.X (variableIndex i a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.X (variableIndex j b) *
                  MvPolynomial.pderiv (variableIndex j a) p) := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (r + 1), ∑ a : Fin n,
          ∑ j : Fin (r + 1), ∑ b : Fin n,
            MvPolynomial.X (variableIndex i a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.X (variableIndex j b) *
                  MvPolynomial.pderiv (variableIndex j a) p) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          ∑ a : Fin n, ∑ b : Fin n,
            MvPolynomial.X (variableIndex i a) *
              MvPolynomial.pderiv (variableIndex i b)
                (MvPolynomial.X (variableIndex j b) *
                  MvPolynomial.pderiv (variableIndex j a) p) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [ambientCoordinateCrossPair]

theorem ambientCasimirPolynomial_eq_rowHowe {r n : ℕ}
    (p : PolynomialSpace r n) :
    ambientCasimirPolynomial p =
      (((n : ℝ) - (r : ℝ) - 2) •
        (∑ i : Fin (r + 1), rowEuler r n i p)) +
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        polarization r n i j (polarization r n j i p)) -
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        rowPairingPolynomial (n := n) i j *
          traceOperator r n i j p := by
  classical
  rw [ambientCasimirPolynomial_eq_coordinateDerivations,
    ambientCoordinateDerivation_sum_swap_eq_rowPolarizations,
    ambientCoordinateDerivation_sum_same]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdiagonal :
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        if i = j then (n : ℝ) • rowEuler r n i p else 0) =
      (n : ℝ) • (∑ i : Fin (r + 1), rowEuler r n i p) := by
    simp [Finset.smul_sum]
  have hrepeat :
      (∑ i : Fin (r + 1), ∑ _j : Fin (r + 1),
        rowEuler r n i p) =
      ((r + 1 : ℕ) : ℝ) •
        (∑ i : Fin (r + 1), rowEuler r n i p) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  rw [hdiagonal, hrepeat]
  push_cast
  module

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def IsYoungAmbientRotationIntertwiner {r n : ℕ}
    (lam mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu) : Prop :=
  ∀ a b : Fin n,
    A.comp (youngAmbientRotation lam a b) =
      (youngAmbientRotation mu a b).comp A

theorem youngAmbientRotationIntertwiner_square
    {r n : ℕ} (lam mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu)
    (hA : IsYoungAmbientRotationIntertwiner lam mu A)
    (a b : Fin n) :
    A.comp ((youngAmbientRotation lam a b).comp
      (youngAmbientRotation lam a b)) =
      ((youngAmbientRotation mu a b).comp
        (youngAmbientRotation mu a b)).comp A := by
  calc
    A.comp ((youngAmbientRotation lam a b).comp
        (youngAmbientRotation lam a b)) =
      (A.comp (youngAmbientRotation lam a b)).comp
        (youngAmbientRotation lam a b) := by
          rw [LinearMap.comp_assoc]
    _ = ((youngAmbientRotation mu a b).comp A).comp
        (youngAmbientRotation lam a b) := by rw [hA a b]
    _ = (youngAmbientRotation mu a b).comp
        (A.comp (youngAmbientRotation lam a b)) := by
          rw [LinearMap.comp_assoc]
    _ = (youngAmbientRotation mu a b).comp
        ((youngAmbientRotation mu a b).comp A) := by rw [hA a b]
    _ = ((youngAmbientRotation mu a b).comp
        (youngAmbientRotation mu a b)).comp A := by
          rw [LinearMap.comp_assoc]

theorem linearMap_eq_zero_of_distinct_scalar_intertwining
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] E) (C : F →ₗ[ℝ] F)
    (c d : ℝ) (hcomm : A.comp B = C.comp A)
    (hB : B = c • LinearMap.id)
    (hC : C = d • LinearMap.id)
    (hne : c ≠ d) : A = 0 := by
  ext v
  have h := LinearMap.congr_fun hcomm v
  rw [hB, hC] at h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul] at h
  have hscalar : (c - d) • A v = 0 := by
    rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp hscalar).resolve_left (sub_ne_zero.mpr hne)

end

end MixedSignature

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace CrossGram

theorem adjoint_intertwines_of_skew
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G]
    (A : E →ₗ[ℝ] G)
    (R : E →ₗ[ℝ] E) (S : G →ₗ[ℝ] G)
    (hR : R.adjoint = -R)
    (hS : S.adjoint = -S)
    (hA : A.comp R = S.comp A) :
    A.adjoint.comp S = R.comp A.adjoint := by
  have h := congrArg LinearMap.adjoint hA
  simp only [LinearMap.adjoint_comp, hR, hS] at h
  have h' : -(R.comp A.adjoint) = -(A.adjoint.comp S) := by
    simpa [LinearMap.neg_comp, LinearMap.comp_neg] using h
  exact neg_injective h'.symm

theorem crossGram_intertwines_of_skew
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G]
    (A : E →ₗ[ℝ] G) (B : F →ₗ[ℝ] G)
    (R : E →ₗ[ℝ] E) (T : F →ₗ[ℝ] F) (S : G →ₗ[ℝ] G)
    (hR : R.adjoint = -R)
    (hS : S.adjoint = -S)
    (hA : A.comp R = S.comp A)
    (hB : B.comp T = S.comp B) :
    (A.adjoint.comp B).comp T = R.comp (A.adjoint.comp B) := by
  calc
    (A.adjoint.comp B).comp T = A.adjoint.comp (B.comp T) := by
      rw [LinearMap.comp_assoc]
    _ = A.adjoint.comp (S.comp B) := by rw [hB]
    _ = (A.adjoint.comp S).comp B := by rw [LinearMap.comp_assoc]
    _ = (R.comp A.adjoint).comp B := by
      rw [adjoint_intertwines_of_skew A R S hR hS hA]
    _ = R.comp (A.adjoint.comp B) := by rw [LinearMap.comp_assoc]

theorem young_crossGram_rotation_intertwine
    {r n : ℕ}
    (lam nu mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (B : HarmonicYoungSpace (n := n) nu →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (S : (a b : Fin n) →
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (hS : ∀ a b, (S a b).adjoint = -(S a b))
    (hA : ∀ a b,
      A.comp (MixedSignature.youngAmbientRotation lam a b) =
        (S a b).comp A)
    (hB : ∀ a b,
      B.comp (MixedSignature.youngAmbientRotation nu a b) =
        (S a b).comp B)
    (a b : Fin n) :
    (A.adjoint.comp B).comp
        (MixedSignature.youngAmbientRotation nu a b) =
      (MixedSignature.youngAmbientRotation lam a b).comp
        (A.adjoint.comp B) :=
  crossGram_intertwines_of_skew A B
    (MixedSignature.youngAmbientRotation lam a b)
    (MixedSignature.youngAmbientRotation nu a b)
    (S a b)
    (MixedSignature.youngAmbientRotation_adjoint lam a b)
    (hS a b) (hA a b) (hB a b)

end CrossGram

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct
open MixedSignature

theorem boundaryYoungRotationIntertwiner_casimir
    {r n : ℕ} (lam mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu)
    (hA : IsYoungAmbientRotationIntertwiner lam mu A) :
    A.comp (youngAmbientCasimir (n := n) lam) =
      (youngAmbientCasimir (n := n) mu).comp A := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, youngAmbientCasimir,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.neg_apply,
    map_smul, map_sum, map_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  exact LinearMap.congr_fun
    (youngAmbientRotationIntertwiner_square lam mu A hA a b) p

theorem boundaryYoungRotationIntertwiner_eq_zero_of_distinctCasimir
    {r n : ℕ} (lam mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu)
    (hA : IsYoungAmbientRotationIntertwiner lam mu A)
    (c d : ℝ)
    (hcasimirLam : youngAmbientCasimir (n := n) lam = c • LinearMap.id)
    (hcasimirMu : youngAmbientCasimir (n := n) mu = d • LinearMap.id)
    (hdistinct : c ≠ d) : A = 0 :=
  linearMap_eq_zero_of_distinct_scalar_intertwining
    A (youngAmbientCasimir (n := n) lam)
    (youngAmbientCasimir (n := n) mu) c d
    (boundaryYoungRotationIntertwiner_casimir lam mu A hA)
    hcasimirLam hcasimirMu hdistinct

theorem boundaryYoungChannel_crossGram_eq_zero_of_distinctCasimir
    {r n : ℕ} (lam nu mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (B : HarmonicYoungSpace (n := n) nu →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (S : (a b : Fin n) →
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (hS : ∀ a b, (S a b).adjoint = -(S a b))
    (hA : ∀ a b,
      A.comp (youngAmbientRotation lam a b) = (S a b).comp A)
    (hB : ∀ a b,
      B.comp (youngAmbientRotation nu a b) = (S a b).comp B)
    (c d : ℝ)
    (hcasimirLam : youngAmbientCasimir (n := n) lam = c • LinearMap.id)
    (hcasimirNu : youngAmbientCasimir (n := n) nu = d • LinearMap.id)
    (hdistinct : c ≠ d) :
    A.adjoint.comp B = 0 := by
  apply boundaryYoungRotationIntertwiner_eq_zero_of_distinctCasimir
    nu lam (A.adjoint.comp B) ?_ d c
    hcasimirNu hcasimirLam (Ne.symm hdistinct)
  intro a b
  exact CrossGram.young_crossGram_rotation_intertwine
    lam nu mu A B S hS hA hB a b

theorem boundaryYoungChannel_smul_rotation_intertwine
    {r n : ℕ} (lam mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (S : (a b : Fin n) →
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (hA : ∀ a b,
      A.comp (youngAmbientRotation lam a b) = (S a b).comp A)
    (c : ℝ) (a b : Fin n) :
    (c • A).comp (youngAmbientRotation lam a b) =
      (S a b).comp (c • A) := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hA a b]

theorem boundaryNormalizedYoungClebschRaise_rotation_intertwine
    {r n : ℕ} (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschRaise mu lam hdeg row p,
        youngClebschRaise mu lam hdeg row q⟫_ℝ = c * ⟪p, q⟫_ℝ)
    (a b : Fin n) :
    (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap.comp
        (youngAmbientRotation lam a b) =
      (ClebschRotation.tensorAmbientRotation mu a b).comp
        (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap := by
  rw [normalizedYoungClebschRaise_toLinearMap]
  exact boundaryYoungChannel_smul_rotation_intertwine
    lam mu (youngClebschRaise mu lam hdeg row)
    (ClebschRotation.tensorAmbientRotation mu)
    (ClebschRotation.youngClebschRaise_rotation_intertwine mu lam hdeg row)
    (Real.sqrt c)⁻¹ a b

theorem boundaryNormalizedYoungClebschLower_rotation_intertwine
    {r n : ℕ} (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschLower mu lam hdeg row p,
        youngClebschLower mu lam hdeg row q⟫_ℝ = c * ⟪p, q⟫_ℝ)
    (a b : Fin n) :
    (normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap.comp
        (youngAmbientRotation lam a b) =
      (ClebschRotation.tensorAmbientRotation mu a b).comp
        (normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap := by
  rw [normalizedYoungClebschLower_toLinearMap]
  exact boundaryYoungChannel_smul_rotation_intertwine
    lam mu (youngClebschLower mu lam hdeg row)
    (ClebschRotation.tensorAmbientRotation mu)
    (ClebschRotation.youngClebschLower_rotation_intertwine mu lam hdeg row)
    (Real.sqrt c)⁻¹ a b

end

namespace MixedSignature

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching

def allRankCasimirEigenvalue {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℝ :=
  ∑ i : Fin (r + 1),
    (lam i : ℝ) * ((lam i : ℝ) + (n : ℝ) - 2 - 2 * (i.val : ℝ))

theorem polarization_opposite_on_harmonicYoung
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam)
    (i j : Fin (r + 1)) :
    polarization r n i j
        (polarization r n j i (p : PolynomialSpace r n)) =
      (if i = j then (lam i : ℝ) ^ 2
       else if i < j then (lam i : ℝ) - (lam j : ℝ)
       else 0) • (p : PolynomialSpace r n) := by
  have hp := (mem_harmonicYoungSubmodule lam
    (p : PolynomialSpace r n)).mp p.property
  rcases lt_trichotomy i j with hij | hij | hij
  · have hupp : polarization r n i j
        (p : PolynomialSpace r n) = 0 := hp.2.2.2 i j hij
    have hcomm := polarization_polarization_commutator
      i j j i (p : PolynomialSpace r n)
    simp only [ite_true, polarization_self, hupp, map_zero,
      zero_add, hp.2.1] at hcomm
    simp only [hij.ne, hij, ite_false, ite_true]
    rw [sub_smul]
    exact hcomm
  · subst j
    simp only [ite_true, polarization_self, hp.2.1,
      map_smul, smul_smul, pow_two]
  · have hupp : polarization r n j i
        (p : PolynomialSpace r n) = 0 := hp.2.2.2 j i hij
    simp [hij.ne', not_lt_of_gt hij, hupp]

theorem sum_upper_row_differences
    {r : ℕ} (f : Fin (r + 1) → ℝ) :
    (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
      if i < j then f i - f j else 0) =
      ∑ i : Fin (r + 1),
        ((r : ℝ) - 2 * (i.val : ℝ)) * f i := by
  classical
  have hsplit :
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        if i < j then f i - f j else 0) =
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        if i < j then f i else 0) -
      (∑ j : Fin (r + 1), ∑ i : Fin (r + 1),
        if i < j then f j else 0) := by
    calc
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        if i < j then f i - f j else 0) =
        (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          if i < j then f i else 0) -
        (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
          if i < j then f j else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by
        congr 1
        rw [Finset.sum_comm]
  rw [hsplit, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hgreater :
      (∑ j : Fin (r + 1), if i < j then f i else 0) =
        ((r - i.val : ℕ) : ℝ) * f i := by
    rw [← Finset.sum_filter]
    have hfilter :
        (Finset.univ.filter (fun j : Fin (r + 1) => i < j)) =
          Finset.Ioi i := by
      ext j
      simp
    rw [hfilter, Finset.sum_const, Fin.card_Ioi]
    simp [nsmul_eq_mul]
  have hless :
      (∑ j : Fin (r + 1), if j < i then f i else 0) =
        (i.val : ℝ) * f i := by
    rw [← Finset.sum_filter]
    have hfilter :
        (Finset.univ.filter (fun j : Fin (r + 1) => j < i)) =
          Finset.Iio i := by
      ext j
      simp
    rw [hfilter, Finset.sum_const, Fin.card_Iio]
    simp [nsmul_eq_mul]
  rw [hgreater, hless]
  have hi : i.val ≤ r := by omega
  rw [Nat.cast_sub hi]
  ring

theorem polarization_opposite_sum_on_harmonicYoung
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
      polarization r n i j
        (polarization r n j i (p : PolynomialSpace r n))) =
      (∑ i : Fin (r + 1),
        ((lam i : ℝ) ^ 2 +
          ((r : ℝ) - 2 * (i.val : ℝ)) * (lam i : ℝ))) •
        (p : PolynomialSpace r n) := by
  simp_rw [polarization_opposite_on_harmonicYoung lam p]
  simp_rw [← Finset.sum_smul]
  congr 1
  have hdiag :
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        if i = j then (lam i : ℝ) ^ 2
        else if i < j then (lam i : ℝ) - (lam j : ℝ)
        else 0) =
      (∑ i : Fin (r + 1), (lam i : ℝ) ^ 2) +
      (∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        if i < j then (lam i : ℝ) - (lam j : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hsplit :
        (∑ j : Fin (r + 1),
          if i = j then (lam i : ℝ) ^ 2
          else if i < j then (lam i : ℝ) - (lam j : ℝ)
          else 0) =
          (∑ j : Fin (r + 1),
            if i = j then (lam i : ℝ) ^ 2 else 0) +
          (∑ j : Fin (r + 1),
            if i < j then (lam i : ℝ) - (lam j : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases heq : i = j
      · simp [heq]
      · simp [heq]
    rw [hsplit]
    simp
  rw [hdiag, sum_upper_row_differences]
  rw [← Finset.sum_add_distrib]

theorem youngAmbientCasimir_allRank_eq_smul_id
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    youngAmbientCasimir (n := n) lam =
      allRankCasimirEigenvalue n lam • LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  simp only [youngAmbientCasimir_apply_coe,
    LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul]
  rw [ambientCasimirPolynomial_eq_rowHowe,
    polarization_opposite_sum_on_harmonicYoung lam p]
  have hp := (mem_harmonicYoungSubmodule lam
    (p : PolynomialSpace r n)).mp p.property
  simp_rw [hp.2.2.1, mul_zero]
  simp only [Finset.sum_const_zero, sub_zero]
  have heuler :
      (∑ i : Fin (r + 1), rowEuler r n i
        (p : PolynomialSpace r n)) =
        (∑ i : Fin (r + 1), (lam i : ℝ)) •
          (p : PolynomialSpace r n) := by
    simp_rw [hp.2.1, ← Finset.sum_smul]
  rw [heuler, smul_smul, ← add_smul]
  congr 1
  unfold allRankCasimirEigenvalue
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace TensorProduct
open MetricCodes.Spherical.HigherChannel

def adjacentCasimirEigenvalue {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℝ :=
  ∑ row : Fin (r + 1),
    (lam row : ℝ) *
      ((lam row : ℝ) + (n : ℝ) - 2 - 2 * (row.val : ℝ))

theorem adjacentCasimirEigenvalue_raiseWeight {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    adjacentCasimirEigenvalue n (raiseWeight lam row) =
      adjacentCasimirEigenvalue n lam +
        (2 * (lam row : ℝ) + (n : ℝ) - 1 - 2 * (row.val : ℝ)) := by
  classical
  unfold adjacentCasimirEigenvalue
  rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin (r + 1) =>
        ((raiseWeight lam row i : ℕ) : ℝ) *
          (((raiseWeight lam row i : ℕ) : ℝ) +
            (n : ℝ) - 2 - 2 * (i.val : ℝ)))
      (Finset.mem_univ row),
    ← Finset.add_sum_erase Finset.univ
      (fun i : Fin (r + 1) =>
        (lam i : ℝ) *
          ((lam i : ℝ) + (n : ℝ) - 2 - 2 * (i.val : ℝ)))
      (Finset.mem_univ row)]
  have hrest :
      (∑ i ∈ Finset.univ.erase row,
        ((raiseWeight lam row i : ℕ) : ℝ) *
          (((raiseWeight lam row i : ℕ) : ℝ) +
            (n : ℝ) - 2 - 2 * (i.val : ℝ))) =
      ∑ i ∈ Finset.univ.erase row,
        (lam i : ℝ) *
          ((lam i : ℝ) + (n : ℝ) - 2 - 2 * (i.val : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ row := (Finset.mem_erase.mp hi).1
    simp [raiseWeight, hne]
  rw [hrest]
  simp [raiseWeight]
  push_cast
  ring

def IsAllRankOneBoxNeighbor {r : ℕ}
    (target source : Fin (r + 1) → ℕ) : Prop :=
  ∃ row : Fin (r + 1),
    source = raiseWeight target row ∨ target = raiseWeight source row

theorem adjacentCasimirEigenvalue_raiseWeight_lt {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (hdominant : Antitone target)
    (i j : Fin (r + 1)) (hij : i < j) :
    adjacentCasimirEigenvalue n (raiseWeight target j) <
      adjacentCasimirEigenvalue n (raiseWeight target i) := by
  rw [adjacentCasimirEigenvalue_raiseWeight,
    adjacentCasimirEigenvalue_raiseWeight]
  have hrows : (target j : ℝ) ≤ target i := by
    exact_mod_cast hdominant (le_of_lt hij)
  have hindices : (i.val : ℝ) < j.val := by
    exact_mod_cast hij
  linarith

theorem adjacentCasimirEigenvalue_raiseWeight_ne {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (hdominant : Antitone target)
    (i j : Fin (r + 1)) (hij : i ≠ j) :
    adjacentCasimirEigenvalue n (raiseWeight target i) ≠
      adjacentCasimirEigenvalue n (raiseWeight target j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ne_of_gt
      (adjacentCasimirEigenvalue_raiseWeight_lt target hdominant i j hlt)
  · exact ne_of_lt
      (adjacentCasimirEigenvalue_raiseWeight_lt target hdominant j i hgt)

theorem raiseWeight_injective_fixed_row {r : ℕ}
    (row : Fin (r + 1)) :
    Function.Injective (fun lam : Fin (r + 1) → ℕ =>
      raiseWeight lam row) := by
  intro lam mu heq
  funext i
  have hi := congrFun heq i
  by_cases h : i = row
  · subst i
    simpa [raiseWeight] using Nat.add_right_cancel
      (show lam row + 1 = mu row + 1 by simpa [raiseWeight] using hi)
  · simpa [raiseWeight, h] using hi

theorem adjacentCasimirEigenvalue_lowerWeight_lt {r n : ℕ}
    (target source source' : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (i j : Fin (r + 1)) (hij : i < j)
    (hi : target = raiseWeight source i)
    (hj : target = raiseWeight source' j) :
    adjacentCasimirEigenvalue n source <
      adjacentCasimirEigenvalue n source' := by
  have hci := adjacentCasimirEigenvalue_raiseWeight n source i
  have hcj := adjacentCasimirEigenvalue_raiseWeight n source' j
  rw [← hi] at hci
  rw [← hj] at hcj
  have hti : target i = source i + 1 := by
    simpa [raiseWeight] using congrFun hi i
  have htj : target j = source' j + 1 := by
    simpa [raiseWeight] using congrFun hj j
  have htir : (target i : ℝ) = (source i : ℝ) + 1 := by
    exact_mod_cast hti
  have htjr : (target j : ℝ) = (source' j : ℝ) + 1 := by
    exact_mod_cast htj
  have hrows : (target j : ℝ) ≤ target i := by
    exact_mod_cast hdominant (le_of_lt hij)
  have hindices : (i.val : ℝ) < j.val := by
    exact_mod_cast hij
  linarith

theorem adjacentCasimirEigenvalue_lower_lt_raise {r n : ℕ}
    (hn : 2 * r + 2 ≤ n)
    (target source : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1))
    (hsource : target = raiseWeight source j) :
    adjacentCasimirEigenvalue n source <
      adjacentCasimirEigenvalue n (raiseWeight target i) := by
  have hsourceC := adjacentCasimirEigenvalue_raiseWeight n source j
  rw [← hsource] at hsourceC
  rw [adjacentCasimirEigenvalue_raiseWeight]
  have hnR : (2 * r + 2 : ℝ) ≤ n := by exact_mod_cast hn
  have hiR : (i.val : ℝ) ≤ r := by
    exact_mod_cast (show i.val ≤ r by omega)
  have hjR : (j.val : ℝ) ≤ r := by
    exact_mod_cast (show j.val ≤ r by omega)
  have ht : 0 ≤ (target i : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ (source j : ℝ) := Nat.cast_nonneg _
  linarith

theorem adjacentCasimirEigenvalue_ne_of_distinct_oneBox_neighbors
    {r n : ℕ} (hn : 2 * r + 2 ≤ n)
    (target source source' : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (hsource : IsAllRankOneBoxNeighbor target source)
    (hsource' : IsAllRankOneBoxNeighbor target source')
    (hne : source ≠ source') :
    adjacentCasimirEigenvalue n source ≠
      adjacentCasimirEigenvalue n source' := by
  rcases hsource with ⟨i, hi | hi⟩
  · rcases hsource' with ⟨j, hj | hj⟩
    · subst source
      subst source'
      have hij : i ≠ j := by
        intro h
        subst j
        exact hne rfl
      exact adjacentCasimirEigenvalue_raiseWeight_ne target hdominant i j hij
    · subst source
      exact ne_of_gt
        (adjacentCasimirEigenvalue_lower_lt_raise hn target source' i j hj)
  · rcases hsource' with ⟨j, hj | hj⟩
    · subst source'
      exact ne_of_lt
        (adjacentCasimirEigenvalue_lower_lt_raise hn target source j i hi)
    · have hij : i ≠ j := by
        intro h
        subst j
        exact hne (raiseWeight_injective_fixed_row i (hi.symm.trans hj))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ne_of_lt
          (adjacentCasimirEigenvalue_lowerWeight_lt
            target source source' hdominant i j hlt hi hj)
      · exact ne_of_gt
          (adjacentCasimirEigenvalue_lowerWeight_lt
            target source' source hdominant j i hgt hj hi)

theorem allRankYoungChannel_crossGram_eq_zero_of_oneBoxNeighbors
    {r n : ℕ} (hn : 2 * r + 2 ≤ n)
    (target source source' : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (hsource : IsAllRankOneBoxNeighbor target source)
    (hsource' : IsAllRankOneBoxNeighbor target source')
    (hne : source ≠ source')
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (B : HarmonicYoungSpace (n := n) source' →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation source' a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp B) :
    A.adjoint.comp B = 0 := by
  exact boundaryYoungChannel_crossGram_eq_zero_of_distinctCasimir
    source source' target A B
    (ClebschRotation.tensorAmbientRotation target)
    (ClebschRotation.tensorAmbientRotation_adjoint target)
    hA hB
    (allRankCasimirEigenvalue n source)
    (allRankCasimirEigenvalue n source')
    (youngAmbientCasimir_allRank_eq_smul_id source)
    (youngAmbientCasimir_allRank_eq_smul_id source')
    (by
      change adjacentCasimirEigenvalue n source ≠
        adjacentCasimirEigenvalue n source'
      exact adjacentCasimirEigenvalue_ne_of_distinct_oneBox_neighbors
        hn target source source' hdominant hsource hsource' hne)

end

end MixedSignature

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankBoxSignatureNeighbors

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherYoungActualGraphAssembly

theorem boxSignature_injective
    {r m n : ℕ} (a : Fin (r + 1) → ℝ) :
    Function.Injective (boxSignature (m := m) a n) := by
  intro v w hsignature
  apply (Fintype.equivFin
    (RectangularVertices.Vertex r m)).symm.injective
  funext i
  apply Fin.ext
  have hcoordinate := congrFun hsignature i
  change flooredCoordinates a n i +
      (((Fintype.equivFin
        (RectangularVertices.Vertex r m)).symm v) i).val =
    flooredCoordinates a n i +
      (((Fintype.equivFin
        (RectangularVertices.Vertex r m)).symm w) i).val at hcoordinate
  exact Nat.add_left_cancel hcoordinate

theorem boxSignature_ne_of_ne
    {r m n : ℕ} (a : Fin (r + 1) → ℝ)
    {source source' : BoxIndex r m} (hne : source ≠ source') :
    boxSignature (m := m) a n source ≠
      boxSignature (m := m) a n source' := by
  intro heq
  exact hne (boxSignature_injective a heq)

theorem boxProbability_positive_signature_oneBox
    {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (target source : BoxIndex r m)
    (hpositive : 0 < boxProbability (m := m) a b n target source) :
    ∃ row : Fin (r + 1),
      boxSignature (m := m) a n source =
          raiseWeight (boxSignature (m := m) a n target) row ∨
        boxSignature (m := m) a n target =
          raiseWeight (boxSignature (m := m) a n source) row := by
  let v : RectangularVertices.Vertex r m :=
    (Fintype.equivFin (RectangularVertices.Vertex r m)).symm target
  let w : RectangularVertices.Vertex r m :=
    (Fintype.equivFin (RectangularVertices.Vertex r m)).symm source
  have hadj : (HigherHierarchyTrueGridAdjacency.grid r m).Adj v w := by
    by_contra hnot
    have hzero := HigherHierarchyBoxChannels.probability_eq_zero_of_not_adjacent
      a b n v w hnot
    have hpositive' : 0 < HigherHierarchyBoxChannels.probability a b n v w :=
      hpositive
    rw [hzero] at hpositive'
    exact (lt_irrefl 0) hpositive'
  obtain ⟨row, hforward | hreverse⟩ := hadj
  · obtain ⟨hrow, hw⟩ := hforward
    refine ⟨row, Or.inl ?_⟩
    change RectangularVertices.signature a n w =
      raiseWeight (RectangularVertices.signature a n v) row
    rw [hw]
    change RectangularVertices.signature a n
      (RectangularVertices.nextVertex v row hrow) = _
    exact RectangularVertices.signature_nextVertex a n v row hrow
  · obtain ⟨hrow, hv⟩ := hreverse
    refine ⟨row, Or.inr ?_⟩
    change RectangularVertices.signature a n v =
      raiseWeight (RectangularVertices.signature a n w) row
    rw [hv]
    change RectangularVertices.signature a n
      (RectangularVertices.nextVertex w row hrow) = _
    exact RectangularVertices.signature_nextVertex a n w row hrow

theorem boxSignature_antitone_of_finiteInterlacing
    {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex r m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (target : BoxIndex r m) :
    Antitone (boxSignature (m := m) a n target) := by
  exact (hstable
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)).antitone_ambient

end HigherYoungAllRankBoxSignatureNeighbors

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankBoxChannelOrthogonality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankBoxSignatureNeighbors
open MetricCodes.Spherical.HigherYoungMovingFibres

theorem boxChannel_crossGram_eq_zero
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (target source source' : BoxIndex (r + 1) m)
    (h : 0 < boxProbability (m := m) a b n target source)
    (h' : 0 < boxProbability (m := m) a b n target source')
    (hne : source ≠ source')
    (A : YoungVertex (n := n) (boxSignature (m := m) a n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) target))
    (B : YoungVertex (n := n) (boxSignature (m := m) a n) source' →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) target))
    (hA : ∀ i j : Fin n,
      A.comp (youngAmbientRotation
        (boxSignature (m := m) a n source) i j) =
        (ClebschRotation.tensorAmbientRotation
          (boxSignature (m := m) a n target) i j).comp A)
    (hB : ∀ i j : Fin n,
      B.comp (youngAmbientRotation
        (boxSignature (m := m) a n source') i j) =
        (ClebschRotation.tensorAmbientRotation
          (boxSignature (m := m) a n target) i j).comp B) :
    A.adjoint.comp B = 0 := by
  apply allRankYoungChannel_crossGram_eq_zero_of_oneBoxNeighbors
    (r := r + 1) (n := n)
    (target := boxSignature (m := m) a n target)
    (source := boxSignature (m := m) a n source)
    (source' := boxSignature (m := m) a n source')
    (A := A) (B := B)
  · have hdimension :=
      (hstable ((Fintype.equivFin
        (RectangularVertices.Vertex (r + 1) m)).symm target)).1
    omega
  · exact boxSignature_antitone_of_finiteInterlacing a b hstable target
  · exact boxProbability_positive_signature_oneBox a b target source h
  · exact boxProbability_positive_signature_oneBox a b target source' h'
  · exact boxSignature_ne_of_ne a hne
  · exact hA
  · exact hB

end HigherYoungAllRankBoxChannelOrthogonality

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankActualBoxInstantiation

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankClebschBranchCoherence
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankBoxChannelOrthogonality
open MetricCodes.Spherical.HigherYoungMovingFibres
open MetricCodes.Spherical.HigherHarmonicYoung.TwoRowAxisChannelCoherence

theorem boxSignature_interlaces {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (i : BoxIndex (r + 1) m) :
    Interlaces (boxSignature (m := m) a n i) (Weyl.flooredWeight b n) := by
  intro j
  simpa [boxSignature, Weyl.flooredWeight, flooredCoordinates] using
    (hstable ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm i)).2 j

theorem boxVertex_eq_nextVertex_of_signature_raise {r m n : ℕ}
    (a : Fin (r + 1) → ℝ)
    (target source : BoxIndex r m) (row : Fin (r + 1))
    (hrow : boxSignature (m := m) a n source =
      raiseWeight (boxSignature (m := m) a n target) row) :
    ∃ hstep :
      (((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
        row).val < m,
      (Fintype.equivFin (RectangularVertices.Vertex r m)).symm source =
        RectangularVertices.nextVertex
          ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
          row hstep := by
  let v : RectangularVertices.Vertex r m :=
    (Fintype.equivFin (RectangularVertices.Vertex r m)).symm target
  let w : RectangularVertices.Vertex r m :=
    (Fintype.equivFin (RectangularVertices.Vertex r m)).symm source
  have hcoord : (w row).val = (v row).val + 1 := by
    have hw := congrFun hrow row
    simp only [raiseWeight, Function.update_self] at hw
    change flooredCoordinates a n row + (w row).val =
      flooredCoordinates a n row + (v row).val + 1 at hw
    omega
  have hstep : (v row).val < m := by
    have hw := (w row).isLt
    omega
  refine ⟨hstep, ?_⟩
  change w = RectangularVertices.nextVertex v row hstep
  funext k
  apply Fin.ext
  by_cases hk : k = row
  · subst k
    simpa [RectangularVertices.nextVertex] using hcoord
  · have hw := congrFun hrow k
    change flooredCoordinates a n k + (w k).val =
      (raiseWeight (boxSignature (m := m) a n target) row k) at hw
    have heq : (w k).val = (v k).val := by
      simp only [raiseWeight, Function.update_of_ne hk,
        boxSignature, RectangularVertices.signature] at hw
      exact Nat.add_left_cancel hw
    simpa [RectangularVertices.nextVertex, hk] using heq

theorem boxProbability_eq_plus_of_signature_raise {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (target source : BoxIndex r m) (row : Fin (r + 1))
    (hrow : boxSignature (m := m) a n source =
      raiseWeight (boxSignature (m := m) a n target) row) :
    boxProbability a b n target source =
      plusProbability n (boxSignature (m := m) a n target)
        (flooredCoordinates b n) row := by
  obtain ⟨hstep, hvertex⟩ :=
    boxVertex_eq_nextVertex_of_signature_raise a target source row hrow
  change HigherHierarchyBoxChannels.probability a b n
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source) = _
  rw [hvertex]
  change HigherHierarchyBoxChannels.probability a b n
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
    (HigherHierarchyBoxSpectral.nextVertex
      ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
      row hstep) = _
  rw [HigherHierarchyBoxChannels.probability_nextVertex]
  rfl

theorem boxProbability_eq_minus_of_signature_raise {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (target source : BoxIndex r m) (row : Fin (r + 1))
    (hrow : boxSignature (m := m) a n target =
      raiseWeight (boxSignature (m := m) a n source) row) :
    boxProbability a b n target source =
      minusProbability n (boxSignature (m := m) a n target)
        (flooredCoordinates b n) row := by
  obtain ⟨hstep, hvertex⟩ :=
    boxVertex_eq_nextVertex_of_signature_raise a source target row hrow
  change HigherHierarchyBoxChannels.probability a b n
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source) = _
  rw [hvertex]
  change HigherHierarchyBoxChannels.probability a b n
    (HigherHierarchyBoxSpectral.nextVertex
      ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source)
      row hstep)
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source) = _
  rw [HigherHierarchyBoxChannels.probability_nextVertex_reverse]
  change minusProbability n
    (raiseWeight (RectangularVertices.signature a n
      ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source)) row)
    (flooredCoordinates b n) row = _
  congr 1
  exact hrow.symm

theorem box_stableRange {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n)) :
    2 * (r + 1) + 4 ≤ n := by
  let v : RectangularVertices.Vertex (r + 1) m := fun _ => 0
  exact (hstable v).1

theorem boxStabilizer_finrank_pos {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n)) :
    0 < Module.finrank ℝ (BoxStabilizer n b) := by
  let v : RectangularVertices.Vertex (r + 1) m := fun _ => 0
  have hinter : Interlaces (RectangularVertices.signature a n v)
      (Weyl.flooredWeight b n) := by
    intro j
    simpa [Weyl.flooredWeight, flooredCoordinates] using
      (hstable v).2 j
  apply finrank_selectedStabilizer_pos (Weyl.flooredWeight b n) hinter
  have hn := (hstable v).1
  omega

theorem boxWeylDimensions_of_actualWeyl {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (hweyl : ∀ {k d : ℕ} (lam : Fin (k + 1) → ℕ),
      2 * k + 4 ≤ d → Antitone lam →
        Weyl.dimension d lam =
          (Module.finrank ℝ (HarmonicYoungSpace (n := d) lam) : ℝ)) :
    (Weyl.dimension (n - 1) (Weyl.flooredWeight b n) =
      (Module.finrank ℝ (BoxStabilizer n b) : ℝ)) ∧
    (∀ i : BoxIndex (r + 1) m,
      Weyl.dimension n (boxSignature (m := m) a n i) =
        (Module.finrank ℝ
          (YoungVertex (n := n) (boxSignature (m := m) a n) i) : ℝ)) := by
  let v : RectangularVertices.Vertex (r + 1) m := fun _ => 0
  let i : BoxIndex (r + 1) m :=
    (Fintype.equivFin (RectangularVertices.Vertex (r + 1) m)) v
  have hi := boxSignature_interlaces a b hstable i
  have hn := box_stableRange a b hstable
  constructor
  · apply hweyl (Weyl.flooredWeight b n) (by omega)
    exact interlaces_antitone_stabilizer hi
  · intro j
    apply hweyl (boxSignature (m := m) a n j) hn
    exact (boxSignature_interlaces a b hstable j).antitone_ambient

def boxAxis (n : ℕ) (hn : 0 < n) : SpherePoint n := by
  cases n with
  | zero => omega
  | succ d =>
      refine ⟨EuclideanSpace.single (Fin.last d) (1 : ℝ), ?_⟩
      simp [PiLp.norm_single]

def phaseCorrectedYoungChannel {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A : E →ₗᵢ[ℝ] G) (c : ℝ) : E →ₗᵢ[ℝ] G :=
  if 0 ≤ c then A else phaseNegatedChannel A

theorem phaseCorrectedYoungChannel_adjoint_eq_sqrt {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G]
    (A : E →ₗᵢ[ℝ] G) (c p : ℝ)
    (hp : 0 ≤ p) (hc : c ^ 2 = p)
    (z : G) (v : E) (haxis : A.adjoint z = c • v) :
    (phaseCorrectedYoungChannel A c).adjoint z = Real.sqrt p • v := by
  unfold phaseCorrectedYoungChannel
  split_ifs with h
  · rw [haxis]
    congr 1
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  · rw [phaseNegatedChannel_adjoint_apply, haxis, ← neg_smul]
    congr 1
    have hnegative : c < 0 := lt_of_not_ge h
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]

theorem phaseCorrectedYoungChannel_rotation
    {r n : ℕ} (lam mu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu))
    (c : ℝ)
    (hA : ∀ a b : Fin n,
      A.toLinearMap.comp (youngAmbientRotation lam a b) =
        (ClebschRotation.tensorAmbientRotation mu a b).comp A.toLinearMap)
    (a b : Fin n) :
    (phaseCorrectedYoungChannel A c).toLinearMap.comp
        (youngAmbientRotation lam a b) =
      (ClebschRotation.tensorAmbientRotation mu a b).comp
        (phaseCorrectedYoungChannel A c).toLinearMap := by
  unfold phaseCorrectedYoungChannel
  split_ifs with h
  · exact hA a b
  · rw [phaseNegatedChannel_toLinearMap]
    exact boundaryYoungChannel_smul_rotation_intertwine
      lam mu A.toLinearMap (ClebschRotation.tensorAmbientRotation mu)
      hA (-1 : ℝ) a b

structure CoherentBoxSectorData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source) where
  channel : YoungVertex (n := n) (boxSignature (m := m) a n) source →ₗᵢ[ℝ]
    (SpherePacking.Euclidean n ⊗[ℝ]
      YoungVertex (n := n) (boxSignature (m := m) a n) target)
  rotation : ∀ c d : Fin n,
    channel.toLinearMap.comp
      (youngAmbientRotation (boxSignature (m := m) a n source) c d) =
      (ClebschRotation.tensorAmbientRotation
        (boxSignature (m := m) a n target) c d).comp channel.toLinearMap
  coefficient : ℝ
  coefficient_sq : coefficient ^ 2 = boxProbability a b n target source
  axis : ∀ (x : SpherePoint n) (v : BoxStabilizer n b),
    channel.adjoint
      (x.val ⊗ₜ[ℝ]
        movingYoungFibre (boxSignature (m := m) a n target)
          o (fibre target) x v) =
      coefficient • movingYoungFibre (boxSignature (m := m) a n source)
        o (fibre source) x v

theorem coherentBoxSector_phaseCorrected_axis {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (S : CoherentBoxSectorData a b o fibre target source h)
    (x : SpherePoint n) (v : BoxStabilizer n b) :
    (phaseCorrectedYoungChannel S.channel S.coefficient).adjoint
      (x.val ⊗ₜ[ℝ]
        movingYoungFibre (boxSignature (m := m) a n target)
          o (fibre target) x v) =
      Real.sqrt (boxProbability a b n target source) •
        movingYoungFibre (boxSignature (m := m) a n source)
          o (fibre source) x v :=
  phaseCorrectedYoungChannel_adjoint_eq_sqrt S.channel S.coefficient
    (boxProbability a b n target source) h.le S.coefficient_sq _ _
    (S.axis x v)

structure BoxLoweringProjectedAxisWitness {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (row : Fin (r + 2))
    (hdeg :
      (∑ i, boxSignature (m := m) a n source i) =
        (∑ i, boxSignature (m := m) a n target i) + 1) where
  gram : ℝ
  gram_pos : 0 < gram
  gram_inner : ∀ p q :
      YoungVertex (n := n) (boxSignature (m := m) a n) source,
    ⟪youngClebschLower (boxSignature (m := m) a n target)
        (boxSignature (m := m) a n source) hdeg row p,
      youngClebschLower (boxSignature (m := m) a n target)
        (boxSignature (m := m) a n source) hdeg row q⟫_ℝ =
      gram * ⟪p, q⟫_ℝ
  coefficient : ℝ
  coefficient_sq : coefficient ^ 2 =
    gram * boxProbability a b n target source
  projected_axis : ∀ v : BoxStabilizer n b,
    projectedCoordinateRaise (boxSignature (m := m) a n source)
        (boxSignature (m := m) a n target) hdeg row o.val
        (fibre target v) =
      coefficient • fibre source v

structure BoxRaisingProjectedAxisWitness {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (row : Fin (r + 2))
    (hdeg :
      (∑ i, boxSignature (m := m) a n target i) =
        (∑ i, boxSignature (m := m) a n source i) + 1) where
  gram : ℝ
  gram_pos : 0 < gram
  gram_inner : ∀ p q :
      YoungVertex (n := n) (boxSignature (m := m) a n) source,
    ⟪youngClebschRaise (boxSignature (m := m) a n target)
        (boxSignature (m := m) a n source) hdeg row p,
      youngClebschRaise (boxSignature (m := m) a n target)
        (boxSignature (m := m) a n source) hdeg row q⟫_ℝ =
      gram * ⟪p, q⟫_ℝ
  coefficient : ℝ
  coefficient_sq : coefficient ^ 2 =
    gram * boxProbability a b n target source
  projected_axis : ∀ v : BoxStabilizer n b,
    projectedCoordinateLower (boxSignature (m := m) a n source)
        (boxSignature (m := m) a n target) hdeg row o.val
        (fibre target v) =
      coefficient • fibre source v

def coherentBoxLowerSector {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (row : Fin (r + 2))
    (hdeg :
      (∑ i, boxSignature (m := m) a n source i) =
        (∑ i, boxSignature (m := m) a n target i) + 1)
    (D : BoxLoweringProjectedAxisWitness a b o fibre target source
      h row hdeg) :
    CoherentBoxSectorData a b o fibre target source h where
  channel := normalizedYoungClebschLower
    (boxSignature (m := m) a n target)
    (boxSignature (m := m) a n source)
    hdeg row D.gram D.gram_pos D.gram_inner
  rotation := boundaryNormalizedYoungClebschLower_rotation_intertwine
    (boxSignature (m := m) a n target)
    (boxSignature (m := m) a n source)
    hdeg row D.gram D.gram_pos D.gram_inner
  coefficient := (Real.sqrt D.gram)⁻¹ * D.coefficient
  coefficient_sq := by
    rw [mul_pow, inv_pow, Real.sq_sqrt D.gram_pos.le, D.coefficient_sq]
    field_simp [D.gram_pos.ne']
  axis x v := by
    rw [normalizedYoungClebschLower_adjoint_tmul,
      projectedCoordinateRaise_movingFibre_eq_smul
        (boxSignature (m := m) a n source)
        (boxSignature (m := m) a n target)
        hdeg row o (fibre target) (fibre source)
        D.coefficient D.projected_axis x v, smul_smul]

def coherentBoxRaiseSector {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (row : Fin (r + 2))
    (hdeg :
      (∑ i, boxSignature (m := m) a n target i) =
        (∑ i, boxSignature (m := m) a n source i) + 1)
    (D : BoxRaisingProjectedAxisWitness a b o fibre target source
      h row hdeg) :
    CoherentBoxSectorData a b o fibre target source h where
  channel := normalizedYoungClebschRaise
    (boxSignature (m := m) a n target)
    (boxSignature (m := m) a n source)
    hdeg row D.gram D.gram_pos D.gram_inner
  rotation := boundaryNormalizedYoungClebschRaise_rotation_intertwine
    (boxSignature (m := m) a n target)
    (boxSignature (m := m) a n source)
    hdeg row D.gram D.gram_pos D.gram_inner
  coefficient := (Real.sqrt D.gram)⁻¹ * D.coefficient
  coefficient_sq := by
    rw [mul_pow, inv_pow, Real.sq_sqrt D.gram_pos.le, D.coefficient_sq]
    field_simp [D.gram_pos.ne']
  axis x v := by
    rw [normalizedYoungClebschRaise_adjoint_tmul,
      projectedCoordinateLower_movingFibre_eq_smul
        (boxSignature (m := m) a n source)
        (boxSignature (m := m) a n target)
        hdeg row o (fibre target) (fibre source)
        D.coefficient D.projected_axis x v, smul_smul]

inductive BoxProjectedAxisWitness {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source) where
  | lower (row : Fin (r + 2))
      (hdeg :
        (∑ i, boxSignature (m := m) a n source i) =
          (∑ i, boxSignature (m := m) a n target i) + 1)
      (data : BoxLoweringProjectedAxisWitness a b o fibre
        target source h row hdeg)
  | raise (row : Fin (r + 2))
      (hdeg :
        (∑ i, boxSignature (m := m) a n target i) =
          (∑ i, boxSignature (m := m) a n source i) + 1)
      (data : BoxRaisingProjectedAxisWitness a b o fibre
        target source h row hdeg)

def coherentBoxSector_of_projectedAxisWitness {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (target source : BoxIndex (r + 1) m)
    (h : 0 < boxProbability a b n target source)
    (D : BoxProjectedAxisWitness a b o fibre target source h) :
    CoherentBoxSectorData a b o fibre target source h := by
  cases D with
  | lower row hdeg data =>
      exact coherentBoxLowerSector a b o fibre target source h row hdeg data
  | raise row hdeg data =>
      exact coherentBoxRaiseSector a b o fibre target source h row hdeg data

def boxRepresentationData_of_coherentSectors {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (hstabilizerWeyl :
      Weyl.dimension (n - 1) (Weyl.flooredWeight b n) =
        (Module.finrank ℝ (BoxStabilizer n b) : ℝ))
    (hvertexWeyl : ∀ i : BoxIndex (r + 1) m,
      Weyl.dimension n (boxSignature (m := m) a n i) =
        (Module.finrank ℝ
          (YoungVertex (n := n) (boxSignature (m := m) a n) i) : ℝ))
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (sector : (target source : BoxIndex (r + 1) m) →
      (h : 0 < boxProbability a b n target source) →
        CoherentBoxSectorData a b o fibre target source h) :
    BoxRepresentationData (m := m) (n := n) a b where
  axis := o
  stabilizer_pos := boxStabilizer_finrank_pos a b hstable
  stabilizer_weyl := hstabilizerWeyl
  vertex_weyl := hvertexWeyl
  fibre := fibre
  edge target source h :=
    phaseCorrectedYoungChannel
      (sector target source h).channel
      (sector target source h).coefficient
  edge_orthogonal target source source' h h' hne := by
    apply boxChannel_crossGram_eq_zero a b hstable
      target source source' h h' hne
    · exact phaseCorrectedYoungChannel_rotation
        (boxSignature (m := m) a n source)
        (boxSignature (m := m) a n target)
        (sector target source h).channel
        (sector target source h).coefficient
        (sector target source h).rotation
    · exact phaseCorrectedYoungChannel_rotation
        (boxSignature (m := m) a n source')
        (boxSignature (m := m) a n target)
        (sector target source' h').channel
        (sector target source' h').coefficient
        (sector target source' h').rotation
  edge_axis target source h x v :=
    coherentBoxSector_phaseCorrected_axis a b o fibre target source h
      (sector target source h) x v

def boxRepresentationData_of_projectedAxisWitnesses {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (hweyl : ∀ {k d : ℕ} (lam : Fin (k + 1) → ℕ),
      2 * k + 4 ≤ d → Antitone lam →
        Weyl.dimension d lam =
          (Module.finrank ℝ (HarmonicYoungSpace (n := d) lam) : ℝ))
    (o : SpherePoint n)
    (fibre : (i : BoxIndex (r + 1) m) →
      BoxStabilizer n b →ₗᵢ[ℝ]
        YoungVertex (n := n) (boxSignature (m := m) a n) i)
    (witness : (target source : BoxIndex (r + 1) m) →
      (h : 0 < boxProbability a b n target source) →
        BoxProjectedAxisWitness a b o fibre target source h) :
    BoxRepresentationData (m := m) (n := n) a b :=
  boxRepresentationData_of_coherentSectors a b hstable
    (boxWeylDimensions_of_actualWeyl a b hstable hweyl).1
    (boxWeylDimensions_of_actualWeyl a b hstable hweyl).2
    o fibre
    (fun target source h =>
      coherentBoxSector_of_projectedAxisWitness a b o fibre
        target source h (witness target source h))

end HigherYoungAllRankActualBoxInstantiation

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGelfandTsetlinAdjacentFibrePhase

open SpherePacking.HarmonicCoordinateOperators
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankClebschBranchCoherence
open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres
open MetricCodes.Spherical.HigherHarmonicYoung.TwoRowAxisChannelCoherence

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def adjacentNormalizedAxisCoefficient
    (sourceGram targetGram coefficient : ℝ) : ℝ :=
  coefficient * Real.sqrt targetGram / Real.sqrt sourceGram

end AllRankGelfandTsetlinAdjacentFibrePhase

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

theorem youngHarmonicLift_fischer_inner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : homogeneousYoungHighestWeightSubmodule (n := n) lam)
    (q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngHarmonicLift lam p, q⟫_ℝ =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((p.val : SpherePacking.Fischer.Homogeneous
          ((r + 1) * n) (∑ a, lam a)) : PolynomialSpace r n)
        (q : PolynomialSpace r n) := by
  rw [young_inner_eq_polynomialInner]
  let q' : homogeneousTraceFreeSubmodule r n (∑ a, lam a) :=
    ⟨youngHomogeneousEmbedding lam q,
      (mem_homogeneousTraceFreeSubmodule
        (youngHomogeneousEmbedding lam q)).mpr
        ((mem_harmonicYoungSubmodule lam
          (q : PolynomialSpace r n)).mp q.property).2.2.1⟩
  exact simultaneousHarmonicProjection_polynomialInner p.val q'

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace HigherYoungMixedGapStabilizerRotationIntertwining

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherYoungMixedGapBranching

theorem ambientRotation_addedAxisVariable
    {r n : ℕ} (a b : Fin n) (i : Fin (r + 1)) :
    ambientRotation (r := r) a.castSucc b.castSucc
        (MvPolynomial.X (variableIndex i (Fin.last n))) = 0 := by
  rw [ambientRotation_apply, ambientCoordinateDerivation_X,
    ambientCoordinateDerivation_X]
  simp [Fin.castSucc_ne_last]

end HigherYoungMixedGapStabilizerRotationIntertwining

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungArbitraryRankReverseInterlacingRotationIntertwining

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherYoungMixedGapStabilizerRotationIntertwining
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem ambientCoordinateDerivation_transversePolynomial
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    ambientCoordinateDerivation (r := r + 1) a.castSucc b.castSucc
        (transversePolynomial n p) =
      transversePolynomial n
        (ambientCoordinateDerivation (r := r) a b p) := by
  rw [ambientCoordinateDerivation_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_transversePolynomial_castSucc,
    pderiv_transversePolynomial_lastRow, mul_zero, add_zero]
  rw [ambientCoordinateDerivation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, transversePolynomial_X]

theorem ambientRotation_transversePolynomial
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    ambientRotation (r := r + 1) a.castSucc b.castSucc
        (transversePolynomial n p) =
      transversePolynomial n (ambientRotation (r := r) a b p) := by
  rw [ambientRotation_apply, ambientRotation_apply, map_sub,
    ambientCoordinateDerivation_transversePolynomial,
    ambientCoordinateDerivation_transversePolynomial]

theorem ambientRotation_lowerPolarizationPath
    {r n : ℕ} (a b : Fin n) (path : List (Fin (r + 1)))
    (p : PolynomialSpace r n) :
    ambientRotation (r := r) a b
        (lowerPolarizationPath path p) =
      lowerPolarizationPath path
        (ambientRotation (r := r) a b p) := by
  induction path generalizing p with
  | nil => rfl
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          change
            ambientRotation (r := r) a b
              (polarization r n j i
                (lowerPolarizationPath (j :: tail) p)) =
              polarization r n j i
                (lowerPolarizationPath (j :: tail)
                  (ambientRotation (r := r) a b p))
          rw [ambientRotation_polarization_comm, ih]

theorem ambientRotation_arbitraryRowAxialRaise
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (a b : Fin n)
    (p : PolynomialSpace r (n + 1)) :
    ambientRotation (r := r) a.castSucc b.castSucc
        (arbitraryRowAxialRaise lam row (Fin.last n) p) =
      arbitraryRowAxialRaise lam row (Fin.last n)
        (ambientRotation (r := r) a.castSucc b.castSucc p) := by
  rw [arbitraryRowAxialRaise_apply,
    arbitraryRowAxialRaise_apply, map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Derivation.map_smul, Derivation.leibniz,
    ambientRotation_addedAxisVariable,
    ambientRotation_lowerPolarizationPath]
  simp [Algebra.smul_def]

theorem ambientRotation_iteratedArbitraryRowAxialRaise
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (rows : List (Fin (r + 1))) (a b : Fin n)
    (p : PolynomialSpace r (n + 1)) :
    ambientRotation (r := r) a.castSucc b.castSucc
        (iteratedArbitraryRowAxialRaise lam (Fin.last n) rows p) =
      iteratedArbitraryRowAxialRaise lam (Fin.last n) rows
        (ambientRotation (r := r) a.castSucc b.castSucc p) := by
  induction rows generalizing lam p with
  | nil => rfl
  | cons row rows ih =>
      change
        ambientRotation (r := r) a.castSucc b.castSucc
          (iteratedArbitraryRowAxialRaise (raiseWeight lam row)
            (Fin.last n) rows (arbitraryRowAxialRaise lam row
              (Fin.last n) p)) =
          iteratedArbitraryRowAxialRaise (raiseWeight lam row)
            (Fin.last n) rows (arbitraryRowAxialRaise lam row
              (Fin.last n)
                (ambientRotation (r := r) a.castSucc b.castSucc p))
      rw [ih, ambientRotation_arbitraryRowAxialRaise]

theorem reverseInterlacingPolynomialSeed_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (a b : Fin n)
    (p : HarmonicYoungSpace (n := n) mu) :
    ambientRotation (r := r + 1) a.castSucc b.castSucc
        (reverseInterlacingPolynomialSeed lam mu p) =
      reverseInterlacingPolynomialSeed lam mu
        (youngAmbientRotation mu a b p) := by
  change
    ambientRotation (r := r + 1) a.castSucc b.castSucc
      (iteratedArbitraryRowAxialRaise (appendZeroWeight mu)
        (Fin.last n) (reverseInterlacingRowSchedule lam mu)
          (transversePolynomial n (p : PolynomialSpace r n))) =
      iteratedArbitraryRowAxialRaise (appendZeroWeight mu)
        (Fin.last n) (reverseInterlacingRowSchedule lam mu)
          (transversePolynomial n
            (ambientRotation (r := r) a b (p : PolynomialSpace r n)))
  rw [ambientRotation_iteratedArbitraryRowAxialRaise,
    ambientRotation_transversePolynomial]

end HigherYoungArbitraryRankReverseInterlacingRotationIntertwining

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open scoped BigOperators InnerProductSpace

namespace HigherYoungMixedGapLieGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungMixedGapBranching

def IsRotationInvariant {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (R : I → V →ₗ[ℝ] V) (W : Submodule ℝ V) : Prop :=
  ∀ (i : I) (v : V), v ∈ W → R i v ∈ W

theorem rotationInvariant_orthogonal {V I : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (R : I → V →ₗ[ℝ] V)
    (hskew : ∀ (i : I) (v w : V),
      ⟪R i v, w⟫_ℝ = -⟪v, R i w⟫_ℝ)
    (W : Submodule ℝ V) (hW : IsRotationInvariant R W) :
    IsRotationInvariant R Wᗮ := by
  intro i v hv
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hz := (Submodule.mem_orthogonal W v).mp hv
    (R i w) (hW i w hw)
  have h := hskew i w v
  linarith

theorem rotationIntertwiner_eigenspace_invariant
    {V I : Type*}
    [AddCommGroup V] [Module ℝ V]
    (R : I → V →ₗ[ℝ] V)
    (A : V →ₗ[ℝ] V)
    (hA : ∀ i, A.comp (R i) = (R i).comp A)
    (c : ℝ) :
    IsRotationInvariant R (Module.End.eigenspace A c) := by
  intro i v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hcommute := LinearMap.congr_fun (hA i) v
  simpa [hv] using hcommute

theorem symmetricRotationIntertwiner_eq_smul_id
    {V I : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (R : I → V →ₗ[ℝ] V)
    (hirred : ∀ W : Submodule ℝ V,
      IsRotationInvariant R W → W = ⊥ ∨ W = ⊤)
    (A : V →ₗ[ℝ] V)
    (hsymmetric : A.IsSymmetric)
    (hA : ∀ i, A.comp (R i) = (R i).comp A) :
    ∃ c : ℝ, A = c • LinearMap.id := by
  cases subsingleton_or_nontrivial V with
  | inl hsubsingleton =>
      letI := hsubsingleton
      exact ⟨0, Subsingleton.elim _ _⟩
  | inr hnontrivial =>
      letI := hnontrivial
      obtain ⟨c, hc⟩ : ∃ c : ℝ, Module.End.HasEigenvalue A c :=
        ⟨_, hsymmetric.hasEigenvalue_iSup_of_finiteDimensional⟩
      have heigenspace : Module.End.eigenspace A c = ⊤ :=
        (hirred _
          (rotationIntertwiner_eigenspace_invariant R A hA c)).resolve_left hc
      refine ⟨c, ?_⟩
      apply LinearMap.ext
      intro v
      have hv : v ∈ Module.End.eigenspace A c := by
        rw [heigenspace]
        trivial
      change A v = c • v
      exact Module.End.mem_eigenspace_iff.mp hv

def youngRotationFamily {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Fin n × Fin n →
      HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
        HarmonicYoungSpace (n := n) lam :=
  fun ab => youngAmbientRotation lam ab.1 ab.2

theorem youngRotationFamily_inner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (ab : Fin n × Fin n)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngRotationFamily lam ab p, q⟫_ℝ =
      -⟪p, youngRotationFamily lam ab q⟫_ℝ :=
  youngAmbientRotation_inner lam ab.1 ab.2 p q

end HigherYoungMixedGapLieGram

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankGelfandTsetlinGramRotationCommutation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherYoungArbitraryRankReverseInterlacingRotationIntertwining
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherRepresentationGraph

def reverseInterlacingHarmonicBranchGram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu :=
  (reverseInterlacingHarmonicBranch (n := n) lam mu h).adjoint.comp
    (reverseInterlacingHarmonicBranch (n := n) lam mu h)

theorem reverseInterlacingHarmonicBranchGram_rotation_commute
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (a b : Fin n)
    (hbranch :
      (reverseInterlacingHarmonicBranch (n := n) lam mu h).comp
          (youngAmbientRotation mu a b) =
        (youngAmbientRotation lam a.castSucc b.castSucc).comp
          (reverseInterlacingHarmonicBranch (n := n) lam mu h)) :
    (reverseInterlacingHarmonicBranchGram lam mu h).comp
        (youngAmbientRotation mu a b) =
      (youngAmbientRotation mu a b).comp
        (reverseInterlacingHarmonicBranchGram lam mu h) := by
  exact crossGram_intertwines_of_skew
    (reverseInterlacingHarmonicBranch (n := n) lam mu h)
    (reverseInterlacingHarmonicBranch (n := n) lam mu h)
    (youngAmbientRotation mu a b)
    (youngAmbientRotation mu a b)
    (youngAmbientRotation lam a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint mu a b)
    (youngAmbientRotation_adjoint lam a.castSucc b.castSucc)
    hbranch hbranch

theorem reverseInterlacingHarmonicBranchGram_isSymmetric
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    (reverseInterlacingHarmonicBranchGram (n := n) lam mu h).IsSymmetric :=
  LinearMap.isSymmetric_adjoint_comp_self
    (reverseInterlacingHarmonicBranch (n := n) lam mu h)

theorem reverseInterlacingHarmonicBranchGram_inner_self
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    ⟪reverseInterlacingHarmonicBranchGram lam mu h p, p⟫_ℝ =
      ⟪reverseInterlacingHarmonicBranch (n := n) lam mu h p,
        reverseInterlacingHarmonicBranch (n := n) lam mu h p⟫_ℝ :=
  LinearMap.adjoint_inner_left
    (reverseInterlacingHarmonicBranch (n := n) lam mu h)
    p (reverseInterlacingHarmonicBranch (n := n) lam mu h p)

theorem reverseInterlacingHarmonicBranchGram_inner_self_pos
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hinjective :
      Function.Injective
        (reverseInterlacingHarmonicBranch (n := n) lam mu h))
    (p : HarmonicYoungSpace (n := n) mu) (hp : p ≠ 0) :
    0 < ⟪reverseInterlacingHarmonicBranchGram lam mu h p, p⟫_ℝ := by
  rw [reverseInterlacingHarmonicBranchGram_inner_self]
  apply real_inner_self_pos.mpr
  intro hzero
  apply hp
  apply hinjective
  simpa using hzero

theorem reverseInterlacingHarmonicBranchGram_eq_smul_id_of_irreducible
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hirred : ∀ W : Submodule ℝ (HarmonicYoungSpace (n := n) mu),
      IsRotationInvariant (youngRotationFamily mu) W →
        W = ⊥ ∨ W = ⊤)
    (hbranch : ∀ a b : Fin n,
      (reverseInterlacingHarmonicBranch (n := n) lam mu h).comp
          (youngAmbientRotation mu a b) =
        (youngAmbientRotation lam a.castSucc b.castSucc).comp
          (reverseInterlacingHarmonicBranch (n := n) lam mu h)) :
    ∃ c : ℝ,
      reverseInterlacingHarmonicBranchGram (n := n) lam mu h =
        c • (LinearMap.id : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
          HarmonicYoungSpace (n := n) mu) := by
  apply symmetricRotationIntertwiner_eq_smul_id
    (youngRotationFamily mu) hirred
    (reverseInterlacingHarmonicBranchGram lam mu h)
    (reverseInterlacingHarmonicBranchGram_isSymmetric lam mu h)
  intro ab
  exact reverseInterlacingHarmonicBranchGram_rotation_commute
    lam mu h ab.1 ab.2 (hbranch ab.1 ab.2)

theorem reverseInterlacingHarmonicBranchGram_scalar_pos
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hinjective :
      Function.Injective
        (reverseInterlacingHarmonicBranch (n := n) lam mu h))
    (p : HarmonicYoungSpace (n := n) mu) (hp : p ≠ 0)
    (c : ℝ)
    (hc : reverseInterlacingHarmonicBranchGram (n := n) lam mu h =
      c • (LinearMap.id : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
        HarmonicYoungSpace (n := n) mu)) :
    0 < c := by
  have hpositive := reverseInterlacingHarmonicBranchGram_inner_self_pos
    lam mu h hinjective p hp
  rw [hc] at hpositive
  change 0 < ⟪c • p, p⟫_ℝ at hpositive
  have hfactor : ⟪c • p, p⟫_ℝ = c * ⟪p, p⟫_ℝ :=
    real_inner_smul_left p p c
  have hproduct : 0 < c * ⟪p, p⟫_ℝ := by
    exact hfactor ▸ hpositive
  have hself : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.mpr hp
  nlinarith

end HigherYoungAllRankGelfandTsetlinGramRotationCommutation

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankHarmonicBranchRotationIntertwining

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherYoungArbitraryRankReverseInterlacingRotationIntertwining
open MetricCodes.Spherical.HigherRepresentationGraph

theorem harmonicBranchOfHighestWeightSeed_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (seed : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n + 1) lam)
    (a b : Fin n)
    (hseed : ∀ p : HarmonicYoungSpace (n := n) mu,
      ambientRotation (r := r + 1) a.castSucc b.castSucc
          ((((seed p).val : SpherePacking.Fischer.Homogeneous
            ((r + 2) * (n + 1)) (∑ i, lam i)) :
              PolynomialSpace (r + 1) (n + 1))) =
        ((((seed (youngAmbientRotation mu a b p)).val :
          SpherePacking.Fischer.Homogeneous
            ((r + 2) * (n + 1)) (∑ i, lam i)) :
              PolynomialSpace (r + 1) (n + 1)))) :
    (harmonicBranchOfHighestWeightSeed lam seed).comp
        (youngAmbientRotation mu a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp
        (harmonicBranchOfHighestWeightSeed lam seed) := by
  apply LinearMap.ext
  intro p
  apply ext_inner_right ℝ
  intro q
  change
    ⟪youngHarmonicLift lam (seed (youngAmbientRotation mu a b p)), q⟫_ℝ =
      ⟪youngAmbientRotation lam a.castSucc b.castSucc
        (youngHarmonicLift lam (seed p)), q⟫_ℝ
  calc
    ⟪youngHarmonicLift lam (seed (youngAmbientRotation mu a b p)), q⟫_ℝ =
        SpherePacking.Fischer.polynomialInner ((r + 2) * (n + 1))
          ((((seed (youngAmbientRotation mu a b p)).val :
            SpherePacking.Fischer.Homogeneous
              ((r + 2) * (n + 1)) (∑ i, lam i)) :
                PolynomialSpace (r + 1) (n + 1)))
          (q : PolynomialSpace (r + 1) (n + 1)) :=
      youngHarmonicLift_fischer_inner lam _ q
    _ = SpherePacking.Fischer.polynomialInner ((r + 2) * (n + 1))
          (ambientRotation (r := r + 1) a.castSucc b.castSucc
            ((((seed p).val : SpherePacking.Fischer.Homogeneous
              ((r + 2) * (n + 1)) (∑ i, lam i)) :
                PolynomialSpace (r + 1) (n + 1))))
          (q : PolynomialSpace (r + 1) (n + 1)) := by
      rw [hseed p]
    _ = -SpherePacking.Fischer.polynomialInner ((r + 2) * (n + 1))
          ((((seed p).val : SpherePacking.Fischer.Homogeneous
            ((r + 2) * (n + 1)) (∑ i, lam i)) :
              PolynomialSpace (r + 1) (n + 1)))
          (ambientRotation (r := r + 1) a.castSucc b.castSucc
            (q : PolynomialSpace (r + 1) (n + 1))) :=
      ambientRotation_polynomialInner a.castSucc b.castSucc _ _
    _ = -⟪youngHarmonicLift lam (seed p),
          youngAmbientRotation lam a.castSucc b.castSucc q⟫_ℝ := by
      rw [youngHarmonicLift_fischer_inner]
      rfl
    _ = ⟪youngAmbientRotation lam a.castSucc b.castSucc
          (youngHarmonicLift lam (seed p)), q⟫_ℝ := by
      rw [youngAmbientRotation_inner]

theorem reverseInterlacingHarmonicBranch_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (a b : Fin n) :
    (reverseInterlacingHarmonicBranch (n := n) lam mu h).comp
        (youngAmbientRotation mu a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp
        (reverseInterlacingHarmonicBranch (n := n) lam mu h) := by
  apply harmonicBranchOfHighestWeightSeed_rotation_intertwine
    lam mu (reverseInterlacingHighestWeightSeed lam mu h) a b
  intro p
  change ambientRotation (r := r + 1) a.castSucc b.castSucc
      (reverseInterlacingPolynomialSeed lam mu p) =
    reverseInterlacingPolynomialSeed lam mu
      (youngAmbientRotation mu a b p)
  exact reverseInterlacingPolynomialSeed_rotation_intertwine
    lam mu a b p

end ArbitraryRankHarmonicBranchRotationIntertwining

end

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 80000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGelfandTsetlinCanonicalFibre

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranchRotationIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinAdjacentFibrePhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinFibreNormalization
open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankGelfandTsetlinGramRotationCommutation
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungMovingFibres

def PositiveGelfandTsetlinFischerGram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ p q : HarmonicYoungSpace (n := n) mu,
      ⟪reverseInterlacingHarmonicBranch lam mu h p,
        reverseInterlacingHarmonicBranch lam mu h q⟫_ℝ =
        c * ⟪p, q⟫_ℝ

def canonicalGelfandTsetlinFischerGram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) : ℝ :=
  Classical.choose hgram

theorem canonicalGelfandTsetlinFischerGram_pos
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    0 < canonicalGelfandTsetlinFischerGram lam mu h hgram :=
  (Classical.choose_spec hgram).1

theorem canonicalGelfandTsetlinFischerGram_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪reverseInterlacingHarmonicBranch lam mu h p,
      reverseInterlacingHarmonicBranch lam mu h q⟫_ℝ =
      canonicalGelfandTsetlinFischerGram lam mu h hgram * ⟪p, q⟫_ℝ :=
  (Classical.choose_spec hgram).2 p q

theorem positiveGelfandTsetlinFischerGram_of_irreducible
    {r n : ℕ} (hn : 2 * (r + 1) < n)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hirred : ∀ W : Submodule ℝ (HarmonicYoungSpace (n := n) mu),
      IsRotationInvariant (youngRotationFamily mu) W →
        W = ⊥ ∨ W = ⊤) :
    PositiveGelfandTsetlinFischerGram (n := n) lam mu h := by
  obtain ⟨c, hc⟩ :=
    reverseInterlacingHarmonicBranchGram_eq_smul_id_of_irreducible
      lam mu h hirred
      (fun a b => reverseInterlacingHarmonicBranch_rotation_intertwine
        lam mu h a b)
  obtain ⟨p, hp⟩ := exists_nonzero_harmonicYoung_of_antitone
    (show 2 * (r + 1) ≤ n by omega) mu
    (interlaces_antitone_stabilizer h)
  have hpositive := reverseInterlacingHarmonicBranchGram_scalar_pos
    lam mu h (reverseInterlacingHarmonicBranch_injective hn lam mu h)
    p hp c hc
  refine ⟨c, hpositive, ?_⟩
  intro q t
  calc
    ⟪reverseInterlacingHarmonicBranch lam mu h q,
      reverseInterlacingHarmonicBranch lam mu h t⟫_ℝ =
        ⟪reverseInterlacingHarmonicBranchGram lam mu h q, t⟫_ℝ := by
          symm
          exact LinearMap.adjoint_inner_left
            (reverseInterlacingHarmonicBranch lam mu h)
            t (reverseInterlacingHarmonicBranch lam mu h q)
    _ = ⟪c • q, t⟫_ℝ := by rw [hc]; rfl
    _ = c * ⟪q, t⟫_ℝ := real_inner_smul_left q t c

def canonicalGelfandTsetlinFibre
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam :=
  normalizedGelfandTsetlinFibre lam mu h
    (canonicalGelfandTsetlinFischerGram lam mu h hgram)
    (canonicalGelfandTsetlinFischerGram_pos lam mu h hgram)
    (canonicalGelfandTsetlinFischerGram_inner lam mu h hgram)

@[simp] theorem canonicalGelfandTsetlinFibre_apply
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinFibre lam mu h hgram p =
      (Real.sqrt (canonicalGelfandTsetlinFischerGram
        lam mu h hgram))⁻¹ •
          reverseInterlacingHarmonicBranch lam mu h p := rfl

theorem canonicalGelfandTsetlinFibre_phase_pos
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    0 < (Real.sqrt
      (canonicalGelfandTsetlinFischerGram lam mu h hgram))⁻¹ :=
  normalizedGelfandTsetlinFibre_phase_pos
    (canonicalGelfandTsetlinFischerGram_pos lam mu h hgram)

theorem canonicalGelfandTsetlinFibre_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (a b : Fin n) :
    (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap.comp
        (youngAmbientRotation mu a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp
        (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap := by
  apply LinearMap.ext
  intro p
  change
    (Real.sqrt (canonicalGelfandTsetlinFischerGram
      lam mu h hgram))⁻¹ •
        reverseInterlacingHarmonicBranch lam mu h
          (youngAmbientRotation mu a b p) =
      youngAmbientRotation lam a.castSucc b.castSucc
        ((Real.sqrt (canonicalGelfandTsetlinFischerGram
          lam mu h hgram))⁻¹ •
            reverseInterlacingHarmonicBranch lam mu h p)
  rw [map_smul]
  congr 1
  exact DFunLike.congr_fun
    (reverseInterlacingHarmonicBranch_rotation_intertwine lam mu h a b) p

theorem canonicalGelfandTsetlinFibre_channel_apply
    {r n : ℕ} (source target : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hsource : Interlaces source mu) (htarget : Interlaces target mu)
    (hsourceGram : PositiveGelfandTsetlinFischerGram
      (n := n) source mu hsource)
    (htargetGram : PositiveGelfandTsetlinFischerGram
      (n := n) target mu htarget)
    (channel : HarmonicYoungSpace (n := n + 1) source →ₗ[ℝ]
      HarmonicYoungSpace (n := n + 1) target)
    (coefficient : ℝ)
    (haxis : ∀ p : HarmonicYoungSpace (n := n) mu,
      channel (reverseInterlacingHarmonicBranch source mu hsource p) =
        coefficient • reverseInterlacingHarmonicBranch target mu htarget p)
    (p : HarmonicYoungSpace (n := n) mu) :
    channel (canonicalGelfandTsetlinFibre
      source mu hsource hsourceGram p) =
      adjacentNormalizedAxisCoefficient
        (canonicalGelfandTsetlinFischerGram source mu hsource hsourceGram)
        (canonicalGelfandTsetlinFischerGram target mu htarget htargetGram)
        coefficient •
      canonicalGelfandTsetlinFibre
        target mu htarget htargetGram p := by
  exact normalizedGelfandTsetlinFibre_channel_apply
    source target mu hsource htarget
    (canonicalGelfandTsetlinFischerGram source mu hsource hsourceGram)
    (canonicalGelfandTsetlinFischerGram target mu htarget htargetGram)
    (canonicalGelfandTsetlinFischerGram_pos source mu hsource hsourceGram)
    (canonicalGelfandTsetlinFischerGram_pos target mu htarget htargetGram)
    (canonicalGelfandTsetlinFischerGram_inner source mu hsource hsourceGram)
    (canonicalGelfandTsetlinFischerGram_inner target mu htarget htargetGram)
    channel coefficient haxis p

def canonicalBoxGelfandTsetlinFibre {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n - 1)
        (boxSignature (m := m) a n i)
        (Weyl.flooredWeight b n)
        (boxSignature_interlaces a b hstable i))
    (i : BoxIndex (r + 1) m) :
    BoxStabilizer n b →ₗᵢ[ℝ]
      YoungVertex (n := n) (boxSignature (m := m) a n) i := by
  cases n with
  | zero =>
      have hn := box_stableRange a b hstable
      omega
  | succ d =>
      exact canonicalGelfandTsetlinFibre
        (boxSignature (m := m) a (d + 1) i)
        (Weyl.flooredWeight b (d + 1))
        (boxSignature_interlaces a b hstable i)
        (hgram i)

end AllRankGelfandTsetlinCanonicalFibre

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace AllRankReverseProjectedFibreCoefficient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinFibreNormalization
open MetricCodes.Spherical.HigherRepresentationGraph

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projectedCoordinateLower_fibre_inner_of_forward
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (axis : SpherePacking.Euclidean n)
    (lowFibre : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) low)
    (highFibre : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) high)
    (coefficient : ℝ)
    (hforward : ∀ p : E,
      projectedCoordinateRaise high low hdeg row axis (lowFibre p) =
        coefficient • highFibre p)
    (p q : E) :
    ⟪lowFibre p,
      projectedCoordinateLower low high hdeg row axis (highFibre q)⟫_ℝ =
      coefficient * ⟪p, q⟫_ℝ := by
  calc
    _ = ⟪projectedCoordinateRaise high low hdeg row axis
          (lowFibre p), highFibre q⟫_ℝ :=
      (projectedCoordinateRaise_inner high low hdeg row axis
        (lowFibre p) (highFibre q)).symm
    _ = ⟪coefficient • highFibre p, highFibre q⟫_ℝ := by
      rw [hforward]
    _ = coefficient * ⟪highFibre p, highFibre q⟫_ℝ :=
      real_inner_smul_left _ _ coefficient
    _ = _ := by
      congr 1
      exact highFibre.inner_map_map p q

theorem projectedCoordinateLower_fibre_eq_of_forward_of_mem_range
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (axis : SpherePacking.Euclidean n)
    (lowFibre : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) low)
    (highFibre : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) high)
    (coefficient : ℝ)
    (hforward : ∀ p : E,
      projectedCoordinateRaise high low hdeg row axis (lowFibre p) =
        coefficient • highFibre p)
    (hrange : ∀ q : E,
      projectedCoordinateLower low high hdeg row axis (highFibre q) ∈
        LinearMap.range lowFibre.toLinearMap)
    (q : E) :
    projectedCoordinateLower low high hdeg row axis (highFibre q) =
      coefficient • lowFibre q := by
  obtain ⟨w, hw⟩ := hrange q
  calc
    _ = lowFibre w := hw.symm
    _ = coefficient • lowFibre q := by
      rw [← lowFibre.map_smul]
      congr 1
      apply ext_inner_left ℝ
      intro p
      have hp := projectedCoordinateLower_fibre_inner_of_forward
        high low hdeg row axis lowFibre highFibre
        coefficient hforward p q
      rw [← hw] at hp
      change ⟪lowFibre p, lowFibre w⟫_ℝ =
        coefficient * ⟪p, q⟫_ℝ at hp
      calc
        ⟪p, w⟫_ℝ = ⟪lowFibre p, lowFibre w⟫_ℝ :=
          (lowFibre.inner_map_map p w).symm
        _ = coefficient * ⟪p, q⟫_ℝ := hp
        _ = ⟪p, coefficient • q⟫_ℝ :=
          (real_inner_smul_right p q coefficient).symm

end AllRankReverseProjectedFibreCoefficient

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace BGGRootComplex

open MetricCodes.Spherical.HigherHarmonicYoung
open scoped BigOperators

theorem polarization_polarization_commutator {r n : ℕ}
    (a b c d : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n a b (polarization r n c d p) =
      polarization r n c d (polarization r n a b p) +
        (if b = c then polarization r n a d p else 0) -
          (if d = a then polarization r n c b p else 0) := by
  classical
  have hcross :
      (∑ k : Fin n,
        MvPolynomial.X (variableIndex a k) *
          polarization r n c d
            (MvPolynomial.pderiv (variableIndex b k) p)) =
        ∑ l : Fin n,
          MvPolynomial.X (variableIndex c l) *
            polarization r n a b
              (MvPolynomial.pderiv (variableIndex d l) p) := by
    simp_rw [polarization_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex b k) (variableIndex d l) p]
    ring
  have hleft :
      polarization r n a b (polarization r n c d p) =
        (if b = c then polarization r n a d p else 0) +
          ∑ k : Fin n,
            MvPolynomial.X (variableIndex a k) *
              polarization r n c d
                (MvPolynomial.pderiv (variableIndex b k) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add]
    rw [Finset.sum_add_distrib]
    by_cases hbc : b = c
    · simp [hbc, polarization_apply]
    · simp [hbc]
  have hright :
      polarization r n c d (polarization r n a b p) =
        (if d = a then polarization r n c b p else 0) +
          ∑ l : Fin n,
            MvPolynomial.X (variableIndex c l) *
              polarization r n a b
                (MvPolynomial.pderiv (variableIndex d l) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add]
    rw [Finset.sum_add_distrib]
    by_cases hda : d = a
    · simp [hda, polarization_apply]
    · simp [hda]
  rw [hleft, hright, hcross]
  abel

end BGGRootComplex

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace HigherYoungInternalRowPolarizationDescent

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex

theorem upperPolarization_internalRowDerivative
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a b : Fin (r + 1)) (hab : a < b)
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n) :
    polarization r n a b
        (MvPolynomial.pderiv (variableIndex a k)
          (p : PolynomialSpace r n)) =
      -MvPolynomial.pderiv (variableIndex b k)
        (p : PolynomialSpace r n) := by
  have hhighest :=
    ((mem_harmonicYoungSubmodule lam
      (p : PolynomialSpace r n)).mp p.property).2.2.2 a b hab
  have hcomm := pderiv_polarization_harmonicLift
    a a b k (p : PolynomialSpace r n)
  rw [hhighest, map_zero, if_pos rfl] at hcomm
  exact eq_neg_of_add_eq_zero_right hcomm.symm

end HigherYoungInternalRowPolarizationDescent

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungPenultimateRowProjectedLower

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex
open MetricCodes.Spherical.HigherYoungInternalRowPolarizationDescent

def loweredInternalYoungWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1)) :
    Fin (r + 1) → ℕ :=
  Function.update lam a (lam a - 1)

@[simp] theorem loweredInternalYoungWeight_self {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1)) :
    loweredInternalYoungWeight lam a a = lam a - 1 := by
  simp [loweredInternalYoungWeight]

@[simp] theorem loweredInternalYoungWeight_of_ne {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a c : Fin (r + 1))
    (hca : c ≠ a) :
    loweredInternalYoungWeight lam a c = lam c := by
  simp [loweredInternalYoungWeight, hca]

theorem loweredInternalYoungWeight_sum_add_one {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1))
    (ha : 0 < lam a) :
    (∑ c : Fin (r + 1), lam c) =
      (∑ c : Fin (r + 1), loweredInternalYoungWeight lam a c) + 1 := by
  classical
  unfold loweredInternalYoungWeight
  rw [Finset.sum_update_of_mem (Finset.mem_univ a),
    Finset.sdiff_singleton_eq_erase]
  have hsum := Finset.add_sum_erase
    (Finset.univ : Finset (Fin (r + 1))) lam
    (Finset.mem_univ a)
  omega

theorem internalRowDerivative_mem_traceFree
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n) :
    MvPolynomial.pderiv (variableIndex a k)
        (p : PolynomialSpace r n) ∈ traceFreeSubmodule r n := by
  rw [mem_traceFreeSubmodule]
  intro c d
  rw [traceOperator_pderiv_comm,
    ((mem_harmonicYoungSubmodule lam
      (p : PolynomialSpace r n)).mp p.property).2.2.1 c d,
    map_zero]

end HigherYoungPenultimateRowProjectedLower

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped BigOperators

namespace HigherYoungArbitraryRowDownstreamCorrection

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def downstreamShift {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a i : Fin (r + 1)) : ℝ :=
  (lam a : ℝ) - (lam i : ℝ) + (i.val : ℝ) - (a.val : ℝ)

@[simp] theorem downstreamShift_self {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1)) :
    downstreamShift lam a a = 0 := by
  simp [downstreamShift]

theorem downstreamShift_pos {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a i : Fin (r + 1))
    (hai : a < i) (hdom : lam i ≤ lam a) :
    0 < downstreamShift lam a i := by
  have hweight : (lam i : ℝ) ≤ lam a := by exact_mod_cast hdom
  have hrow : (a.val : ℝ) < i.val := by exact_mod_cast hai
  unfold downstreamShift
  linarith

theorem downstreamShift_ne_zero {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a i : Fin (r + 1))
    (hai : a < i) (hdom : lam i ≤ lam a) :
    downstreamShift lam a i ≠ 0 :=
  ne_of_gt (downstreamShift_pos lam a i hai hdom)

def downstreamCorrectedDerivative
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (i : Fin (r + 1)) : PolynomialSpace r n :=
  MvPolynomial.pderiv (variableIndex i k)
      (p : PolynomialSpace r n) +
    ∑ j : Fin (r + 1),
      if h : i < j then
        (downstreamShift lam a j)⁻¹ •
          polarization r n j i
            (downstreamCorrectedDerivative lam a p k j)
      else 0
termination_by r + 1 - i.val
decreasing_by
  simp_wf
  have hij : i.val < j.val := h
  have hjbound : j.val < r + 1 := j.isLt
  omega

theorem downstreamCorrectedDerivative_eq
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) (k : Fin n)
    (i : Fin (r + 1)) :
    downstreamCorrectedDerivative lam a p k i =
      MvPolynomial.pderiv (variableIndex i k)
          (p : PolynomialSpace r n) +
        ∑ j : Fin (r + 1),
          if _h : i < j then
            (downstreamShift lam a j)⁻¹ •
              polarization r n j i
                (downstreamCorrectedDerivative lam a p k j)
          else 0 := by
  rw [downstreamCorrectedDerivative]

end HigherYoungArbitraryRowDownstreamCorrection

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankInternalRowLowerGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungInternalRowPolarizationDescent

def downstreamRows {r : ℕ}
    (row : Fin (r + 1)) : Finset (Fin (r + 1)) :=
  Finset.univ.filter (fun q => row < q)

@[simp] theorem mem_downstreamRows {r : ℕ}
    (row q : Fin (r + 1)) : q ∈ downstreamRows row ↔ row < q := by
  simp [downstreamRows]

def downstreamNumerator {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row q : Fin (r + 1)) : ℝ :=
  ((lam row - lam q : ℕ) : ℝ) +
    ((q.val - row.val - 1 : ℕ) : ℝ)

def downstreamDenominator {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row q : Fin (r + 1)) : ℝ :=
  ((lam row - lam q : ℕ) : ℝ) +
    ((q.val - row.val : ℕ) : ℝ)

def internalRowLowerGramScalar {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) : ℝ :=
  ((lam row : ℝ) + ((r - row.val : ℕ) : ℝ)) *
    ∏ q ∈ downstreamRows row,
      downstreamNumerator lam row q / downstreamDenominator lam row q

theorem downstreamDenominator_pos {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row q : Fin (r + 1))
    (hq : row < q) :
    0 < downstreamDenominator lam row q := by
  unfold downstreamDenominator
  have hindex : 0 < q.val - row.val := by
    have hval : row.val < q.val := hq
    omega
  have hreal : 0 < ((q.val - row.val : ℕ) : ℝ) := by
    exact_mod_cast hindex
  positivity

theorem downstreamNumerator_pos {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row q : Fin (r + 1))
    (hq : row < q)
    (hstrict : ∀ j : Fin (r + 1),
      j.val = row.val + 1 → lam j < lam row) :
    0 < downstreamNumerator lam row q := by
  unfold downstreamNumerator
  by_cases hadj : q.val = row.val + 1
  · have hgap : 0 < lam row - lam q :=
      Nat.sub_pos_of_lt (hstrict q hadj)
    have hreal : 0 < ((lam row - lam q : ℕ) : ℝ) := by
      exact_mod_cast hgap
    positivity
  · have hindex : 0 < q.val - row.val - 1 := by
      have hval : row.val < q.val := hq
      omega
    have hreal : 0 < ((q.val - row.val - 1 : ℕ) : ℝ) := by
      exact_mod_cast hindex
    positivity

theorem internalRowLowerGramScalar_pos {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hrow : 0 < lam row)
    (hstrict : ∀ j : Fin (r + 1),
      j.val = row.val + 1 → lam j < lam row) :
    0 < internalRowLowerGramScalar lam row := by
  unfold internalRowLowerGramScalar
  apply mul_pos
  · have hrowR : 0 < (lam row : ℝ) := by exact_mod_cast hrow
    positivity
  · apply Finset.prod_pos
    intro q hq
    have hlt := (mem_downstreamRows row q).mp hq
    exact div_pos (downstreamNumerator_pos lam row q hlt hstrict)
      (downstreamDenominator_pos lam row q hlt)

@[simp] theorem downstreamRows_last {r : ℕ} :
    downstreamRows (Fin.last r) = ∅ := by
  ext q
  simp [downstreamRows, not_lt_of_ge (Fin.le_last q)]

end ArbitraryRankInternalRowLowerGram

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowProjectedLowerOperator

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

def upperPolarizationPath {r n : ℕ} :
    List (Fin (r + 1)) →
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
  | [] => LinearMap.id
  | [_] => LinearMap.id
  | i :: j :: rest =>
      (upperPolarizationPath (j :: rest)).comp
        (polarization r n i j)

theorem lowerPolarizationPath_fischer_adjoint
    {r n : ℕ} (path : List (Fin (r + 1)))
    (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (lowerPolarizationPath path p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (upperPolarizationPath path q) := by
  induction path generalizing p q with
  | nil => rfl
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          change
            SpherePacking.Fischer.polynomialInner ((r + 1) * n)
                (polarization r n j i
                  (lowerPolarizationPath (j :: tail) p)) q =
              SpherePacking.Fischer.polynomialInner ((r + 1) * n)
                p (upperPolarizationPath (j :: tail)
                  (polarization r n i j q))
          rw [polynomialInner_polarization_harmonicLift]
          exact ih p (polarization r n i j q)

def arbitraryRowAxialLower {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) (k : Fin n) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ S ∈ (precedingRows row).powerset,
    polarizationPathCoefficient lam row S •
      ((upperPolarizationPath
          ((S.sort (· ≤ ·)) ++ [row])).comp
        (MvPolynomial.pderiv
          (variableIndex (polarizationPathStart row S) k)).toLinearMap)

@[simp] theorem arbitraryRowAxialLower_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) (k : Fin n)
    (q : PolynomialSpace r n) :
    arbitraryRowAxialLower lam row k q =
      ∑ S ∈ (precedingRows row).powerset,
        polarizationPathCoefficient lam row S •
          upperPolarizationPath
            ((S.sort (· ≤ ·)) ++ [row])
            (MvPolynomial.pderiv
              (variableIndex (polarizationPathStart row S) k) q) := by
  simp [arbitraryRowAxialLower]

theorem arbitraryRowAxialRaise_fischer_adjoint
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (arbitraryRowAxialRaise lam row k p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (arbitraryRowAxialLower lam row k q) := by
  classical
  rw [arbitraryRowAxialRaise_apply, arbitraryRowAxialLower_apply,
    SpherePacking.Fischer.polynomialInner_sum_left,
    SpherePacking.Fischer.polynomialInner_sum_right]
  apply Finset.sum_congr rfl
  intro S hS
  rw [SpherePacking.Fischer.polynomialInner_smul_left,
    SpherePacking.Fischer.polynomialInner_smul_right,
    SpherePacking.Fischer.polynomialInner_X_mul,
    lowerPolarizationPath_fischer_adjoint]

theorem upperPolarization_pderiv_of_highest
    {r n : ℕ} (i j : Fin (r + 1)) (hij : i < j)
    (k : Fin n) (q : PolynomialSpace r n)
    (hhighest : ∀ a b : Fin (r + 1), a < b →
      polarization r n a b q = 0) :
    polarization r n i j
        (MvPolynomial.pderiv (variableIndex i k) q) =
      -MvPolynomial.pderiv (variableIndex j k) q := by
  have hcomm := pderiv_polarization_harmonicLift i i j k q
  rw [hhighest i j hij, map_zero, if_pos rfl] at hcomm
  exact eq_neg_of_add_eq_zero_right hcomm.symm

theorem upperPolarizationPath_pderiv_of_highest
    {r n : ℕ} (row : Fin (r + 1))
    (front : List (Fin (r + 1))) (k : Fin n)
    (q : PolynomialSpace r n)
    (hordered : (front ++ [row]).Pairwise (· < ·))
    (hhighest : ∀ a b : Fin (r + 1), a < b →
      polarization r n a b q = 0) :
    upperPolarizationPath (front ++ [row])
        (MvPolynomial.pderiv
          (variableIndex (front.headD row) k) q) =
      ((-1 : ℝ) ^ front.length) •
        MvPolynomial.pderiv (variableIndex row k) q := by
  induction front with
  | nil => simp [upperPolarizationPath]
  | cons i tail ih =>
      cases tail with
      | nil =>
          have hij : i < row :=
            (List.pairwise_cons.mp hordered).1 row (by simp)
          change
            polarization r n i row
                (MvPolynomial.pderiv (variableIndex i k) q) =
              ((-1 : ℝ) ^ 1) •
                MvPolynomial.pderiv (variableIndex row k) q
          rw [upperPolarization_pderiv_of_highest i row hij k q hhighest]
          simp
      | cons j rest =>
          have hpairs := List.pairwise_cons.mp hordered
          have hij : i < j := hpairs.1 j (by simp)
          have hrest :
              upperPolarizationPath ((j :: rest) ++ [row])
                  (MvPolynomial.pderiv (variableIndex j k) q) =
                ((-1 : ℝ) ^ (j :: rest).length) •
                  MvPolynomial.pderiv (variableIndex row k) q := by
            simpa using ih hpairs.2
          change
            upperPolarizationPath ((j :: rest) ++ [row])
              (polarization r n i j
                (MvPolynomial.pderiv (variableIndex i k) q)) =
              ((-1 : ℝ) ^ (j :: rest).length.succ) •
                MvPolynomial.pderiv (variableIndex row k) q
          rw [upperPolarization_pderiv_of_highest i j hij k q hhighest,
            map_neg, hrest]
          simp [pow_succ]

theorem polarizationPathStart_eq_sort_headD
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1))) :
    polarizationPathStart row S = (S.sort (· ≤ ·)).headD row := by
  classical
  by_cases hS : S.Nonempty
  · have hlen : 0 < (S.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr hS
    have hmin : S.min' hS =
        (S.sort (· ≤ ·))[0]'hlen := Finset.min'_eq_sorted_zero
    cases hsort : S.sort (· ≤ ·) with
    | nil => simp [hsort] at hlen
    | cons a tail =>
        have ha : S.min' hS = a := by
          simpa [hsort] using hmin
        simp [polarizationPathStart, hS, hsort, ha]
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hzero]

#print axioms polarizationPathStart_eq_sort_headD

end ArbitraryRowProjectedLowerOperator

end

end HigherHarmonicYoung
end Spherical
end MetricCodes

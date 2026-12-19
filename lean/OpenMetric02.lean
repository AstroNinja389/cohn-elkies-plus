/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 43574–45969.
-/
import OpenMetric01
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

instance SpherePacking.homogeneousSubmodule_finiteDimensional (n m : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ m) :=
  FiniteDimensional.of_injective (SpherePacking.Fischer.coefficientEmbedding n m)
    (SpherePacking.Fischer.coefficientEmbedding_injective n m)

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical
noncomputable section

open scoped BigOperators InnerProductSpace

namespace FirstFibreContractions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def residual (x v : E) : E := v - ⟪x, v⟫_ℝ • x

end FirstFibreContractions

namespace AssociatedOverlap

open SpherePacking

theorem polynomialInner_sub_right
    (n : ℕ) (p q r : MvPolynomial (Fin n) ℝ) :
    SpherePacking.Fischer.polynomialInner n p (q - r) =
      SpherePacking.Fischer.polynomialInner n p q -
        SpherePacking.Fischer.polynomialInner n p r := by
  rw [SpherePacking.Fischer.polynomialInner_comm n p (q - r),
    SpherePacking.fischer_polynomialInner_sub_left,
    SpherePacking.Fischer.polynomialInner_comm n q p,
    SpherePacking.Fischer.polynomialInner_comm n r p]

theorem eval_axisPolynomial
    {n : ℕ} (x y : SpherePacking.Euclidean n) :
    MvPolynomial.eval (fun i => x i)
        (SpherePacking.axisPolynomial n y) =
      ⟪x, y⟫_ℝ := by
  classical
  simp [SpherePacking.axisPolynomial, PiLp.inner_apply,
    mul_comm]

end AssociatedOverlap

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace AssociatedAxisTransport

def commonAxisReflection {n : ℕ}
    (x y : SpherePacking.Euclidean n) :
    SpherePacking.Euclidean n ≃ₗᵢ[ℝ] SpherePacking.Euclidean n :=
  Submodule.reflection (ℝ ∙ (x - y))ᗮ

theorem commonAxisReflection_apply_left {n : ℕ}
    (x y : SpherePacking.Euclidean n)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    commonAxisReflection x y x = y := by
  exact Submodule.reflection_sub (hx.trans hy.symm)

end AssociatedAxisTransport

end

noncomputable section

open scoped BigOperators InnerProductSpace

namespace OrthogonalPolynomialTransport

def polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n =>
    SpherePacking.axisPolynomial n
      (U (EuclideanSpace.single i (1 : ℝ))))

@[simp] theorem polynomialMap_X {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) (i : Fin n) :
    polynomialMap U (MvPolynomial.X i) =
      SpherePacking.axisPolynomial n
        (U (EuclideanSpace.single i (1 : ℝ))) := by
  exact MvPolynomial.aeval_X _ i

theorem eval_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ)
    (x : SpherePacking.Euclidean n) :
    MvPolynomial.eval (fun i : Fin n => x i) (polynomialMap U p) =
      MvPolynomial.eval (fun i : Fin n => (U.symm x) i) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, polynomialMap_X, MvPolynomial.eval_X, hp]
      congr 1
      rw [MetricCodes.Spherical.AssociatedOverlap.eval_axisPolynomial]
      have hinner := U.inner_map_map (U.symm x)
        (EuclideanSpace.single i (1 : ℝ))
      simp only [U.apply_symm_apply] at hinner
      calc
        ⟪x, U (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
          ⟪U.symm x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := hinner
        _ = _ := by simp [EuclideanSpace.inner_single_right]

theorem polynomialMap_axisPolynomial {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean n) :
    polynomialMap U (SpherePacking.axisPolynomial n x) =
      SpherePacking.axisPolynomial n (U x) := by
  apply MvPolynomial.funext
  intro coordinates
  let z : SpherePacking.Euclidean n := WithLp.toLp 2 coordinates
  change MvPolynomial.eval (fun i : Fin n => z i)
      (polynomialMap U (SpherePacking.axisPolynomial n x)) =
    MvPolynomial.eval (fun i : Fin n => z i)
      (SpherePacking.axisPolynomial n (U x))
  rw [eval_polynomialMap,
    MetricCodes.Spherical.AssociatedOverlap.eval_axisPolynomial,
    MetricCodes.Spherical.AssociatedOverlap.eval_axisPolynomial]
  simpa using (U.inner_map_map (U.symm z) x).symm

theorem polynomialMap_comp {n : ℕ}
    (U V : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    (polynomialMap U).comp (polynomialMap V) =
      polynomialMap (V.trans U) := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro coordinates
  let x : SpherePacking.Euclidean n := WithLp.toLp 2 coordinates
  change
    MvPolynomial.eval (fun j : Fin n => x j)
      ((polynomialMap U) ((polynomialMap V) (MvPolynomial.X i))) =
      MvPolynomial.eval (fun j : Fin n => x j)
        (polynomialMap (V.trans U) (MvPolynomial.X i))
  rw [eval_polynomialMap, eval_polynomialMap, eval_polynomialMap]
  simp

theorem polynomialMap_refl (n : ℕ) :
    polynomialMap (LinearIsometryEquiv.refl ℝ
      (SpherePacking.Euclidean n)) = AlgHom.id ℝ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro coordinates
  let x : SpherePacking.Euclidean n := WithLp.toLp 2 coordinates
  change
    MvPolynomial.eval (fun j : Fin n => x j)
      (polynomialMap (LinearIsometryEquiv.refl ℝ
        (SpherePacking.Euclidean n)) (MvPolynomial.X i)) =
      MvPolynomial.eval (fun j : Fin n => x j) (MvPolynomial.X i)
  rw [eval_polynomialMap]
  rfl

def polynomialEquiv {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun := polynomialMap U
  invFun := polynomialMap U.symm
  left_inv p := by
    have hcomp := polynomialMap_comp U.symm U
    have htrans : U.trans U.symm =
        LinearIsometryEquiv.refl ℝ (SpherePacking.Euclidean n) := by
      ext x
      simp
    rw [htrans, polynomialMap_refl] at hcomp
    exact DFunLike.congr_fun hcomp p
  right_inv p := by
    have hcomp := polynomialMap_comp U U.symm
    have htrans : U.symm.trans U =
        LinearIsometryEquiv.refl ℝ (SpherePacking.Euclidean n) := by
      ext x
      simp
    rw [htrans, polynomialMap_refl] at hcomp
    exact DFunLike.congr_fun hcomp p
  map_mul' := map_mul (polynomialMap U)
  map_add' := map_add (polynomialMap U)
  map_smul' := map_smul (polynomialMap U)

theorem polynomialMap_isHomogeneous {n k : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous k) :
    (polynomialMap U p).IsHomogeneous k := by
  change (MvPolynomial.aeval
    (fun i : Fin n => SpherePacking.axisPolynomial n
      (U (EuclideanSpace.single i (1 : ℝ)))) p).IsHomogeneous k
  simpa only [one_mul] using hp.aeval _
    (fun i => SpherePacking.axisPolynomial_isHomogeneous
      (U (EuclideanSpace.single i (1 : ℝ))))

theorem directionalDerivative_X {n : ℕ}
    (x : SpherePacking.Euclidean n) (i : Fin n) :
    SpherePacking.directionalDerivative n x (MvPolynomial.X i) =
      MvPolynomial.C (x i) := by
  classical
  simp [SpherePacking.directionalDerivative_apply, Pi.single_apply,
    MvPolynomial.smul_eq_C_mul]

theorem directionalDerivative_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    SpherePacking.directionalDerivative n (U x) (polynomialMap U p) =
      polynomialMap U (SpherePacking.directionalDerivative n x p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp [SpherePacking.directionalDerivative_apply]
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, polynomialMap_X,
        SpherePacking.directionalDerivative_mul, hp,
        SpherePacking.directionalDerivative_axisPolynomial,
        U.inner_map_map, EuclideanSpace.inner_single_right]
      simp only [one_mul]
      rw [SpherePacking.directionalDerivative_mul,
        directionalDerivative_X, map_add, map_mul, map_mul,
        polynomialMap_X]
      simp

theorem rotatedCoordinate_orthogonality {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (j k : Fin n) :
    (∑ i : Fin n,
      (U (EuclideanSpace.single i (1 : ℝ))) j *
        (U (EuclideanSpace.single i (1 : ℝ))) k) =
      if j = k then 1 else 0 := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).map U
  have h := b.sum_inner_mul_inner
    (EuclideanSpace.single j (1 : ℝ))
    (EuclideanSpace.single k (1 : ℝ))
  simpa [b, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm] using h

theorem directionalDerivative_single {n : ℕ}
    (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    SpherePacking.directionalDerivative n
      (EuclideanSpace.single i (1 : ℝ)) p =
      MvPolynomial.pderiv i p := by
  classical
  simp [SpherePacking.directionalDerivative_apply, PiLp.single_apply]

theorem coeff_zero_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    AddMonoidAlgebra.coeff (polynomialMap U p) 0 =
      AddMonoidAlgebra.coeff p 0 := by
  have h := eval_polynomialMap U p (0 : SpherePacking.Euclidean n)
  simp only [map_zero, PiLp.zero_apply] at h
  simpa only [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
    using h

theorem polynomialInner_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p q : MvPolynomial (Fin n) ℝ) :
    SpherePacking.Fischer.polynomialInner n
        (polynomialMap U p) (polynomialMap U q) =
      SpherePacking.Fischer.polynomialInner n p q := by
  classical
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
      simp [SpherePacking.Fischer.polynomialInner,
        coeff_zero_polynomialMap]
  | add p r hp hr =>
      rw [map_add,
        SpherePacking.Fischer.polynomialInner_add_left,
        SpherePacking.Fischer.polynomialInner_add_left, hp, hr]
  | mul_X p i hp =>
      rw [map_mul, polynomialMap_X,
        mul_comm (polynomialMap U p), mul_comm p,
        SpherePacking.Fischer.polynomialInner_axis_directional,
        directionalDerivative_polynomialMap, hp,
        directionalDerivative_single,
        SpherePacking.Fischer.polynomialInner_X_mul]

end OrthogonalPolynomialTransport

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

abbrev PolynomialSpace (r n : ℕ) :=
  MvPolynomial (Fin ((r + 1) * n)) ℝ

def variableIndex {r n : ℕ} (i : Fin (r + 1)) (j : Fin n) :
    Fin ((r + 1) * n) :=
  finProdFinEquiv (i, j)

theorem variableIndex_injective {r n : ℕ} :
    Function.Injective
      (fun z : Fin (r + 1) × Fin n => variableIndex z.1 z.2) := by
  exact finProdFinEquiv.injective

def rowEuler (r n : ℕ) (i : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ j : Fin n,
    (LinearMap.mulLeft ℝ (MvPolynomial.X (variableIndex i j))).comp
      (MvPolynomial.pderiv (variableIndex i j)).toLinearMap

@[simp] theorem rowEuler_apply
    {r n : ℕ} (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n i p =
      ∑ j : Fin n,
        MvPolynomial.X (variableIndex i j) *
          MvPolynomial.pderiv (variableIndex i j) p := by
  simp [rowEuler]

def traceOperator (r n : ℕ) (i j : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ k : Fin n,
    (MvPolynomial.pderiv (variableIndex i k)).toLinearMap.comp
      (MvPolynomial.pderiv (variableIndex j k)).toLinearMap

@[simp] theorem traceOperator_apply
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator r n i j p =
      ∑ k : Fin n,
        MvPolynomial.pderiv (variableIndex i k)
          (MvPolynomial.pderiv (variableIndex j k) p) := by
  simp [traceOperator]

theorem traceOperator_comm
    {r n : ℕ} (i j : Fin (r + 1)) :
    traceOperator r n i j = traceOperator r n j i := by
  apply LinearMap.ext
  intro p
  simp_rw [traceOperator_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex i k) (variableIndex j k) p

def polarization (r n : ℕ) (i j : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ k : Fin n,
    (LinearMap.mulLeft ℝ (MvPolynomial.X (variableIndex i k))).comp
      (MvPolynomial.pderiv (variableIndex j k)).toLinearMap

@[simp] theorem polarization_apply
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n i j p =
      ∑ k : Fin n,
        MvPolynomial.X (variableIndex i k) *
          MvPolynomial.pderiv (variableIndex j k) p := by
  simp [polarization]

@[simp] theorem polarization_self
    {r n : ℕ} (i : Fin (r + 1)) :
    polarization r n i i = rowEuler r n i := rfl

def rowWeightSubmodule {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  ⨅ i : Fin (r + 1),
    (rowEuler r n i - (lam i : ℝ) • LinearMap.id).ker

@[simp] theorem mem_rowWeightSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (p : PolynomialSpace r n) :
    p ∈ rowWeightSubmodule lam ↔
      ∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p := by
  simp [rowWeightSubmodule, sub_eq_zero]

def traceFreeSubmodule (r n : ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  ⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1),
    (traceOperator r n i j).ker

@[simp] theorem mem_traceFreeSubmodule
    {r n : ℕ} (p : PolynomialSpace r n) :
    p ∈ traceFreeSubmodule r n ↔
      ∀ i j : Fin (r + 1), traceOperator r n i j p = 0 := by
  simp [traceFreeSubmodule]

def highestWeightSubmodule (r n : ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  ⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1), ⨅ (_ : i < j),
    (polarization r n i j).ker

@[simp] theorem mem_highestWeightSubmodule
    {r n : ℕ} (p : PolynomialSpace r n) :
    p ∈ highestWeightSubmodule r n ↔
      ∀ i j : Fin (r + 1), i < j → polarization r n i j p = 0 := by
  simp [highestWeightSubmodule]

def harmonicYoungSubmodule {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  MvPolynomial.homogeneousSubmodule
    (Fin ((r + 1) * n)) ℝ (∑ i, lam i) ⊓
      (rowWeightSubmodule lam ⊓
        (traceFreeSubmodule r n ⊓ highestWeightSubmodule r n))

@[simp] theorem mem_harmonicYoungSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (p : PolynomialSpace r n) :
    p ∈ harmonicYoungSubmodule lam ↔
      p.IsHomogeneous (∑ i, lam i) ∧
        (∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p) ∧
        (∀ i j : Fin (r + 1), traceOperator r n i j p = 0) ∧
        (∀ i j : Fin (r + 1), i < j → polarization r n i j p = 0) := by
  simp [harmonicYoungSubmodule]

abbrev HarmonicYoungSpace {r n : ℕ} (lam : Fin (r + 1) → ℕ) :=
  harmonicYoungSubmodule (n := n) lam

instance harmonicYoungSpace_finiteDimensional
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    FiniteDimensional ℝ (HarmonicYoungSpace (n := n) lam) := by
  let f : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule
        (Fin ((r + 1) * n)) ℝ (∑ i, lam i) :=
    Submodule.inclusion (fun _ hp => hp.1)
  apply FiniteDimensional.of_injective f
  intro p q hpq
  apply Subtype.ext
  exact congrArg
    (fun z : MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ i, lam i) =>
        (z : PolynomialSpace r n)) hpq

abbrev RowEuclideanSpace (r n : ℕ) :=
  PiLp 2 (fun _ : Fin (r + 1) => SpherePacking.Euclidean n)

def rowEuclideanEquiv (r n : ℕ) :
    SpherePacking.Euclidean ((r + 1) * n) ≃ₗᵢ[ℝ]
      RowEuclideanSpace r n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv.symm.trans
      (Equiv.sigmaEquivProd (Fin (r + 1)) (Fin n)).symm)).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2
      (fun _ : Fin (r + 1) => fun _ : Fin n => ℝ))

theorem rowEuclideanEquiv_apply
    {r n : ℕ} (x : SpherePacking.Euclidean ((r + 1) * n))
    (i : Fin (r + 1)) (j : Fin n) :
    rowEuclideanEquiv r n x i j = x (variableIndex i j) := by
  rfl

theorem rowEuclideanEquiv_symm_apply
    {r n : ℕ} (x : RowEuclideanSpace r n)
    (i : Fin (r + 1)) (j : Fin n) :
    (rowEuclideanEquiv r n).symm x (variableIndex i j) = x i j := by
  have h := congrArg (fun y : RowEuclideanSpace r n => y i j)
    ((rowEuclideanEquiv r n).apply_symm_apply x)
  simpa only [rowEuclideanEquiv_apply] using h

def blockIsometry {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    SpherePacking.Euclidean ((r + 1) * n) ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean ((r + 1) * n) :=
  (rowEuclideanEquiv r n).trans
    ((LinearIsometryEquiv.piLpCongrRight 2
      (fun _ : Fin (r + 1) => U)).trans
      (rowEuclideanEquiv r n).symm)

theorem blockIsometry_apply
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean ((r + 1) * n))
    (i : Fin (r + 1)) (j : Fin n) :
    blockIsometry (r := r) U x (variableIndex i j) =
      U (WithLp.toLp 2
        (fun k : Fin n => x (variableIndex i k))) j := by
  unfold blockIsometry
  rw [LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, rowEuclideanEquiv_symm_apply]
  rfl

theorem row_of_single_same
    {r n : ℕ} (i : Fin (r + 1)) (j : Fin n) :
    WithLp.toLp 2
      (fun k : Fin n =>
        (EuclideanSpace.single (variableIndex i j) (1 : ℝ) :
          SpherePacking.Euclidean ((r + 1) * n))
            (variableIndex i k)) =
      (EuclideanSpace.single j (1 : ℝ) : SpherePacking.Euclidean n) := by
  ext k
  have hindex : variableIndex i k = variableIndex i j ↔ k = j := by
    constructor
    · intro h
      have hpair : (i, k) = (i, j) :=
        variableIndex_injective (r := r) (n := n) h
      exact congrArg Prod.snd hpair
    · rintro rfl
      rfl
  simp [EuclideanSpace.single, PiLp.single_apply, hindex]

theorem row_of_single_ne
    {r n : ℕ} (i h : Fin (r + 1)) (j : Fin n) (hne : h ≠ i) :
    WithLp.toLp 2
      (fun k : Fin n =>
        (EuclideanSpace.single (variableIndex i j) (1 : ℝ) :
          SpherePacking.Euclidean ((r + 1) * n))
            (variableIndex h k)) =
      (0 : SpherePacking.Euclidean n) := by
  ext k
  have hindex : variableIndex h k ≠ variableIndex i j := by
    intro heq
    have hpair : (h, k) = (i, j) :=
      variableIndex_injective (r := r) (n := n) heq
    exact hne (congrArg Prod.fst hpair)
  simp [EuclideanSpace.single, hindex]

theorem blockIsometry_single
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i h : Fin (r + 1)) (j k : Fin n) :
    blockIsometry (r := r) U
        (EuclideanSpace.single (variableIndex i j) (1 : ℝ))
          (variableIndex h k) =
      if h = i then U (EuclideanSpace.single j (1 : ℝ)) k else 0 := by
  rw [blockIsometry_apply]
  split_ifs with heq
  · subst h
    rw [row_of_single_same]
  · rw [row_of_single_ne i h j heq, map_zero]
    rfl

def polynomialAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    PolynomialSpace r n ≃ₐ[ℝ] PolynomialSpace r n :=
  MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialEquiv
    (blockIsometry (r := r) U)

def rowVector {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) :
    SpherePacking.Euclidean ((r + 1) * n) :=
  (rowEuclideanEquiv r n).symm (PiLp.single 2 i v)

theorem rowVector_apply
    {r n : ℕ} (i h : Fin (r + 1))
    (v : SpherePacking.Euclidean n) (k : Fin n) :
    rowVector i v (variableIndex h k) =
      if h = i then v k else 0 := by
  unfold rowVector
  rw [rowEuclideanEquiv_symm_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

theorem blockIsometry_rowVector
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    blockIsometry (r := r) U (rowVector i v) =
      rowVector i (U v) := by
  apply (rowEuclideanEquiv r n).injective
  ext h k
  simp [blockIsometry, rowVector, PiLp.single_apply]

def rowDirectionalDerivative (r n : ℕ)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  SpherePacking.directionalDerivative ((r + 1) * n) (rowVector i v)

@[simp] theorem rowDirectionalDerivative_apply
    {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) (p : PolynomialSpace r n) :
    rowDirectionalDerivative r n i v p =
      ∑ k : Fin n, v k •
        MvPolynomial.pderiv (variableIndex i k) p := by
  classical
  rw [rowDirectionalDerivative,
    SpherePacking.directionalDerivative_apply]
  rw [← (finProdFinEquiv (m := r + 1) (n := n)).sum_comp]
  rw [Fintype.sum_prod_type]
  change
    (∑ h : Fin (r + 1), ∑ k : Fin n,
      rowVector i v (variableIndex h k) •
        MvPolynomial.pderiv (variableIndex h k) p) = _
  simp [rowVector_apply]

theorem rowDirectionalDerivative_polynomialAction
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : PolynomialSpace r n) :
    rowDirectionalDerivative r n i (U v) (polynomialAction U p) =
      polynomialAction U (rowDirectionalDerivative r n i v p) := by
  change SpherePacking.directionalDerivative ((r + 1) * n)
      (rowVector i (U v))
      (MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
        (blockIsometry U) p) =
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
      (blockIsometry U)
      (SpherePacking.directionalDerivative ((r + 1) * n) (rowVector i v) p)
  rw [← blockIsometry_rowVector U i v]
  exact
    MetricCodes.Spherical.OrthogonalPolynomialTransport.directionalDerivative_polynomialMap
      (blockIsometry U)
      (rowVector i v) p

@[simp] theorem rowDirectionalDerivative_single
    {r n : ℕ} (i : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    rowDirectionalDerivative r n i
      (EuclideanSpace.single k (1 : ℝ)) p =
      MvPolynomial.pderiv (variableIndex i k) p := by
  simp [rowDirectionalDerivative_apply, EuclideanSpace.single,
    PiLp.single_apply]

set_option maxHeartbeats 800000 in

theorem rotatedRowTrace
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    (∑ k : Fin n,
      rowDirectionalDerivative r n i
        (U (EuclideanSpace.single k (1 : ℝ)))
        (rowDirectionalDerivative r n j
          (U (EuclideanSpace.single k (1 : ℝ))) p)) =
      traceOperator r n i j p := by
  classical
  simp_rw [rowDirectionalDerivative_apply]
  simp_rw [map_sum]
  simp_rw [(MvPolynomial.pderiv _).map_smul,
    Finset.smul_sum, smul_smul]
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n,
        (∑ k : Fin n,
          (U (EuclideanSpace.single k (1 : ℝ))) u *
            (U (EuclideanSpace.single k (1 : ℝ))) v) •
          MvPolynomial.pderiv (variableIndex i u)
            (MvPolynomial.pderiv (variableIndex j v) p) := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      congr 1
      funext u
      rw [Finset.sum_comm]
    _ = _ := by
      simp [MetricCodes.Spherical.OrthogonalPolynomialTransport.rotatedCoordinate_orthogonality,
        traceOperator_apply]

theorem traceOperator_polynomialAction
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator r n i j (polynomialAction U p) =
      polynomialAction U (traceOperator r n i j p) := by
  classical
  calc
    traceOperator r n i j (polynomialAction U p) =
      ∑ k : Fin n,
        rowDirectionalDerivative r n i
          (U (EuclideanSpace.single k (1 : ℝ)))
          (rowDirectionalDerivative r n j
            (U (EuclideanSpace.single k (1 : ℝ)))
              (polynomialAction U p)) :=
      (rotatedRowTrace U i j (polynomialAction U p)).symm
    _ = ∑ k : Fin n,
          polynomialAction U
            (rowDirectionalDerivative r n i
              (EuclideanSpace.single k (1 : ℝ))
              (rowDirectionalDerivative r n j
                (EuclideanSpace.single k (1 : ℝ)) p)) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [rowDirectionalDerivative_polynomialAction,
            rowDirectionalDerivative_polynomialAction]
    _ = polynomialAction U
          (∑ k : Fin n,
            rowDirectionalDerivative r n i
              (EuclideanSpace.single k (1 : ℝ))
              (rowDirectionalDerivative r n j
                (EuclideanSpace.single k (1 : ℝ)) p)) := by
          rw [map_sum]
    _ = polynomialAction U (traceOperator r n i j p) := by
          simp [traceOperator_apply]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def youngHomogeneousEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ i, lam i) :=
  Submodule.inclusion (fun _ hp => hp.1)

theorem youngHomogeneousEmbedding_injective {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (youngHomogeneousEmbedding (n := n) lam) := by
  intro p q h
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ i, lam i) =>
      (z : PolynomialSpace r n)) h

def youngCoefficientEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (SpherePacking.Fischer.coefficientEmbedding
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngHomogeneousEmbedding lam)

theorem youngCoefficientEmbedding_injective {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (youngCoefficientEmbedding (n := n) lam) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngHomogeneousEmbedding_injective lam)

def youngFischerInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) : ℝ :=
  SpherePacking.Fischer.homogeneousInner
    ((r + 1) * n) (∑ i, lam i)
      (youngHomogeneousEmbedding lam p)
      (youngHomogeneousEmbedding lam q)

theorem youngFischerInner_eq_polynomialInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    youngFischerInner lam p q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p : PolynomialSpace r n) (q : PolynomialSpace r n) := by
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i)
      (youngHomogeneousEmbedding lam p)
      (youngHomogeneousEmbedding lam q)

@[implicit_reducible] def youngFischerCore {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (HarmonicYoungSpace (n := n) lam) :=
  SpherePacking.Fischer.embeddingInnerCore
    (youngCoefficientEmbedding lam)
      (youngCoefficientEmbedding_injective lam)

noncomputable instance instYoungFischerInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Inner ℝ (HarmonicYoungSpace (n := n) lam) :=
  ⟨youngFischerInner lam⟩

noncomputable instance instYoungFischerCore {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (HarmonicYoungSpace (n := n) lam) :=
  youngFischerCore lam

noncomputable instance instYoungFischerNormedAddCommGroup {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    NormedAddCommGroup (HarmonicYoungSpace (n := n) lam) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ
    (HarmonicYoungSpace (n := n) lam)
    _ _ _ (youngFischerCore lam)

noncomputable instance instYoungFischerInnerProductSpace {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace ℝ (HarmonicYoungSpace (n := n) lam) :=
  InnerProductSpace.ofCore _

theorem young_inner_eq_polynomialInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪p, q⟫_ℝ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n) :=
  youngFischerInner_eq_polynomialInner lam p q

theorem young_polynomialAction_inner {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam)
    (p' q' : HarmonicYoungSpace (n := n) lam)
    (hp : (p' : PolynomialSpace r n) =
      polynomialAction U (p : PolynomialSpace r n))
    (hq : (q' : PolynomialSpace r n) =
      polynomialAction U (q : PolynomialSpace r n)) :
    ⟪p', q'⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [young_inner_eq_polynomialInner, young_inner_eq_polynomialInner,
    hp, hq]
  exact MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialInner_polynomialMap
    (blockIsometry (r := r) U)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def rowAxisPolynomial {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) : PolynomialSpace r n :=
  SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v)

theorem rowAxisPolynomial_eq_sum {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) :
    rowAxisPolynomial i v =
      ∑ k : Fin n,
        MvPolynomial.C (v k) * MvPolynomial.X (variableIndex i k) := by
  classical
  unfold rowAxisPolynomial SpherePacking.axisPolynomial
  rw [← (finProdFinEquiv (m := r + 1) (n := n)).sum_comp,
    Fintype.sum_prod_type]
  change
    (∑ h : Fin (r + 1), ∑ k : Fin n,
      MvPolynomial.C (rowVector i v (variableIndex h k)) *
        MvPolynomial.X (variableIndex h k)) = _
  rw [Finset.sum_eq_single i]
  · simp [rowVector_apply]
  · intro h _ hne
    simp [rowVector_apply, hne]
  · simp

set_option maxHeartbeats 800000 in

theorem rotatedRowPolarization {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    (∑ k : Fin n,
      rowAxisPolynomial i (U (EuclideanSpace.single k (1 : ℝ))) *
        rowDirectionalDerivative r n j
          (U (EuclideanSpace.single k (1 : ℝ))) p) =
      polarization r n i j p := by
  classical
  simp_rw [rowAxisPolynomial_eq_sum, rowDirectionalDerivative_apply,
    MvPolynomial.smul_eq_C_mul]
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n,
      MvPolynomial.C
          (∑ k : Fin n,
            (U (EuclideanSpace.single k (1 : ℝ))) u *
              (U (EuclideanSpace.single k (1 : ℝ))) v) *
        (MvPolynomial.X (variableIndex i u) *
          MvPolynomial.pderiv (variableIndex j v) p) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul]
      ring
    _ = _ := by
      simp [MetricCodes.Spherical.OrthogonalPolynomialTransport.rotatedCoordinate_orthogonality,
        polarization_apply]

theorem polynomialAction_variableIndex {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (k : Fin n) :
    polynomialAction U (MvPolynomial.X (variableIndex i k)) =
      rowAxisPolynomial i
        (U (EuclideanSpace.single k (1 : ℝ))) := by
  change MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
      (blockIsometry (r := r) U) (MvPolynomial.X (variableIndex i k)) = _
  rw [MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_X]
  unfold rowAxisPolynomial
  congr 1
  apply (rowEuclideanEquiv r n).injective
  ext h j
  simp only [rowEuclideanEquiv_apply, blockIsometry_single,
    rowVector_apply]

theorem polarization_polynomialAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n i j (polynomialAction U p) =
      polynomialAction U (polarization r n i j p) := by
  rw [← rotatedRowPolarization U i j (polynomialAction U p)]
  calc
    _ = ∑ k : Fin n,
      polynomialAction U
        (MvPolynomial.X (variableIndex i k) *
          MvPolynomial.pderiv (variableIndex j k) p) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [rowDirectionalDerivative_polynomialAction,
        rowDirectionalDerivative_single,
        ← polynomialAction_variableIndex, map_mul]
    _ = polynomialAction U (polarization r n i j p) := by
      rw [polarization_apply, map_sum]

theorem rowEuler_polynomialAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n i (polynomialAction U p) =
      polynomialAction U (rowEuler r n i p) := by
  simpa [← polarization_self] using
    polarization_polynomialAction U i i p

theorem polynomialAction_mem_harmonicYoungSubmodule {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ)
    {p : PolynomialSpace r n}
    (hp : p ∈ harmonicYoungSubmodule lam) :
    polynomialAction U p ∈ harmonicYoungSubmodule lam := by
  rw [mem_harmonicYoungSubmodule] at hp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_isHomogeneous
        (blockIsometry (r := r) U) p hp.1
  · intro i
    rw [rowEuler_polynomialAction, hp.2.1 i, map_smul]
  · intro i j
    rw [traceOperator_polynomialAction, hp.2.2.1 i j, map_zero]
  · intro i j hij
    rw [polarization_polynomialAction, hp.2.2.2 i j hij, map_zero]

theorem blockIsometry_symm_apply_apply {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean ((r + 1) * n)) :
    blockIsometry (r := r) U.symm (blockIsometry U x) = x := by
  apply (rowEuclideanEquiv r n).injective
  ext i j
  change
    blockIsometry U.symm (blockIsometry U x) (variableIndex i j) =
      x (variableIndex i j)
  rw [blockIsometry_apply]
  have hrow :
      WithLp.toLp 2
        (fun k : Fin n => blockIsometry U x (variableIndex i k)) =
        U (WithLp.toLp 2 (fun k : Fin n => x (variableIndex i k))) := by
    ext k
    exact blockIsometry_apply U x i k
  rw [hrow, U.symm_apply_apply]

theorem polynomialAction_symm_apply_apply {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : PolynomialSpace r n) :
    polynomialAction U.symm (polynomialAction U p) = p := by
  have hcomp :=
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_comp
      (blockIsometry (r := r) U.symm) (blockIsometry (r := r) U)
  have hisometry :
      (blockIsometry (r := r) U).trans (blockIsometry U.symm) =
        LinearIsometryEquiv.refl ℝ
          (SpherePacking.Euclidean ((r + 1) * n)) := by
    apply DFunLike.ext _ _
    intro x
    exact blockIsometry_symm_apply_apply U x
  rw [hisometry,
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_refl]
    at hcomp
  exact DFunLike.congr_fun hcomp p

set_option maxHeartbeats 600000 in

def youngOrthogonalLinearEquiv {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam ≃ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam where
  toFun p := ⟨polynomialAction U p,
    polynomialAction_mem_harmonicYoungSubmodule U lam p.property⟩
  invFun p := ⟨polynomialAction U.symm p,
    polynomialAction_mem_harmonicYoungSubmodule U.symm lam p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact polynomialAction_symm_apply_apply U (p : PolynomialSpace r n)
  right_inv p := by
    apply Subtype.ext
    simpa using
      polynomialAction_symm_apply_apply U.symm (p : PolynomialSpace r n)
  map_add' p q := by
    apply Subtype.ext
    exact map_add (polynomialAction U)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (polynomialAction U) c (p : PolynomialSpace r n)

def youngOrthogonalIsometry {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) lam :=
  (youngOrthogonalLinearEquiv U lam).isometryOfInner
    (fun p q => young_polynomialAction_inner U lam p q
      (youngOrthogonalLinearEquiv U lam p)
      (youngOrthogonalLinearEquiv U lam q) rfl rfl)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def youngCoefficientRange {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i)) :=
  LinearMap.range (youngCoefficientEmbedding lam)

def youngProjection {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam :=
  LinearMap.linearProjOfIsCompl
    (youngCoefficientRange lam)ᗮ
    (youngCoefficientEmbedding lam)
    (youngCoefficientEmbedding_injective lam)
    (youngCoefficientRange lam).isCompl_orthogonal

@[simp] theorem youngProjection_coefficientEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    youngProjection lam (youngCoefficientEmbedding lam p) = p := by
  exact LinearMap.linearProjOfIsCompl_apply_left
    (youngCoefficientRange lam)ᗮ
    (youngCoefficientEmbedding lam)
    (youngCoefficientEmbedding_injective lam)
    (youngCoefficientRange lam).isCompl_orthogonal p

def youngHomogeneousProjection {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    SpherePacking.Fischer.Homogeneous
        ((r + 1) * n) (∑ i, lam i) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam :=
  (youngProjection lam).comp
    (SpherePacking.Fischer.coefficientEmbedding
      ((r + 1) * n) (∑ i, lam i))

def rowAxisHomogeneous {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ j, mu j) :=
  LinearMap.codRestrict
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ j, mu j))
    ((LinearMap.mulLeft ℝ
      (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v))).comp
        (harmonicYoungSubmodule lam).subtype)
    (fun p => by
      change
        (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v) *
          (p : PolynomialSpace r n)).IsHomogeneous (∑ j, mu j)
      rw [hdeg]
      simpa [Nat.add_comm] using
        (SpherePacking.axisPolynomial_isHomogeneous
          (rowVector i v)).mul p.property.1)

def projectedCoordinateRaise {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu :=
  (youngHomogeneousProjection mu).comp
    (rowAxisHomogeneous mu lam hdeg i v)

def rowDirectionalHomogeneous {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ j, mu j) :=
  LinearMap.codRestrict
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ j, mu j))
    ((rowDirectionalDerivative r n i v).comp
      (harmonicYoungSubmodule lam).subtype)
    (fun p => by
      change
        (SpherePacking.directionalDerivative ((r + 1) * n)
          (rowVector i v) (p : PolynomialSpace r n)).IsHomogeneous
            (∑ j, mu j)
      have hp := SpherePacking.directionalDerivative_isHomogeneous
        (rowVector i v) p.property.1
      rw [hdeg] at hp
      simpa using hp)

def projectedCoordinateLower {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu :=
  (youngHomogeneousProjection mu).comp
    (rowDirectionalHomogeneous mu lam hdeg i v)

def youngCoefficientIsometry {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗᵢ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (youngCoefficientEmbedding lam).isometryOfInner (fun _ _ => rfl)

theorem youngProjection_residual_orthogonal {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.CoefficientSpace
      ((r + 1) * n) (∑ i, lam i)) :
    v - youngCoefficientEmbedding lam (youngProjection lam v) ∈
      (youngCoefficientRange lam)ᗮ := by
  rw [← LinearMap.ker_linearProjOfIsCompl
    (youngCoefficientRange lam)ᗮ
    (youngCoefficientEmbedding lam)
    (youngCoefficientEmbedding_injective lam)
    (youngCoefficientRange lam).isCompl_orthogonal]
  change youngProjection lam
    (v - youngCoefficientEmbedding lam (youngProjection lam v)) = 0
  rw [map_sub, youngProjection_coefficientEmbedding, sub_self]

theorem youngProjection_inner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.CoefficientSpace
      ((r + 1) * n) (∑ i, lam i))
    (p : HarmonicYoungSpace (n := n) lam) :
    ⟪youngProjection lam v, p⟫_ℝ =
      ⟪v, youngCoefficientIsometry lam p⟫_ℝ := by
  have horth :=
    (Submodule.mem_orthogonal' (youngCoefficientRange lam) _).mp
      (youngProjection_residual_orthogonal lam v)
      (youngCoefficientEmbedding lam p)
      ⟨p, rfl⟩
  rw [inner_sub_left] at horth
  have hisometry :=
    (youngCoefficientIsometry lam).inner_map_map
      (youngProjection lam v) p
  change
    ⟪youngProjection lam v, p⟫_ℝ =
      ⟪v, youngCoefficientEmbedding lam p⟫_ℝ
  change
    ⟪youngCoefficientEmbedding lam (youngProjection lam v),
      youngCoefficientEmbedding lam p⟫_ℝ =
        ⟪youngProjection lam v, p⟫_ℝ at hisometry
  linarith

theorem youngHomogeneousProjection_inner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i))
    (p : HarmonicYoungSpace (n := n) lam) :
    ⟪youngHomogeneousProjection lam v, p⟫_ℝ =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (v : PolynomialSpace r n) (p : PolynomialSpace r n) := by
  change
    ⟪youngProjection lam
        (SpherePacking.Fischer.coefficientEmbedding
          ((r + 1) * n) (∑ i, lam i) v), p⟫_ℝ = _
  rw [youngProjection_inner]
  change
    SpherePacking.Fischer.homogeneousInner
      ((r + 1) * n) (∑ i, lam i)
      v (youngHomogeneousEmbedding lam p) = _
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i) v (youngHomogeneousEmbedding lam p)

def youngHomogeneousAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (k : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) k →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) k where
  toFun p := ⟨polynomialAction U p,
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_isHomogeneous
      (blockIsometry (r := r) U) p p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (polynomialAction U)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (polynomialAction U) c (p : PolynomialSpace r n)

theorem youngHomogeneousProjection_equivariant {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i)) :
    youngHomogeneousProjection lam
        (youngHomogeneousAction U (∑ i, lam i) v) =
      youngOrthogonalIsometry U lam (youngHomogeneousProjection lam v) := by
  apply ext_inner_right ℝ
  intro p
  let q := youngOrthogonalIsometry U.symm lam p
  have hq : youngOrthogonalIsometry U lam q = p := by
    apply Subtype.ext
    change
      polynomialAction U
        (polynomialAction U.symm (p : PolynomialSpace r n)) =
          (p : PolynomialSpace r n)
    simpa [q] using
      polynomialAction_symm_apply_apply U.symm
        (p : PolynomialSpace r n)
  calc
    ⟪youngHomogeneousProjection lam
        (youngHomogeneousAction U (∑ i, lam i) v), p⟫_ℝ =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polynomialAction U (v : PolynomialSpace r n))
        (p : PolynomialSpace r n) :=
      youngHomogeneousProjection_inner lam
        (youngHomogeneousAction U (∑ i, lam i) v) p
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polynomialAction U (v : PolynomialSpace r n))
        (polynomialAction U (q : PolynomialSpace r n)) := by
      have hp : (p : PolynomialSpace r n) =
          polynomialAction U (q : PolynomialSpace r n) :=
        (congrArg (fun z : HarmonicYoungSpace (n := n) lam =>
          (z : PolynomialSpace r n)) hq).symm
      rw [hp]
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (v : PolynomialSpace r n) (q : PolynomialSpace r n) :=
      MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialInner_polynomialMap
        (blockIsometry (r := r) U)
        (v : PolynomialSpace r n) (q : PolynomialSpace r n)
    _ = ⟪youngHomogeneousProjection lam v, q⟫_ℝ :=
      (youngHomogeneousProjection_inner lam v q).symm
    _ = ⟪youngOrthogonalIsometry U lam
          (youngHomogeneousProjection lam v), p⟫_ℝ := by
      calc
        ⟪youngHomogeneousProjection lam v, q⟫_ℝ =
            ⟪youngOrthogonalIsometry U lam
                (youngHomogeneousProjection lam v),
              youngOrthogonalIsometry U lam q⟫_ℝ :=
          ((youngOrthogonalIsometry U lam).inner_map_map
            (youngHomogeneousProjection lam v) q).symm
        _ = ⟪youngOrthogonalIsometry U lam
            (youngHomogeneousProjection lam v), p⟫_ℝ := by rw [hq]

theorem projectedCoordinateRaise_inner {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam)
    (q : HarmonicYoungSpace (n := n) mu) :
    ⟪projectedCoordinateRaise mu lam hdeg i v p, q⟫_ℝ =
      ⟪p, projectedCoordinateLower lam mu hdeg i v q⟫_ℝ := by
  unfold projectedCoordinateRaise projectedCoordinateLower
  change
    ⟪youngHomogeneousProjection mu (rowAxisHomogeneous mu lam hdeg i v p),
      q⟫_ℝ =
      ⟪p, youngHomogeneousProjection lam
        (rowDirectionalHomogeneous lam mu hdeg i v q)⟫_ℝ
  calc
    ⟪youngHomogeneousProjection mu
          (rowAxisHomogeneous mu lam hdeg i v p), q⟫_ℝ =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v) *
            (p : PolynomialSpace r n))
          (q : PolynomialSpace r n) :=
      youngHomogeneousProjection_inner mu
        (rowAxisHomogeneous mu lam hdeg i v p) q
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (SpherePacking.directionalDerivative ((r + 1) * n)
            (rowVector i v) (q : PolynomialSpace r n)) :=
      SpherePacking.Fischer.polynomialInner_axis_directional
        ((r + 1) * n) (rowVector i v)
        (p : PolynomialSpace r n) (q : PolynomialSpace r n)
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (SpherePacking.directionalDerivative ((r + 1) * n)
            (rowVector i v) (q : PolynomialSpace r n))
          (p : PolynomialSpace r n) :=
      SpherePacking.Fischer.polynomialInner_comm _ _ _
    _ = ⟪youngHomogeneousProjection lam
          (rowDirectionalHomogeneous lam mu hdeg i v q), p⟫_ℝ :=
      (youngHomogeneousProjection_inner lam
        (rowDirectionalHomogeneous lam mu hdeg i v q) p).symm
    _ = ⟪p, youngHomogeneousProjection lam
          (rowDirectionalHomogeneous lam mu hdeg i v q)⟫_ℝ :=
      real_inner_comm p _

theorem projectedCoordinateRaise_equivariant {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateRaise mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p) =
      youngOrthogonalIsometry U mu
        (projectedCoordinateRaise mu lam hdeg i v p) := by
  unfold projectedCoordinateRaise
  change
    youngHomogeneousProjection mu
      (rowAxisHomogeneous mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p)) =
      youngOrthogonalIsometry U mu
        (youngHomogeneousProjection mu
          (rowAxisHomogeneous mu lam hdeg i v p))
  rw [← youngHomogeneousProjection_equivariant U mu]
  congr 1
  apply Subtype.ext
  change
    SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i (U v)) *
        polynomialAction U (p : PolynomialSpace r n) =
      polynomialAction U
        (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v) *
          (p : PolynomialSpace r n))
  rw [map_mul]
  congr 1
  change
    SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i (U v)) =
      MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
        (blockIsometry (r := r) U)
        (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v))
  rw [MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_axisPolynomial,
    blockIsometry_rowVector]

theorem projectedCoordinateLower_equivariant {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateLower mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p) =
      youngOrthogonalIsometry U mu
        (projectedCoordinateLower mu lam hdeg i v p) := by
  unfold projectedCoordinateLower
  change
    youngHomogeneousProjection mu
      (rowDirectionalHomogeneous mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p)) =
      youngOrthogonalIsometry U mu
        (youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg i v p))
  rw [← youngHomogeneousProjection_equivariant U mu]
  congr 1
  apply Subtype.ext
  exact rowDirectionalDerivative_polynomialAction U i v
    (p : PolynomialSpace r n)

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Nat Topology

namespace HigherHierarchy.Weyl

def tailLength (n r : ℕ) (i : Fin (r + 1)) : ℕ :=
  n - i.val - r - 3

def rowTail {r : ℕ} (i : Fin (r + 1)) : ℕ :=
  r - i.val

def rowFactor {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : ℝ :=
  ((2 * (lam i : ℝ) + (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)) /
      ((n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ))) *
    (((lam i + tailLength n r i).factorial : ℝ) /
      ((tailLength n r i).factorial : ℝ)) *
    (((rowTail i).factorial : ℝ) /
      ((lam i + rowTail i).factorial : ℝ))

def pairFactor {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) : ℝ :=
  (((lam i : ℝ) - (lam j : ℝ) + (j.val : ℝ) - (i.val : ℝ)) /
      ((j.val : ℝ) - (i.val : ℝ))) *
    (((lam i : ℝ) + (lam j : ℝ) + (n : ℝ) -
        (i.val : ℝ) - (j.val : ℝ) - 2) /
      ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2))

def dimension {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℝ :=
  (∏ i, rowFactor n lam i) *
    ∏ i, ∏ j, if i < j then pairFactor n lam i j else 1

theorem linearDenominator_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (i : Fin (r + 1)) :
    0 < (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ) := by
  have hi : i.val ≤ r := by omega
  have hnat : 2 * (i.val + 1) < n := by omega
  apply sub_pos.mpr
  exact_mod_cast hnat

theorem rowFactor_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : 0 < rowFactor n lam i := by
  unfold rowFactor
  apply mul_pos
  · apply mul_pos
    · apply div_pos
      · have h := linearDenominator_pos hn i
        have hlam : 0 ≤ (lam i : ℝ) := Nat.cast_nonneg _
        linarith
      · exact linearDenominator_pos hn i
    · positivity
  · positivity

theorem differenceNumerator_pos {r : ℕ}
    {lam : Fin (r + 1) → ℕ} (hlam : Antitone lam)
    {i j : Fin (r + 1)} (hij : i < j) :
    0 < (lam i : ℝ) - (lam j : ℝ) + (j.val : ℝ) - (i.val : ℝ) := by
  have hweights : (lam j : ℝ) ≤ (lam i : ℝ) := by
    exact_mod_cast hlam hij.le
  have hindices : (i.val : ℝ) < (j.val : ℝ) := by
    exact_mod_cast hij
  linarith

theorem sumDenominator_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (i j : Fin (r + 1)) :
    0 < (n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2 := by
  have hi : i.val ≤ r := by omega
  have hj : j.val ≤ r := by omega
  have hnat : i.val + j.val + 2 < n := by omega
  have hcast : (i.val : ℝ) + (j.val : ℝ) + 2 < (n : ℝ) := by
    exact_mod_cast hnat
  linarith

theorem pairFactor_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    {lam : Fin (r + 1) → ℕ} (hlam : Antitone lam)
    {i j : Fin (r + 1)} (hij : i < j) :
    0 < pairFactor n lam i j := by
  unfold pairFactor
  apply mul_pos
  · apply div_pos (differenceNumerator_pos hlam hij)
    have hindices : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast hij
    linarith
  · apply div_pos
    · have hden := sumDenominator_pos hn i j
      have hi : 0 ≤ (lam i : ℝ) := Nat.cast_nonneg _
      have hj : 0 ≤ (lam j : ℝ) := Nat.cast_nonneg _
      linarith
    · exact sumDenominator_pos hn i j

theorem dimension_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    {lam : Fin (r + 1) → ℕ} (hlam : Antitone lam) :
    0 < dimension n lam := by
  unfold dimension
  apply mul_pos
  · exact Finset.prod_pos fun i _ => rowFactor_pos hn lam i
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    split_ifs with h
    · exact pairFactor_pos hn hlam h
    · norm_num

theorem rowFactor_eq_binomial {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    rowFactor n lam i =
      ((2 * (lam i : ℝ) + (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)) /
          ((n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ))) *
        (((lam i + tailLength n r i).choose (lam i) : ℝ) /
          ((lam i + rowTail i).choose (lam i) : ℝ)) := by
  unfold rowFactor
  rw [Nat.cast_add_choose ℝ, Nat.cast_add_choose ℝ]
  have hlam : ((lam i).factorial : ℝ) ≠ 0 := by positivity
  have ht : ((tailLength n r i).factorial : ℝ) ≠ 0 := by positivity
  have hr : ((rowTail i).factorial : ℝ) ≠ 0 := by positivity
  have hlt : ((lam i + tailLength n r i).factorial : ℝ) ≠ 0 := by positivity
  have hlr : ((lam i + rowTail i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem rowFactor_update_succ_self {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (ell : Fin (r + 1)) :
    rowFactor n (Function.update lam ell (lam ell + 1)) ell =
      rowFactor n lam ell *
        ((2 * (lam ell : ℝ) + (n : ℝ) -
            2 * ((ell.val + 1 : ℕ) : ℝ) + 2) /
          (2 * (lam ell : ℝ) + (n : ℝ) -
            2 * ((ell.val + 1 : ℕ) : ℝ))) *
        (((lam ell : ℝ) + (tailLength n r ell : ℝ) + 1) /
          ((lam ell : ℝ) + (rowTail ell : ℝ) + 1)) := by
  have hlinear :
      (2 * (lam ell : ℝ) + (n : ℝ) -
        2 * ((ell.val + 1 : ℕ) : ℝ)) ≠ 0 := by
    have hd := linearDenominator_pos hn ell
    have hl : 0 ≤ (lam ell : ℝ) := Nat.cast_nonneg _
    linarith
  have hden := (linearDenominator_pos hn ell).ne'
  have hden' : (n : ℝ) - 2 * ((ell.val : ℝ) + 1) ≠ 0 := by
    simpa using hden
  have hlinear' :
      2 * (lam ell : ℝ) + (n : ℝ) -
        2 * ((ell.val : ℝ) + 1) ≠ 0 := by
    simpa using hlinear
  have htail : ((tailLength n r ell).factorial : ℝ) ≠ 0 := by positivity
  have hrow : ((rowTail ell).factorial : ℝ) ≠ 0 := by positivity
  have hbig : ((lam ell + tailLength n r ell).factorial : ℝ) ≠ 0 := by positivity
  have hsmall : ((lam ell + rowTail ell).factorial : ℝ) ≠ 0 := by positivity
  have hsmalllin : (lam ell : ℝ) + (rowTail ell : ℝ) + 1 ≠ 0 := by
    have hl : 0 ≤ (lam ell : ℝ) := Nat.cast_nonneg _
    have hr : 0 ≤ (rowTail ell : ℝ) := Nat.cast_nonneg _
    linarith
  have hargbig :
      lam ell + 1 + tailLength n r ell =
        (lam ell + tailLength n r ell) + 1 := by omega
  have hargsmall :
      lam ell + 1 + rowTail ell = (lam ell + rowTail ell) + 1 := by omega
  unfold rowFactor
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one,
    hargbig, hargsmall, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hden, hlinear, hden', hlinear', htail, hrow, hbig,
    hsmall, hsmalllin]; ring

theorem rowFactor_update_succ_ne {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ell i : Fin (r + 1))
    (h : i ≠ ell) :
    rowFactor n (Function.update lam ell (lam ell + 1)) i =
      rowFactor n lam i := by
  unfold rowFactor
  rw [Function.update_of_ne h]

theorem tendsto_log_linear_div {x : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hx : Tendsto (fun n : ℕ => x n / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.log (x n) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlog :
      Tendsto (fun n : ℕ => Real.log (x n / (n : ℝ)))
        atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hx
  have hratio := hlog.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsum := hratio.add SpherePacking.tendsto_log_natCast_div_natCast
  have heq :
      (fun n : ℕ =>
        Real.log (x n / (n : ℝ)) * (n : ℝ)⁻¹ +
          Real.log (n : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (x n) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hx.eventually (Ioi_mem_nhds hc)] with n hn hxn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hxn' : x n / (n : ℝ) ≠ 0 := hxn.ne'
    rw [← div_eq_mul_inv, ← add_div,
      ← Real.log_mul hxn' hn', div_mul_cancel₀ _ hn']
  simpa using hsum.congr' heq

theorem tendsto_log_fixedTail_choose_div
    (k : ℕ → ℕ) (c : ℕ) {a : ℝ} (ha : 0 < a)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((k n + c).choose (k n) : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hplus :
      Tendsto (fun n : ℕ => ((k n + c : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 a) := by
    have h := hk.add (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
    simpa [Nat.cast_add, add_div] using h
  have hlog :
      Tendsto
        (fun n : ℕ => (c : ℝ) *
          (Real.log ((k n + c : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa using (tendsto_log_linear_div ha hplus).const_mul (c : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hlog
  · apply Eventually.of_forall
    intro n
    apply div_nonneg
    · apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt (Nat.choose_pos (by omega : k n ≤ k n + c)))
    · exact Nat.cast_nonneg n
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hchoose :
        (k n + c).choose (k n) = (k n + c).choose c :=
      Nat.choose_symm_add
    have hbound :
        ((k n + c).choose (k n) : ℝ) ≤
          (((k n + c : ℕ) ^ c : ℕ) : ℝ) := by
      rw [hchoose]
      exact_mod_cast Nat.choose_le_pow (k n + c) c
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hpos : 0 < ((k n + c).choose (k n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k n ≤ k n + c)
    calc
      Real.log (((k n + c).choose (k n) : ℝ)) ≤
          Real.log ((((k n + c : ℕ) ^ c : ℕ) : ℝ)) :=
        Real.log_le_log hpos hbound
      _ = (c : ℝ) * Real.log ((k n + c : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_pow]

theorem tendsto_tailLength_ratio (r : ℕ) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => (tailLength n r i : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  have h := SpherePacking.tendsto_nat_sequence_sub_cast_div
    (fun n : ℕ => n) (i.val + r + 3) 1 tendsto_id
    SpherePacking.tendsto_natCast_div_self
  refine h.congr' (Eventually.of_forall fun n => ?_)
  congr 2
  unfold tailLength
  omega

theorem tendsto_log_rowBinomial_div
    {r : ℕ} (i : Fin (r + 1))
    (k : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (hkTop : Tendsto k atTop atTop)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((k n + tailLength n r i).choose (k n) : ℝ)) /
          (n : ℝ))
      atTop
      (𝓝 ((1 + a) * Real.log (1 + a) - a * Real.log a)) := by
  have htailTop : Tendsto (fun n : ℕ => tailLength n r i) atTop atTop := by
    have h := (tendsto_sub_atTop_nat (i.val + r + 3)).comp tendsto_id
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change n - (i.val + r + 3) = tailLength n r i
    unfold tailLength
    omega
  have h := SpherePacking.tendsto_log_add_choose_div
    k (fun n : ℕ => tailLength n r i) a 1 hkTop htailTop hk
    (tendsto_tailLength_ratio r i) ha (by norm_num)
  simpa [Real.log_one, add_comm] using h

theorem tendsto_linearRowFactor
    (k : ℕ → ℕ) (c : ℕ) {a : ℝ}
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ =>
        (2 * (k n : ℝ) + (n : ℝ) - (c : ℝ)) /
          ((n : ℝ) - (c : ℝ)))
      atTop (𝓝 (2 * a + 1)) := by
  have hone := SpherePacking.tendsto_natCast_div_self
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
  have hnum := ((hk.const_mul 2).add hone).sub hconst
  have hden := hone.sub hconst
  have hratio := hnum.div hden (by norm_num)
  have heq :
      (fun n : ℕ =>
        (2 * ((k n : ℝ) / (n : ℝ)) + (n : ℝ) / (n : ℝ) -
            (c : ℝ) / (n : ℝ)) /
          ((n : ℝ) / (n : ℝ) - (c : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ =>
        (2 * (k n : ℝ) + (n : ℝ) - (c : ℝ)) /
          ((n : ℝ) - (c : ℝ))) := by
    filter_upwards [eventually_gt_atTop c] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le c) hn))
    have hnc : (n : ℝ) - (c : ℝ) ≠ 0 := by
      have h : (c : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  simpa using hratio.congr' heq

theorem tendsto_log_rowFactor_div
    {r : ℕ} (i : Fin (r + 1))
    (lam : ℕ → Fin (r + 1) → ℕ) {a : ℝ} (ha : 0 < a)
    (hlamTop : Tendsto (fun n : ℕ => lam n i) atTop atTop)
    (hlam : Tendsto
      (fun n : ℕ => (lam n i : ℝ) / (n : ℝ)) atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ => Real.log (rowFactor n (lam n) i) / (n : ℝ))
      atTop
      (𝓝 ((1 + a) * Real.log (1 + a) - a * Real.log a)) := by
  have hlin := tendsto_linearRowFactor
    (fun n : ℕ => lam n i) (2 * (i.val + 1)) hlam
  have hlinlog :
      Tendsto
        (fun n : ℕ =>
          Real.log
            ((2 * (lam n i : ℝ) + (n : ℝ) -
                ((2 * (i.val + 1) : ℕ) : ℝ)) /
              ((n : ℝ) - ((2 * (i.val + 1) : ℕ) : ℝ))) /
            (n : ℝ))
        atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log
      (by positivity : 2 * a + 1 ≠ 0)).tendsto.comp hlin
    simpa [div_eq_mul_inv] using
      hlog.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbig := tendsto_log_rowBinomial_div i
    (fun n : ℕ => lam n i) ha hlamTop hlam
  have hsmall := tendsto_log_fixedTail_choose_div
    (fun n : ℕ => lam n i) (rowTail i) ha hlam
  have hsum := (hlinlog.add hbig).sub hsmall
  have heq :
      (fun n : ℕ =>
        (Real.log
            ((2 * (lam n i : ℝ) + (n : ℝ) -
                ((2 * (i.val + 1) : ℕ) : ℝ)) /
              ((n : ℝ) - ((2 * (i.val + 1) : ℕ) : ℝ))) /
            (n : ℝ) +
          Real.log
            (((lam n i + tailLength n r i).choose (lam n i) : ℝ)) /
              (n : ℝ)) -
          Real.log
            (((lam n i + rowTail i).choose (lam n i) : ℝ)) /
              (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (rowFactor n (lam n) i) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 * r + 4)] with n hn
    rw [rowFactor_eq_binomial]
    have hlinpos :
        0 <
          (2 * (lam n i : ℝ) + (n : ℝ) -
              ((2 * (i.val + 1) : ℕ) : ℝ)) /
            ((n : ℝ) - ((2 * (i.val + 1) : ℕ) : ℝ)) := by
      have hden := linearDenominator_pos hn i
      apply div_pos
      · have hlam' : 0 ≤ (lam n i : ℝ) := Nat.cast_nonneg _
        push_cast
        push_cast at hden
        linarith
      · simpa using hden
    have hbigpos :
        0 < ((lam n i + tailLength n r i).choose (lam n i) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : lam n i ≤ lam n i + tailLength n r i)
    have hsmallpos :
        0 < ((lam n i + rowTail i).choose (lam n i) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : lam n i ≤ lam n i + rowTail i)
    push_cast at hlinpos
    push_cast
    rw [Real.log_mul hlinpos.ne' (div_ne_zero hbigpos.ne' hsmallpos.ne'),
      Real.log_div hbigpos.ne' hsmallpos.ne']
    ring
  simpa using hsum.congr' heq

theorem tendsto_log_pairFactor_div
    {r : ℕ} (i j : Fin (r + 1)) (hij : i < j)
    (lam : ℕ → Fin (r + 1) → ℕ)
    {aᵢ aⱼ : ℝ} (haᵢ : 0 < aᵢ) (haⱼ : 0 < aⱼ)
    (hsep : aⱼ < aᵢ)
    (hi : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 aᵢ))
    (hj : Tendsto (fun n : ℕ => (lam n j : ℝ) / (n : ℝ))
      atTop (𝓝 aⱼ)) :
    Tendsto (fun n : ℕ => Real.log (pairFactor n (lam n) i j) / (n : ℝ))
      atTop (𝓝 0) := by
  have hd : 0 < (j.val : ℝ) - (i.val : ℝ) := by
    have h : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  have hconst :=
    tendsto_const_div_atTop_nhds_zero_nat ((j.val : ℝ) - (i.val : ℝ))
  have hdiffscaled := ((hi.sub hj).add hconst).div_const
    ((j.val : ℝ) - (i.val : ℝ))
  simp only [add_zero] at hdiffscaled
  have hdiff :
      Tendsto
        (fun n : ℕ =>
          (((lam n i : ℝ) - (lam n j : ℝ) +
              (j.val : ℝ) - (i.val : ℝ)) /
            ((j.val : ℝ) - (i.val : ℝ))) / (n : ℝ))
        atTop
        (𝓝 ((aᵢ - aⱼ) / ((j.val : ℝ) - (i.val : ℝ)))) := by
    refine hdiffscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp; ring
  have hdiffLog := tendsto_log_linear_div
    (div_pos (sub_pos.mpr hsep) hd) hdiff
  have hone := SpherePacking.tendsto_natCast_div_self
  have hshift :=
    tendsto_const_div_atTop_nhds_zero_nat
      ((i.val : ℝ) + (j.val : ℝ) + 2)
  have hsumScaled := (((hi.add hj).add hone).sub hshift).div
    (hone.sub hshift) (by norm_num)
  simp only [sub_zero, div_one] at hsumScaled
  have hsum :
      Tendsto
        (fun n : ℕ =>
          ((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
              (i.val : ℝ) - (j.val : ℝ) - 2) /
            ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2))
        atTop (𝓝 (aᵢ + aⱼ + 1)) := by
    refine hsumScaled.congr' ?_
    filter_upwards [eventually_gt_atTop (i.val + j.val + 2)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (show 0 < n by omega)
    change
      (((lam n i : ℝ) / (n : ℝ) +
          (lam n j : ℝ) / (n : ℝ) + (n : ℝ) / (n : ℝ) -
          ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ)) /
        ((n : ℝ) / (n : ℝ) -
          ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ))) = _
    have hnum :
        (lam n i : ℝ) / (n : ℝ) +
            (lam n j : ℝ) / (n : ℝ) + (n : ℝ) / (n : ℝ) -
            ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ) =
          ((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
            ((i.val : ℝ) + (j.val : ℝ) + 2)) / (n : ℝ) := by
      ring
    have hden :
        (n : ℝ) / (n : ℝ) -
            ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ) =
          ((n : ℝ) - ((i.val : ℝ) + (j.val : ℝ) + 2)) / (n : ℝ) := by
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hn']
    ring
  have hsumLog :
      Tendsto
        (fun n : ℕ =>
          Real.log
            (((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
                (i.val : ℝ) - (j.val : ℝ) - 2) /
              ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2)) /
            (n : ℝ))
        atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log
      (by positivity : aᵢ + aⱼ + 1 ≠ 0)).tendsto.comp hsum
    simpa [div_eq_mul_inv] using
      hlog.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htotal := hdiffLog.add hsumLog
  have heq :
      (fun n : ℕ =>
        Real.log
            (((lam n i : ℝ) - (lam n j : ℝ) +
                (j.val : ℝ) - (i.val : ℝ)) /
              ((j.val : ℝ) - (i.val : ℝ))) / (n : ℝ) +
          Real.log
            (((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
                (i.val : ℝ) - (j.val : ℝ) - 2) /
              ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2)) /
            (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ =>
        Real.log (pairFactor n (lam n) i j) / (n : ℝ)) := by
    filter_upwards [
      hdiff.eventually (Ioi_mem_nhds
        (div_pos (sub_pos.mpr hsep) hd)),
      hsum.eventually (Ioi_mem_nhds
        (by positivity : 0 < aᵢ + aⱼ + 1)),
      eventually_gt_atTop (0 : ℕ)] with n hfirst hsecond hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hfirst' :
        0 <
          ((lam n i : ℝ) - (lam n j : ℝ) +
              (j.val : ℝ) - (i.val : ℝ)) /
            ((j.val : ℝ) - (i.val : ℝ)) :=
      (div_pos_iff_of_pos_right hn').mp hfirst
    unfold pairFactor
    rw [Real.log_mul hfirst'.ne' hsecond.ne']
    ring
  simpa using htotal.congr' heq

theorem tendsto_log_dimension_div
    {r : ℕ} (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i)
    (hanti : StrictAnti a)
    (hdominant : ∀ n, Antitone (lam n))
    (hTop : ∀ i, Tendsto (fun n : ℕ => lam n i) atTop atTop)
    (hlim : ∀ i,
      Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
        atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ => Real.log (dimension n (lam n)) / (n : ℝ))
      atTop
      (𝓝 (∑ i : Fin (r + 1),
        ((1 + a i) * Real.log (1 + a i) - a i * Real.log (a i)))) := by
  have hrows :
      Tendsto
        (fun n : ℕ =>
          ∑ i : Fin (r + 1), Real.log (rowFactor n (lam n) i) / (n : ℝ))
        atTop
        (𝓝 (∑ i : Fin (r + 1),
          ((1 + a i) * Real.log (1 + a i) - a i * Real.log (a i)))) := by
    exact tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_log_rowFactor_div i lam (ha i) (hTop i) (hlim i)
  have hpair (i j : Fin (r + 1)) :
      Tendsto
        (fun n : ℕ =>
          if i < j then Real.log (pairFactor n (lam n) i j) / (n : ℝ)
            else 0)
        atTop (𝓝 0) := by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      exact tendsto_log_pairFactor_div i j hij lam (ha i) (ha j)
        (hanti hij) (hlim i) (hlim j)
    · simp [hij]
  have hpairs :
      Tendsto
        (fun n : ℕ =>
          ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            if i < j then Real.log (pairFactor n (lam n) i j) / (n : ℝ)
              else 0)
        atTop (𝓝 0) := by
    simpa using
      (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => hpair i j)
  have hcombined := hrows.add hpairs
  have heq :
      (fun n : ℕ =>
        (∑ i : Fin (r + 1), Real.log (rowFactor n (lam n) i) / (n : ℝ)) +
          ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            if i < j then Real.log (pairFactor n (lam n) i j) / (n : ℝ)
              else 0) =ᶠ[atTop]
      (fun n : ℕ => Real.log (dimension n (lam n)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 * r + 4)] with n hn
    have hrow (i : Fin (r + 1)) : rowFactor n (lam n) i ≠ 0 :=
      (rowFactor_pos hn (lam n) i).ne'
    have hpair' (i j : Fin (r + 1)) :
        (if i < j then pairFactor n (lam n) i j else 1) ≠ 0 := by
      split_ifs with hij
      · exact (pairFactor_pos hn (hdominant n) hij).ne'
      · exact one_ne_zero
    have hinner (i : Fin (r + 1)) :
        (∏ j, if i < j then pairFactor n (lam n) i j else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hpair' i j
    have hrowprod : (∏ i, rowFactor n (lam n) i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hrow i
    have hpairprod :
        (∏ i, ∏ j, if i < j then pairFactor n (lam n) i j else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hinner i
    have hloginner (i : Fin (r + 1)) :
        Real.log (∏ j, if i < j then pairFactor n (lam n) i j else 1) =
          ∑ j, if i < j then Real.log (pairFactor n (lam n) i j) else 0 := by
      rw [Real.log_prod fun j _ => hpair' i j]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    unfold dimension
    rw [Real.log_mul hrowprod hpairprod,
      Real.log_prod fun i _ => hrow i,
      Real.log_prod fun i _ => hinner i]
    simp_rw [hloginner]
    rw [add_div]
    simp_rw [Finset.sum_div]
    simp only [ite_div, zero_div]

  simpa using hcombined.congr' heq

theorem tendsto_log_dimension_div_log_two
    {r : ℕ} (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i)
    (hanti : StrictAnti a)
    (hdominant : ∀ n, Antitone (lam n))
    (hTop : ∀ i, Tendsto (fun n : ℕ => lam n i) atTop atTop)
    (hlim : ∀ i,
      Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
        atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (dimension n (lam n)) / (n : ℝ)) / Real.log 2)
      atTop (𝓝 (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))) := by
  have h := (tendsto_log_dimension_div lam a ha hanti hdominant hTop hlim).div_const
    (Real.log 2)
  have hentropy :
      (∑ i : Fin (r + 1),
        ((1 + a i) * Real.log (1 + a i) - a i * Real.log (a i))) /
          Real.log 2 =
        ∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold MetricCodes.sphericalEntropy Real.logb
    ring
  rw [hentropy] at h
  exact h

def flooredWeight {r : ℕ} (a : Fin (r + 1) → ℝ) (n : ℕ)
    (i : Fin (r + 1)) : ℕ :=
  ⌊a i * (n : ℝ)⌋₊

theorem flooredWeight_antitone {r : ℕ}
    {a : Fin (r + 1) → ℝ} (ha : Antitone a) (n : ℕ) :
    Antitone (flooredWeight a n) := by
  intro i j hij
  unfold flooredWeight
  exact Nat.floor_mono
    (mul_le_mul_of_nonneg_right (ha hij) (Nat.cast_nonneg n))

end HigherHierarchy.Weyl

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherRepresentationGraph

abbrev AmbientWeight (r : ℕ) := Fin (r + 1) → ℕ

abbrev StabilizerWeight (r : ℕ) := Fin r → ℕ

def Interlaces {r : ℕ}
    (lam : AmbientWeight r) (μ : StabilizerWeight r) : Prop :=
  ∀ i : Fin r, μ i ≤ lam i.castSucc ∧ lam i.succ ≤ μ i

def StrictInterlaces {r : ℕ}
    (lam : AmbientWeight r) (μ : StabilizerWeight r) : Prop :=
  ∀ i : Fin r, μ i < lam i.castSucc ∧ lam i.succ < μ i

theorem StrictInterlaces.interlaces {r : ℕ}
    {lam : AmbientWeight r} {μ : StabilizerWeight r}
    (h : StrictInterlaces lam μ) : Interlaces lam μ := by
  intro i
  exact ⟨(h i).1.le, (h i).2.le⟩

theorem Interlaces.antitone_ambient {r : ℕ}
    {lam : AmbientWeight r} {μ : StabilizerWeight r}
    (h : Interlaces lam μ) : Antitone lam := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (h i).2.trans (h i).1

def raise {r : ℕ} (lam : AmbientWeight r)
    (i : Fin (r + 1)) : AmbientWeight r :=
  fun j => if j = i then lam j + 1 else lam j

def Adjacent {r : ℕ} (lam ν : AmbientWeight r) : Prop :=
  ∃ i : Fin (r + 1), ν = raise lam i ∨ lam = raise ν i

theorem Adjacent.symm {r : ℕ} {lam ν : AmbientWeight r}
    (h : Adjacent lam ν) : Adjacent ν lam := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

end HigherRepresentationGraph

end

noncomputable section

open scoped BigOperators InnerProductSpace TensorProduct

namespace MixedTensorRepresentations

abbrev Ambient (n : ℕ) := SpherePacking.Euclidean n

abbrev TensorSquare (n : ℕ) := Ambient n ⊗[ℝ] Ambient n

def alternatingSubmodule (n : ℕ) : Submodule ℝ (TensorSquare n) :=
  LinearMap.ker
    (LinearMap.id +
      (TensorProduct.comm ℝ (Ambient n) (Ambient n)).toLinearMap)

noncomputable instance alternatingSubmodule_innerProductSpace (n : ℕ) :
    InnerProductSpace ℝ (alternatingSubmodule n) :=
  Submodule.innerProductSpace _

open SpherePacking.HarmonicCoordinateOperators

end MixedTensorRepresentations

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace TwoRowYoungBidegreeDecomposition

open MetricCodes.Spherical.HigherHarmonicYoung

theorem coeff_X_mul_pderiv {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (a : σ) (d : σ →₀ ℕ) :
    (MvPolynomial.X a * MvPolynomial.pderiv a p).coeff d =
      d a • p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, mul_add, hp, hq, smul_add]
  | monomial m c =>
      rw [MvPolynomial.X_mul_pderiv_monomial,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst m
        rfl
      · simp

end TwoRowYoungBidegreeDecomposition

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.TwoRowYoungBidegreeDecomposition

def rowExponent {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) (i : Fin (r + 1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (variableIndex i j)

@[simp] theorem rowExponent_apply {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ)
    (i : Fin (r + 1)) (j : Fin n) :
    rowExponent d i j = d (variableIndex i j) := rfl

theorem rowExponent_degree {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) (i : Fin (r + 1)) :
    (rowExponent d i).degree =
      ∑ j : Fin n, d (variableIndex i j) := by
  rw [Finsupp.degree_eq_sum]
  rfl

theorem degree_eq_sum_rowExponent {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    d.degree = ∑ i : Fin (r + 1), (rowExponent d i).degree := by
  rw [Finsupp.degree_eq_sum]
  simp_rw [rowExponent_degree]
  have h := Equiv.sum_comp
    (finProdFinEquiv (m := r + 1) (n := n)) (fun k => d k)
  simpa [variableIndex, Fintype.sum_prod_type] using h.symm

theorem coeff_rowEuler {r n : ℕ}
    (p : PolynomialSpace r n) (i : Fin (r + 1))
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    (rowEuler r n i p).coeff d =
      (rowExponent d i).degree • p.coeff d := by
  rw [rowEuler_apply, MvPolynomial.coeff_sum]
  simp_rw [coeff_X_mul_pderiv]
  rw [Finset.sum_nsmul_assoc, rowExponent_degree]

theorem harmonicYoung_rowExponent_degree {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (p : HarmonicYoungSpace (n := n) lam)
    (d : Fin ((r + 1) * n) →₀ ℕ)
    (hd : (p : PolynomialSpace r n).coeff d ≠ 0)
    (i : Fin (r + 1)) :
    (rowExponent d i).degree = lam i := by
  have hrow :=
    ((mem_harmonicYoungSubmodule lam
      (p : PolynomialSpace r n)).mp p.property).2.1 i
  have hcoeff := congrArg ((fun p => AddMonoidAlgebra.coeff p d)) hrow
  rw [coeff_rowEuler, MvPolynomial.coeff_smul] at hcoeff
  have hmul :
      ((rowExponent d i).degree : ℝ) *
          (p : PolynomialSpace r n).coeff d =
        (lam i : ℝ) * (p : PolynomialSpace r n).coeff d := by
    simpa [nsmul_eq_mul] using hcoeff
  exact_mod_cast mul_right_cancel₀ hd hmul

def flattenRowExponents {r n : ℕ}
    (a : Fin (r + 1) → (Fin n →₀ ℕ)) :
    Fin ((r + 1) * n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    a ((finProdFinEquiv (m := r + 1) (n := n)).symm k).1
      ((finProdFinEquiv (m := r + 1) (n := n)).symm k).2

@[simp] theorem flattenRowExponents_apply {r n : ℕ}
    (a : Fin (r + 1) → (Fin n →₀ ℕ))
    (i : Fin (r + 1)) (j : Fin n) :
    flattenRowExponents a (variableIndex i j) = a i j := by
  change
    a ((finProdFinEquiv (m := r + 1) (n := n)).symm
        (variableIndex i j)).1
      ((finProdFinEquiv (m := r + 1) (n := n)).symm
        (variableIndex i j)).2 = a i j
  have hpair :
      (finProdFinEquiv (m := r + 1) (n := n)).symm
          (variableIndex i j) = (i, j) :=
    (finProdFinEquiv (m := r + 1) (n := n)).symm_apply_apply (i, j)
  rw [hpair]

@[simp] theorem rowExponent_flattenRowExponents {r n : ℕ}
    (a : Fin (r + 1) → (Fin n →₀ ℕ)) (i : Fin (r + 1)) :
    rowExponent (flattenRowExponents a) i = a i := by
  apply Finsupp.ext
  intro j
  exact flattenRowExponents_apply a i j

@[simp] theorem flattenRowExponents_rowExponent {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    flattenRowExponents (fun i => rowExponent d i) = d := by
  apply Finsupp.ext
  intro k
  let i := ((finProdFinEquiv (m := r + 1) (n := n)).symm k).1
  let j := ((finProdFinEquiv (m := r + 1) (n := n)).symm k).2
  have hk : variableIndex i j = k := by
    change
      finProdFinEquiv
        (((finProdFinEquiv (m := r + 1) (n := n)).symm k).1,
          ((finProdFinEquiv (m := r + 1) (n := n)).symm k).2) = k
    exact (finProdFinEquiv (m := r + 1) (n := n)).apply_symm_apply k
  rw [← hk]
  simp

theorem flattenRowExponents_injective {r n : ℕ} :
    Function.Injective
      (flattenRowExponents (r := r) (n := n)) := by
  intro a b hab
  funext i
  have hrow := congrArg (fun d => rowExponent d i) hab
  simpa using hrow

def rowDegreeFamilies {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Finset (Fin (r + 1) → (Fin n →₀ ℕ)) :=
  ((Finset.univ : Finset (Fin (r + 1))).pi
    (fun i => (Finset.univ : Finset (Fin n)).finsuppAntidiag (lam i))).image
      (fun f i => f i (Finset.mem_univ i))

theorem mem_rowDegreeFamilies {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → (Fin n →₀ ℕ)) :
    a ∈ rowDegreeFamilies lam ↔
      ∀ i : Fin (r + 1), (a i).degree = lam i := by
  unfold rowDegreeFamilies
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, hfa⟩ i
    have hi := Finset.mem_pi.mp hf i (Finset.mem_univ i)
    have hdegree :
        (f i (Finset.mem_univ i)).degree = lam i := by
      simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hi
    have hai := congrFun hfa i
    simpa [hai] using hdegree
  · intro ha
    let f : (i : Fin (r + 1)) →
        i ∈ (Finset.univ : Finset (Fin (r + 1))) → (Fin n →₀ ℕ) :=
      fun i _ => a i
    refine ⟨f, ?_, ?_⟩
    · apply Finset.mem_pi.mpr
      intro i _
      simpa [f, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
        using ha i
    · rfl

theorem card_rowDegreeFamilies {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    (rowDegreeFamilies (n := n) lam).card =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  unfold rowDegreeFamilies
  have hinj :
      Function.Injective
        (fun f : (i : Fin (r + 1)) →
            i ∈ (Finset.univ : Finset (Fin (r + 1))) →
              (Fin n →₀ ℕ) =>
          fun i => f i (Finset.mem_univ i)) := by
    intro f g h
    funext i hi
    exact congrFun h i
  rw [Finset.card_image_of_injective _ hinj, Finset.card_pi]
  simp [Finset.card_finsuppAntidiag_nat_eq_choose]

def youngMultihomogeneousExponents {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) :
    Finset (Fin ((r + 1) * n) →₀ ℕ) :=
  (rowDegreeFamilies (n := n) lam).image flattenRowExponents

theorem card_youngMultihomogeneousExponents {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    (youngMultihomogeneousExponents n lam).card =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  unfold youngMultihomogeneousExponents
  rw [Finset.card_image_of_injective _ flattenRowExponents_injective]
  exact card_rowDegreeFamilies lam

def youngMultihomogeneousSubmodule {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) : Submodule ℝ (PolynomialSpace r n) :=
  MvPolynomial.restrictSupport ℝ
    (youngMultihomogeneousExponents n lam :
      Set (Fin ((r + 1) * n) →₀ ℕ))

theorem finrank_youngMultihomogeneousSubmodule {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (youngMultihomogeneousSubmodule n lam) =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  change Module.finrank ℝ
    (MvPolynomial.restrictSupport ℝ
      (youngMultihomogeneousExponents n lam :
        Set (Fin ((r + 1) * n) →₀ ℕ))) = _
  rw [Module.finrank_eq_card_finset_basis
    (MvPolynomial.basisRestrictSupport ℝ
      (youngMultihomogeneousExponents n lam :
        Set (Fin ((r + 1) * n) →₀ ℕ)))]
  exact card_youngMultihomogeneousExponents lam

theorem harmonicYoung_mem_youngMultihomogeneousSubmodule {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    (p : PolynomialSpace r n) ∈
      youngMultihomogeneousSubmodule n lam := by
  change
    (p : PolynomialSpace r n).support ⊆
      youngMultihomogeneousExponents n lam
  intro d hd
  have hcoeff : (p : PolynomialSpace r n).coeff d ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hd
  unfold youngMultihomogeneousExponents
  rw [Finset.mem_image]
  refine ⟨fun i => rowExponent d i, ?_,
    flattenRowExponents_rowExponent d⟩
  apply (mem_rowDegreeFamilies lam _).2
  intro i
  exact harmonicYoung_rowExponent_degree lam p d hcoeff i

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

instance youngMultihomogeneousSubmodule_finiteDimensional
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    FiniteDimensional ℝ (youngMultihomogeneousSubmodule n lam) := by
  change FiniteDimensional ℝ
    (MvPolynomial.restrictSupport ℝ
      (↑(youngMultihomogeneousExponents n lam) :
        Set (Fin ((r + 1) * n) →₀ ℕ)))
  exact FiniteDimensional.of_finite_basis
    (MvPolynomial.basisRestrictSupport ℝ
      (↑(youngMultihomogeneousExponents n lam) :
        Set (Fin ((r + 1) * n) →₀ ℕ)))
    (Finset.finite_toSet _)

theorem youngMultihomogeneous_rowExponent_degree
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {p : PolynomialSpace r n}
    (hp : p ∈ youngMultihomogeneousSubmodule n lam)
    {d : Fin ((r + 1) * n) →₀ ℕ}
    (hd : p.coeff d ≠ 0) (i : Fin (r + 1)) :
    (rowExponent d i).degree = lam i := by
  change p.support ⊆ youngMultihomogeneousExponents n lam at hp
  have hd' : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
  have hfamily : d ∈ youngMultihomogeneousExponents n lam := hp hd'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hfamily
  simpa using (mem_rowDegreeFamilies lam a).mp ha i

theorem youngMultihomogeneous_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (i : Fin (r + 1)) :
    rowEuler r n i (p : PolynomialSpace r n) =
      (lam i : ℝ) • (p : PolynomialSpace r n) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_rowEuler, MvPolynomial.coeff_smul]
  by_cases hd : (p : PolynomialSpace r n).coeff d = 0
  · simp [hd]
  · rw [youngMultihomogeneous_rowExponent_degree lam p.property hd i]
    simp [nsmul_eq_mul]

theorem youngMultihomogeneous_isHomogeneous
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam) :
    (p : PolynomialSpace r n).IsHomogeneous (∑ i, lam i) := by
  intro d hd
  have hdegree : d.degree = ∑ i : Fin (r + 1), lam i := by
    rw [degree_eq_sum_rowExponent d]
    apply Finset.sum_congr rfl
    intro i _
    exact youngMultihomogeneous_rowExponent_degree lam p.property hd i
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hdegree

#print axioms youngMultihomogeneous_isHomogeneous

end

end HigherHarmonicYoung

end Spherical
end MetricCodes

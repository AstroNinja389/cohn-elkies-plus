/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 46553–50078.
-/
import OpenMetric02
import Mathlib.Combinatorics.Young.SemistandardTableau

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace HigherProjectionInstantiation

abbrev SpherePoint (n : ℕ) :=
  {x : SpherePacking.Euclidean n // ‖x‖ = 1}

structure RealizedHilbertGraph
    (I X E V F : Type*) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] where
  dimension : I → ℕ
  dimension_pos : ∀ i, 0 < dimension i
  block : I → V →ₗ[ℝ] V
  block_adjoint : ∀ i, (block i).adjoint = block i
  block_idempotent : ∀ i, (block i).comp (block i) = block i
  block_orthogonal : ∀ i j, i ≠ j → (block i).comp (block j) = 0
  block_complete : (∑ i, block i) = LinearMap.id
  block_trace : ∀ i, LinearMap.trace ℝ V (block i) = (dimension i : ℝ)
  fibre : I → X → E →ₗᵢ[ℝ] V
  fibre_support : ∀ i x,
    (block i).comp (fibre i x).toLinearMap = (fibre i x).toLinearMap
  correlation : X → X → ℝ
  axis : X → V →ₗ[ℝ] F
  axis_inner : ∀ x y,
    (axis x).adjoint.comp (axis y) =
      correlation x y • (LinearMap.id : V →ₗ[ℝ] V)
  probability : I → I → ℝ
  probability_nonneg : ∀ target source, 0 ≤ probability target source
  balance : ∀ target source,
    (dimension target : ℝ) * probability target source =
      (dimension source : ℝ) * probability source target
  channel : I → I → V →ₗ[ℝ] F
  channel_isometry : ∀ target source,
    (channel target source).adjoint.comp (channel target source) =
      if 0 < probability target source then block source else 0
  channel_orthogonal : ∀ target source target' source',
    (target, source) ≠ (target', source') →
      (channel target source).adjoint.comp
        (channel target' source') = 0
  channel_axis : ∀ target source j x,
    (channel target source).adjoint.comp
        ((axis x).comp (fibre j x).toLinearMap) =
      if target = j then
        Real.sqrt (probability target source) • (fibre source x).toLinearMap
      else 0
  eigenvalue : ℝ
  eigenvalue_pos : 0 < eigenvalue
  eigenvector : I → ℝ
  eigenvector_pos : ∀ i, 0 < eigenvector i
  eigenvector_unit : (∑ i, eigenvector i ^ 2) = 1
  eigenvector_equation : ∀ i,
    (∑ j, Real.sqrt (probability i j * probability j i) * eigenvector j) =
      eigenvalue * eigenvector i

namespace RealizedHilbertGraph

variable {I X E V F : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

private abbrev euclideanBasis_metriccodes2_851911c7 (T : Type*)
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] :
    OrthonormalBasis (Fin (Module.finrank ℝ T)) ℝ T :=
  stdOrthonormalBasis ℝ T

private def coordinateMatrix_metriccodes2_851911c7 {U T : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    (f : U →ₗ[ℝ] T) :
    Matrix (Fin (Module.finrank ℝ T))
      (Fin (Module.finrank ℝ U)) ℝ :=
  LinearMap.toMatrix (euclideanBasis_metriccodes2_851911c7 U).toBasis
    (euclideanBasis_metriccodes2_851911c7 T).toBasis f

private theorem coordinateMatrix_adjoint_metriccodes2_851911c7 {U T : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    (f : U →ₗ[ℝ] T) :
    coordinateMatrix_metriccodes2_851911c7 f.adjoint = (coordinateMatrix_metriccodes2_851911c7 f)ᵀ := by
  simpa [coordinateMatrix_metriccodes2_851911c7,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    LinearMap.toMatrix_adjoint
      (euclideanBasis_metriccodes2_851911c7 U) (euclideanBasis_metriccodes2_851911c7 T) f

private theorem coordinateMatrix_comp_metriccodes2_851911c7 {U T Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z]
    (f : T →ₗ[ℝ] Z) (g : U →ₗ[ℝ] T) :
    coordinateMatrix_metriccodes2_851911c7 (f.comp g) =
      coordinateMatrix_metriccodes2_851911c7 f * coordinateMatrix_metriccodes2_851911c7 g := by
  exact LinearMap.toMatrix_comp
    (euclideanBasis_metriccodes2_851911c7 U).toBasis (euclideanBasis_metriccodes2_851911c7 T).toBasis
    (euclideanBasis_metriccodes2_851911c7 Z).toBasis f g

private theorem coordinateMatrix_id_metriccodes2_851911c7 {T : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] :
    coordinateMatrix_metriccodes2_851911c7 (LinearMap.id : T →ₗ[ℝ] T) = 1 := by
  exact LinearMap.toMatrix_id (euclideanBasis_metriccodes2_851911c7 T).toBasis

def toFiniteData (G : RealizedHilbertGraph I X E V F) :
    MetricCodes.HigherProjectionGraph.Data I X
      (Module.finrank ℝ V) (Module.finrank ℝ E)
      (Module.finrank ℝ F) where
  dimension := G.dimension
  dimension_pos := G.dimension_pos
  block i := coordinateMatrix_metriccodes2_851911c7 (G.block i)
  block_symmetric i := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, G.block_adjoint]
  block_idempotent i := by
    rw [← coordinateMatrix_comp_metriccodes2_851911c7, G.block_idempotent]
  block_orthogonal i j hij := by
    rw [← coordinateMatrix_comp_metriccodes2_851911c7, G.block_orthogonal i j hij]
    simp [coordinateMatrix_metriccodes2_851911c7]
  block_complete := by
    change
      (∑ i, LinearMap.toMatrix
        (euclideanBasis_metriccodes2_851911c7 V).toBasis (euclideanBasis_metriccodes2_851911c7 V).toBasis
        (G.block i)) = 1
    rw [← map_sum, G.block_complete,
      LinearMap.toMatrix_id]
  block_trace i := by
    unfold coordinateMatrix_metriccodes2_851911c7
    rw [← LinearMap.trace_eq_matrix_trace ℝ
      (euclideanBasis_metriccodes2_851911c7 V).toBasis]
    exact G.block_trace i
  fibre i x := coordinateMatrix_metriccodes2_851911c7 (G.fibre i x).toLinearMap
  fibre_isometry i x := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      (G.fibre i x).adjoint_comp_self', coordinateMatrix_id_metriccodes2_851911c7]
  fibre_support i x := by
    rw [← coordinateMatrix_comp_metriccodes2_851911c7, G.fibre_support]
  correlation := G.correlation
  axis x := coordinateMatrix_metriccodes2_851911c7 (G.axis x)
  axis_inner x y := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      G.axis_inner]
    change
      LinearMap.toMatrix (euclideanBasis_metriccodes2_851911c7 V).toBasis
        (euclideanBasis_metriccodes2_851911c7 V).toBasis
        (G.correlation x y • (LinearMap.id : V →ₗ[ℝ] V)) = _
    rw [map_smul, LinearMap.toMatrix_id]
  probability := G.probability
  probability_nonneg := G.probability_nonneg
  balance := G.balance
  channel target source :=
    coordinateMatrix_metriccodes2_851911c7 (G.channel target source)
  channel_isometry target source := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      G.channel_isometry]
    split_ifs <;> simp [coordinateMatrix_metriccodes2_851911c7]
  channel_orthogonal target source target' source' h := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      G.channel_orthogonal target source target' source' h]
    simp [coordinateMatrix_metriccodes2_851911c7]
  channel_axis target source j x := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      ← coordinateMatrix_comp_metriccodes2_851911c7, LinearMap.comp_assoc,
      G.channel_axis]
    split_ifs <;> simp [coordinateMatrix_metriccodes2_851911c7]
  eigenvalue := G.eigenvalue
  eigenvalue_pos := G.eigenvalue_pos
  eigenvector := G.eigenvector
  eigenvector_pos := G.eigenvector_pos
  eigenvector_unit := G.eigenvector_unit
  eigenvector_equation := G.eigenvector_equation

end RealizedHilbertGraph

def codePoints {n : ℕ} {s : ℝ}
    (C : SpherePacking.SphericalCode n s) :
    Finset (SpherePoint n) := by
  classical
  let e : {x // x ∈ C.points} ↪ SpherePoint n :=
    { toFun := fun x => ⟨x.val, C.unit_norm x.val x.property⟩
      inj' := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : SpherePoint n => z.val) h }
  exact C.points.attach.map e

@[simp] theorem codePoints_card {n : ℕ} {s : ℝ}
    (C : SpherePacking.SphericalCode n s) :
    (codePoints C).card = C.points.card := by
  classical
  simp [codePoints]

theorem mem_codePoints_iff {n : ℕ} {s : ℝ}
    (C : SpherePacking.SphericalCode n s) (x : SpherePoint n) :
    x ∈ codePoints C ↔ x.val ∈ C.points := by
  classical
  constructor
  · intro hx
    change x ∈ C.points.attach.map _ at hx
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
    have hval : y.val = x.val := congrArg Subtype.val hy
    exact hval ▸ y.property
  · intro hx
    change x ∈ C.points.attach.map _
    refine Finset.mem_map.mpr ⟨⟨x.val, hx⟩, ?_, ?_⟩
    · simp
    · apply Subtype.ext
      rfl

theorem sphericalCode_bound_of_realized_graph
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {n D d Q : ℕ}
    (A : MetricCodes.HigherProjectionGraph.Data
      I (SpherePoint n) D d Q)
    (hinner : ∀ x y : SpherePoint n,
      A.correlation x y =
        ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ)
    {s : ℝ} (hd : 0 < d) (hs : s < 1)
    (hgap : s < A.eigenvalue)
    (C : SpherePacking.SphericalCode n s) :
    (C.points.card : ℝ) ≤
      ((1 - s) / (A.eigenvalue - s)) *
        ((∑ i, (A.dimension i : ℝ)) / (d : ℝ)) := by
  have h := A.code_bound (codePoints C) hd hs hgap
    (fun x _ => by
      rw [hinner]
      simp [x.property])
    (fun x hx y hy hxy => by
      rw [hinner]
      apply C.inner_le x.val ((mem_codePoints_iff C x).mp hx)
        y.val ((mem_codePoints_iff C y).mp hy)
      intro h
      apply hxy
      exact Subtype.ext h)
  simpa only [codePoints_card] using h

end HigherProjectionInstantiation

end

noncomputable section

open scoped BigOperators InnerProductSpace

namespace HigherYoungGraphAssembly

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (V : I → Type*)
  [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)]

abbrev VertexAmbient := PiLp 2 V

def vertexInclusion (i : I) : V i →ₗᵢ[ℝ] VertexAmbient V := by
  let f : V i →ₗ[ℝ] VertexAmbient V :=
    { toFun := fun v => PiLp.single 2 i v
      map_add' := by
        intro u v
        exact PiLp.single_add 2 i
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro j
        by_cases h : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne h] }
  refine f.isometryOfInner ?_
  intro u v
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [f]
  · intro j _ hj
    simp [f, Pi.single_eq_of_ne hj]
  · simp

@[simp] theorem vertexInclusion_apply_self (i : I) (v : V i) :
    vertexInclusion V i v i = v := by
  simp [vertexInclusion]

@[simp] theorem vertexInclusion_apply_ne
    {i j : I} (h : j ≠ i) (v : V i) :
    vertexInclusion V i v j = 0 := by
  simp [vertexInclusion, Pi.single_eq_of_ne h]

@[simp] theorem vertexInclusion_adjoint_apply (i : I)
    (v : VertexAmbient V) :
    (vertexInclusion V i).adjoint v = v i := by
  apply ext_inner_left ℝ
  intro u
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [vertexInclusion_apply_ne V hj]
  · simp

def vertexProjection (i : I) : VertexAmbient V →ₗ[ℝ] VertexAmbient V :=
  (vertexInclusion V i).toLinearMap.comp (vertexInclusion V i).adjoint

@[simp] theorem vertexProjection_apply_self (i : I)
    (v : VertexAmbient V) :
    vertexProjection V i v i = v i := by
  simp [vertexProjection]

@[simp] theorem vertexProjection_apply_ne {i j : I} (h : j ≠ i)
    (v : VertexAmbient V) :
    vertexProjection V i v j = 0 := by
  simp [vertexProjection, vertexInclusion_apply_ne V h]

theorem vertexProjection_adjoint (i : I) :
    (vertexProjection V i).adjoint = vertexProjection V i := by
  unfold vertexProjection
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

theorem vertexProjection_idempotent (i : I) :
    (vertexProjection V i).comp (vertexProjection V i) =
      vertexProjection V i := by
  ext v j
  by_cases h : j = i
  · subst j
    simp
  · simp [vertexProjection_apply_ne V h]

theorem vertexProjection_orthogonal {i j : I} (h : i ≠ j) :
    (vertexProjection V i).comp (vertexProjection V j) = 0 := by
  ext v k
  by_cases hi : k = i
  · subst k
    simp [vertexProjection_apply_ne V h]
  · simp [vertexProjection_apply_ne V hi]

theorem sum_vertexProjection :
    (∑ i, vertexProjection V i) =
      (LinearMap.id : VertexAmbient V →ₗ[ℝ] VertexAmbient V) := by
  ext v j
  simp only [LinearMap.sum_apply, LinearMap.id_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    exact vertexProjection_apply_ne V hi.symm v
  · simp

theorem trace_vertexProjection (i : I) :
    LinearMap.trace ℝ (VertexAmbient V) (vertexProjection V i) =
      (Module.finrank ℝ (V i) : ℝ) := by
  unfold vertexProjection
  rw [LinearMap.trace_comp_comm',
    (vertexInclusion V i).adjoint_comp_self']
  simp

end HigherYoungGraphAssembly

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungMovingFibres

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungGraphAssembly
open MetricCodes.Spherical.HigherProjectionInstantiation

def movingYoungFibre {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (x : SpherePoint n) :
    E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam :=
  (youngOrthogonalIsometry
    (AssociatedAxisTransport.commonAxisReflection o.val x.val)
    lam).toLinearIsometry.comp base

abbrev YoungVertex {I : Type*} {r n : ℕ}
    (lam : I → Fin (r + 1) → ℕ) (i : I) : Type :=
  HarmonicYoungSpace (n := n) (lam i)

def movingYoungBlockFibre {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i : I) (x : SpherePoint n) :
    E →ₗᵢ[ℝ] VertexAmbient (YoungVertex (n := n) lam) :=
  (vertexInclusion (YoungVertex (n := n) lam) i).comp
    (movingYoungFibre (lam i) o (base i) x)

@[simp] theorem movingYoungBlockFibre_apply_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i : I) (x : SpherePoint n) (v : E) :
    movingYoungBlockFibre lam o base i x v i =
      movingYoungFibre (lam i) o (base i) x v := by
  simp [movingYoungBlockFibre]

@[simp] theorem movingYoungBlockFibre_apply_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i j : I) (hji : j ≠ i) (x : SpherePoint n) (v : E) :
    movingYoungBlockFibre lam o base i x v j = 0 := by
  exact vertexInclusion_apply_ne (YoungVertex (n := n) lam) hji
    (movingYoungFibre (lam i) o (base i) x v)

theorem movingYoungBlockFibre_support
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i : I) (x : SpherePoint n) :
    (vertexProjection (YoungVertex (n := n) lam) i).comp
        (movingYoungBlockFibre lam o base i x).toLinearMap =
      (movingYoungBlockFibre lam o base i x).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro j
  by_cases hji : j = i
  · subst j
    simp
  · simp [vertexProjection_apply_ne (YoungVertex (n := n) lam) hji,
      movingYoungBlockFibre_apply_ne lam o base i j hji]

def axisTensor {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : SpherePoint n) :
    V →ₗ[ℝ] (SpherePacking.Euclidean n ⊗[ℝ] V) :=
  TensorProduct.mk ℝ (SpherePacking.Euclidean n) V x.val

@[simp] theorem axisTensor_apply {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : SpherePoint n) (v : V) :
    axisTensor x v = x.val ⊗ₜ[ℝ] v := rfl

theorem axisTensor_adjoint_comp {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (x y : SpherePoint n) :
    (axisTensor (V := V) x).adjoint.comp (axisTensor y) =
      ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ •
        (LinearMap.id : V →ₗ[ℝ] V) := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  change
    ⟪(axisTensor (V := V) x).adjoint (axisTensor y v), w⟫_ℝ =
      ⟪⟪x.val, y.val⟫_ℝ • v, w⟫_ℝ
  rw [LinearMap.adjoint_inner_left, axisTensor_apply, axisTensor_apply,
    TensorProduct.inner_tmul, real_inner_smul_left]
  rw [real_inner_comm x.val y.val]

end HigherYoungMovingFibres

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherHarmonicYoung.GelfandTsetlin

theorem rowEuler_mul {r n : ℕ} (i : Fin (r + 1))
    (p q : PolynomialSpace r n) :
    rowEuler r n i (p * q) =
      rowEuler r n i p * q + p * rowEuler r n i q := by
  simp only [rowEuler_apply, MvPolynomial.pderiv_mul]
  simp_rw [mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

theorem polarization_mul {r n : ℕ} (i j : Fin (r + 1))
    (p q : PolynomialSpace r n) :
    polarization r n i j (p * q) =
      polarization r n i j p * q + p * polarization r n i j q := by
  simp only [polarization_apply, MvPolynomial.pderiv_mul]
  simp_rw [mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

end HigherHarmonicYoung.GelfandTsetlin

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungBranchingFibres

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungMovingFibres

theorem multiFactorial_eq_finsupp_prod {n : ℕ}
    (a : Fin n →₀ ℕ) :
    SpherePacking.Fischer.multiFactorial a =
      a.prod (fun _ k => (k.factorial : ℝ)) := by
  classical
  symm
  simpa [SpherePacking.Fischer.multiFactorial] using
    Finsupp.prod_of_support_subset a (Finset.subset_univ _)
      (fun _ k => (k.factorial : ℝ)) (by simp)

theorem multiFactorial_mapDomain {n m : ℕ}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (a : Fin n →₀ ℕ) :
    SpherePacking.Fischer.multiFactorial (a.mapDomain f) =
      SpherePacking.Fischer.multiFactorial a := by
  rw [multiFactorial_eq_finsupp_prod, multiFactorial_eq_finsupp_prod,
    Finsupp.prod_mapDomain_index_inj hf]

theorem polynomialInner_rename_injective {n m : ℕ}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (p q : MvPolynomial (Fin n) ℝ) :
    SpherePacking.Fischer.polynomialInner m
      (MvPolynomial.rename f p) (MvPolynomial.rename f q) =
        SpherePacking.Fischer.polynomialInner n p q := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
      rw [MvPolynomial.rename_monomial,
        SpherePacking.Fischer.polynomialInner_monomial,
        MvPolynomial.coeff_rename_mapDomain f hf,
        multiFactorial_mapDomain f hf,
        SpherePacking.Fischer.polynomialInner_monomial]
  | add p q hp hq =>
      rw [map_add, SpherePacking.Fischer.polynomialInner_add_left,
        SpherePacking.Fischer.polynomialInner_add_left, hp, hq]

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

end HigherYoungBranchingFibres

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def rowPairingPolynomial {r n : ℕ} (i j : Fin (r + 1)) :
    PolynomialSpace r n :=
  ∑ k : Fin n,
    MvPolynomial.X (variableIndex i k) *
      MvPolynomial.X (variableIndex j k)

theorem rowPairingPolynomial_isHomogeneous {r n : ℕ}
    (i j : Fin (r + 1)) :
    (rowPairingPolynomial (n := n) i j).IsHomogeneous 2 := by
  unfold rowPairingPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  simpa using
    (MvPolynomial.isHomogeneous_X ℝ (variableIndex i k)).mul
      (MvPolynomial.isHomogeneous_X ℝ (variableIndex j k))

def homogeneousRowPairingMultiplication {r n : ℕ}
    (i j : Fin (r + 1)) (m : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) m →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2) :=
  (LinearMap.mulLeft ℝ
    (rowPairingPolynomial (n := n) i j)).restrict
      (fun p hp => by
        simpa [Nat.add_comm] using
          (rowPairingPolynomial_isHomogeneous i j).mul hp)

@[simp] theorem homogeneousRowPairingMultiplication_apply
    {r n : ℕ} (i j : Fin (r + 1)) (m : ℕ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    ((homogeneousRowPairingMultiplication i j m p :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
        PolynomialSpace r n) =
      rowPairingPolynomial (n := n) i j *
        (p : PolynomialSpace r n) := rfl

theorem traceOperator_isHomogeneous {r n m : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n)
    (hp : p.IsHomogeneous m) :
    (traceOperator r n i j p).IsHomogeneous (m - 2) := by
  rw [traceOperator_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  simpa [Nat.sub_sub] using
    (hp.pderiv (i := variableIndex j k)).pderiv
      (i := variableIndex i k)

def homogeneousRowTrace {r n : ℕ}
    (i j : Fin (r + 1)) (m : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2) →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m :=
  LinearMap.codRestrict
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ m)
    ((traceOperator r n i j).domRestrict
      (MvPolynomial.homogeneousSubmodule
        (Fin ((r + 1) * n)) ℝ (m + 2)))
    (fun p => by
      change
        (traceOperator r n i j (p : PolynomialSpace r n)).IsHomogeneous m
      simpa using traceOperator_isHomogeneous i j
        (p : PolynomialSpace r n) p.property)

@[simp] theorem homogeneousRowTrace_apply {r n : ℕ}
    (i j : Fin (r + 1)) (m : ℕ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
    ((homogeneousRowTrace i j m p :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
        PolynomialSpace r n) =
      traceOperator r n i j (p : PolynomialSpace r n) := rfl

theorem polynomialInner_rowPairing_trace {r n : ℕ}
    (i j : Fin (r + 1)) (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (rowPairingPolynomial (n := n) i j * p) q =
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      p (traceOperator r n i j q) := by
  classical
  rw [rowPairingPolynomial, Finset.sum_mul,
    SpherePacking.Fischer.polynomialInner_sum_left,
    traceOperator_apply,
    SpherePacking.Fischer.polynomialInner_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, SpherePacking.Fischer.polynomialInner_X_mul,
    SpherePacking.Fischer.polynomialInner_X_mul]
  rw [SpherePacking.mvPolynomial_pderiv_commute]

open MetricCodes.Spherical.TwoRowYoungBidegreeDecomposition
open SpherePacking.HarmonicCoordinateOperators

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHierarchy

structure YoungPolynomialFrame {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ι : Type*) where
  polynomial : ι → PolynomialSpace r n
  homogeneous : ∀ i, (polynomial i).IsHomogeneous (∑ j, lam j)
  rowEuler : ∀ i j,
    HigherHarmonicYoung.rowEuler r n j (polynomial i) =
      (lam j : ℝ) • polynomial i
  traceFree : ∀ i j k,
    traceOperator r n j k (polynomial i) = 0
  highestWeight : ∀ i j k, j < k →
    polarization r n j k (polynomial i) = 0
  independent : LinearIndependent ℝ polynomial

namespace YoungPolynomialFrame

variable {r n : ℕ} {lam : Fin (r + 1) → ℕ} {ι : Type*}

def vector (F : YoungPolynomialFrame n lam ι) (i : ι) :
    HarmonicYoungSpace (n := n) lam :=
  ⟨F.polynomial i, (mem_harmonicYoungSubmodule lam _).2
    ⟨F.homogeneous i, F.rowEuler i, F.traceFree i,
      F.highestWeight i⟩⟩

theorem vector_linearIndependent (F : YoungPolynomialFrame n lam ι) :
    LinearIndependent ℝ F.vector := by
  apply LinearIndependent.of_comp
    (harmonicYoungSubmodule (n := n) lam).subtype
  simpa [Function.comp_def, vector] using F.independent

theorem span_vector_eq_top (F : YoungPolynomialFrame n lam ι)
    (hspan : ∀ p : PolynomialSpace r n,
      p ∈ harmonicYoungSubmodule (n := n) lam →
        p ∈ Submodule.span ℝ (Set.range F.polynomial)) :
    Submodule.span ℝ (Set.range F.vector) = ⊤ := by
  apply Submodule.eq_top_iff'.2
  intro p
  have hp := hspan (p : PolynomialSpace r n) p.property
  have hmap :
      Submodule.map (harmonicYoungSubmodule (n := n) lam).subtype
          (Submodule.span ℝ (Set.range F.vector)) =
        Submodule.span ℝ (Set.range F.polynomial) := by
    rw [Submodule.map_span]
    congr 1
    ext q
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨F.vector i, ⟨i, rfl⟩, rfl⟩
  rw [← hmap] at hp
  obtain ⟨q, hq, heq⟩ := hp
  have hqp : q = p := by
    apply Subtype.ext
    exact heq
  rwa [hqp] at hq

def basis (F : YoungPolynomialFrame n lam ι)
    (hspan : ∀ p : PolynomialSpace r n,
      p ∈ harmonicYoungSubmodule (n := n) lam →
        p ∈ Submodule.span ℝ (Set.range F.polynomial)) :
    Module.Basis ι ℝ (HarmonicYoungSpace (n := n) lam) :=
  Module.Basis.mk F.vector_linearIndependent
    (F.span_vector_eq_top hspan).ge

end YoungPolynomialFrame

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

theorem variableIndex_eq_iff_harmonicLift {r n : ℕ}
    (i j : Fin (r + 1)) (a b : Fin n) :
    variableIndex i a = variableIndex j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have hpair : (i, a) = (j, b) := by
      apply variableIndex_injective (r := r) (n := n)
      exact h
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pderiv_polarization_harmonicLift {r n : ℕ}
    (a i j : Fin (r + 1)) (k : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv (variableIndex a k) (polarization r n i j p) =
      (if a = i then MvPolynomial.pderiv (variableIndex j k) p else 0) +
        polarization r n i j
          (MvPolynomial.pderiv (variableIndex a k) p) := by
  classical
  simp only [polarization_apply, map_sum, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib]
  congr 1
  · by_cases h : a = i
    · subst a
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        variableIndex_eq_iff_harmonicLift]
    · simp [MvPolynomial.pderiv_X,
        variableIndex_eq_iff_harmonicLift, h]
  · apply Finset.sum_congr rfl
    intro l _
    rw [SpherePacking.mvPolynomial_pderiv_commute]

theorem traceOperator_polarization_harmonicLift {r n : ℕ}
    (a b i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator r n a b (polarization r n i j p) =
      polarization r n i j (traceOperator r n a b p) +
        (if a = i then traceOperator r n j b p else 0) +
        (if b = i then traceOperator r n a j p else 0) := by
  classical
  calc
    traceOperator r n a b (polarization r n i j p) =
        ∑ k : Fin n,
          ((if b = i then
              MvPolynomial.pderiv (variableIndex a k)
                (MvPolynomial.pderiv (variableIndex j k) p)
            else 0) +
            (if a = i then
              MvPolynomial.pderiv (variableIndex j k)
                (MvPolynomial.pderiv (variableIndex b k) p)
            else 0) +
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex a k)
                (MvPolynomial.pderiv (variableIndex b k) p))) := by
      rw [traceOperator_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [pderiv_polarization_harmonicLift b i j k,
        map_add, pderiv_polarization_harmonicLift a i j k]
      split_ifs <;> simp <;> abel
    _ = polarization r n i j (traceOperator r n a b p) +
        (if a = i then traceOperator r n j b p else 0) +
        (if b = i then traceOperator r n a j p else 0) := by
      by_cases ha : a = i <;> by_cases hb : b = i
      all_goals
        simp only [ha, hb, ite_true, ite_false, Finset.sum_add_distrib,
          zero_add, add_zero, traceOperator_apply,
          map_sum] <;> try abel

theorem traceFree_of_firstTrace_and_highestWeight {r n : ℕ}
    (p : PolynomialSpace r n)
    (hfirst : traceOperator r n 0 0 p = 0)
    (hyoung : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0) :
    ∀ a b : Fin (r + 1), traceOperator r n a b p = 0 := by
  have hfirstMixed : ∀ j : Fin (r + 1),
      traceOperator r n 0 j p = 0 := by
    intro j
    by_cases hj : j = 0
    · subst j
      exact hfirst
    · have hjpos : (0 : Fin (r + 1)) < j :=
        Fin.pos_iff_ne_zero.mpr hj
      have hcomm :=
        traceOperator_polarization_harmonicLift 0 0 0 j p
      rw [hyoung 0 j hjpos, map_zero, hfirst, map_zero] at hcomm
      have hsym : traceOperator r n j 0 p =
          traceOperator r n 0 j p := by
        rw [traceOperator_comm j 0]
      rw [hsym] at hcomm
      exact add_self_eq_zero.mp (by simpa using hcomm.symm)
  intro a b
  by_cases ha : a = 0
  · subst a
    exact hfirstMixed b
  · by_cases hb : b = 0
    · subst b
      rw [traceOperator_comm a 0]
      exact hfirstMixed a
    · have hbpos : (0 : Fin (r + 1)) < b :=
        Fin.pos_iff_ne_zero.mpr hb
      have hcomm :=
        traceOperator_polarization_harmonicLift 0 a 0 b p
      rw [hyoung 0 b hbpos, map_zero,
        hfirstMixed a, map_zero] at hcomm
      have hba : traceOperator r n b a p = 0 := by
        simpa [ha] using hcomm.symm
      rw [traceOperator_comm a b]
      exact hba

theorem mem_harmonicYoungSubmodule_iff_firstTrace_and_highestWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : PolynomialSpace r n) :
    p ∈ harmonicYoungSubmodule lam ↔
      p.IsHomogeneous (∑ i, lam i) ∧
        (∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p) ∧
        traceOperator r n 0 0 p = 0 ∧
        (∀ i j : Fin (r + 1), i < j →
          polarization r n i j p = 0) := by
  rw [mem_harmonicYoungSubmodule]
  constructor
  · rintro ⟨hhom, hweight, htrace, hhighest⟩
    exact ⟨hhom, hweight, htrace 0 0, hhighest⟩
  · rintro ⟨hhom, hweight, hfirst, hhighest⟩
    exact ⟨hhom, hweight,
      traceFree_of_firstTrace_and_highestWeight p hfirst hhighest,
      hhighest⟩

theorem mem_harmonicYoungSubmodule_iff_multihomogeneous_firstTrace_highestWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : PolynomialSpace r n) :
    p ∈ harmonicYoungSubmodule lam ↔
      p ∈ youngMultihomogeneousSubmodule n lam ∧
        traceOperator r n 0 0 p = 0 ∧
        (∀ i j : Fin (r + 1), i < j →
          polarization r n i j p = 0) := by
  constructor
  · intro hp
    have hconditions :=
      (mem_harmonicYoungSubmodule_iff_firstTrace_and_highestWeight
        lam p).mp hp
    exact ⟨harmonicYoung_mem_youngMultihomogeneousSubmodule lam
      ⟨p, hp⟩, hconditions.2.2⟩
  · rintro ⟨hdegree, hfirst, hhighest⟩
    rw [mem_harmonicYoungSubmodule_iff_firstTrace_and_highestWeight]
    exact ⟨youngMultihomogeneous_isHomogeneous lam ⟨p, hdegree⟩,
      youngMultihomogeneous_rowEuler lam ⟨p, hdegree⟩,
      hfirst, hhighest⟩

theorem polarization_mem_traceFreeSubmodule {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n)
    (hp : p ∈ traceFreeSubmodule r n) :
    polarization r n i j p ∈ traceFreeSubmodule r n := by
  rw [mem_traceFreeSubmodule] at hp ⊢
  intro a b
  rw [traceOperator_polarization_harmonicLift, hp a b, map_zero]
  split_ifs <;> simp [hp]

theorem polynomialInner_polarization_harmonicLift {r n : ℕ}
    (i j : Fin (r + 1)) (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n i j p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (polarization r n j i q) := by
  classical
  simp_rw [polarization_apply,
    SpherePacking.Fischer.polynomialInner_sum_left,
    SpherePacking.Fischer.polynomialInner_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  calc
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.X (variableIndex i k) *
          MvPolynomial.pderiv (variableIndex j k) p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex j k) p)
        (MvPolynomial.pderiv (variableIndex i k) q) :=
      SpherePacking.Fischer.polynomialInner_X_mul _ _ _ _
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i k) q)
        (MvPolynomial.pderiv (variableIndex j k) p) :=
      SpherePacking.Fischer.polynomialInner_comm _ _ _
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.X (variableIndex j k) *
          MvPolynomial.pderiv (variableIndex i k) q) p :=
      (SpherePacking.Fischer.polynomialInner_X_mul _ _ _ _).symm
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (MvPolynomial.X (variableIndex j k) *
          MvPolynomial.pderiv (variableIndex i k) q) :=
      SpherePacking.Fischer.polynomialInner_comm _ _ _

def homogeneousTraceFreeSubmodule (r n m : ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :=
  (traceFreeSubmodule r n).comap
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ m).subtype

@[simp] theorem mem_homogeneousTraceFreeSubmodule {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    p ∈ homogeneousTraceFreeSubmodule r n m ↔
      ∀ i j : Fin (r + 1),
        traceOperator r n i j (p : PolynomialSpace r n) = 0 := by
  change (p : PolynomialSpace r n) ∈ traceFreeSubmodule r n ↔ _
  exact mem_traceFreeSubmodule (p : PolynomialSpace r n)

def homogeneousTraceFreeCoefficientEmbedding (r n m : ℕ) :
    homogeneousTraceFreeSubmodule r n m →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m :=
  (SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m).comp
    (homogeneousTraceFreeSubmodule r n m).subtype

theorem homogeneousTraceFreeCoefficientEmbedding_injective
    (r n m : ℕ) :
    Function.Injective
      (homogeneousTraceFreeCoefficientEmbedding r n m) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) m).comp
      (homogeneousTraceFreeSubmodule r n m).subtype_injective

def homogeneousTraceFreeCoefficientRange (r n m : ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m) :=
  LinearMap.range (homogeneousTraceFreeCoefficientEmbedding r n m)

def simultaneousHarmonicCoefficientProjection (r n m : ℕ) :
    SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m →ₗ[ℝ]
      homogeneousTraceFreeSubmodule r n m := by
  let e := homogeneousTraceFreeCoefficientEmbedding r n m
  have he : Function.Injective e :=
    homogeneousTraceFreeCoefficientEmbedding_injective r n m
  let S : Submodule ℝ
      (SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m) :=
    LinearMap.range e
  exact ((LinearEquiv.ofInjective e he).symm.toLinearMap).comp
    (S.projectionOnto Sᗮ S.isCompl_orthogonal)

def simultaneousHarmonicProjection (r n m : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) m →ₗ[ℝ]
      homogeneousTraceFreeSubmodule r n m :=
  (simultaneousHarmonicCoefficientProjection r n m).comp
    (SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m)

@[simp] theorem simultaneousHarmonicProjection_traceFree
    {r n m : ℕ} (p : homogeneousTraceFreeSubmodule r n m) :
    simultaneousHarmonicProjection r n m p.val = p := by
  unfold simultaneousHarmonicProjection
    simultaneousHarmonicCoefficientProjection
  dsimp
  rw [Submodule.projectionOnto_apply_of_mem_left]
  exact (LinearEquiv.ofInjective _ _).symm_apply_apply p

theorem simultaneousHarmonicProjection_traceOperator
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (i j : Fin (r + 1)) :
    traceOperator r n i j
      ((simultaneousHarmonicProjection r n m p).val :
        PolynomialSpace r n) = 0 :=
  (mem_homogeneousTraceFreeSubmodule
    (simultaneousHarmonicProjection r n m p).val).mp
      (simultaneousHarmonicProjection r n m p).property i j

theorem simultaneousHarmonicProjection_coefficient_eq_projection
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    homogeneousTraceFreeCoefficientEmbedding r n m
        (simultaneousHarmonicProjection r n m p) =
      (homogeneousTraceFreeCoefficientRange r n m).projection
        (homogeneousTraceFreeCoefficientRange r n m)ᗮ
        (homogeneousTraceFreeCoefficientRange r n m).isCompl_orthogonal
        (SpherePacking.Fischer.coefficientEmbedding
          ((r + 1) * n) m p) := by
  unfold simultaneousHarmonicProjection
    simultaneousHarmonicCoefficientProjection
  dsimp
  have h := (LinearEquiv.ofInjective
    (homogeneousTraceFreeCoefficientEmbedding r n m)
    (homogeneousTraceFreeCoefficientEmbedding_injective r n m)).apply_symm_apply
      ((homogeneousTraceFreeCoefficientRange r n m).projectionOnto
        (homogeneousTraceFreeCoefficientRange r n m)ᗮ
        (homogeneousTraceFreeCoefficientRange r n m).isCompl_orthogonal
        (SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m p))
  exact congrArg Subtype.val h

theorem simultaneousHarmonicProjection_residual_orthogonal
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m p -
        homogeneousTraceFreeCoefficientEmbedding r n m
          (simultaneousHarmonicProjection r n m p) ∈
      (homogeneousTraceFreeCoefficientRange r n m)ᗮ := by
  rw [simultaneousHarmonicProjection_coefficient_eq_projection]
  exact Submodule.sub_projection_mem
    (homogeneousTraceFreeCoefficientRange r n m).isCompl_orthogonal _

theorem simultaneousHarmonicProjection_polynomialInner
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (q : homogeneousTraceFreeSubmodule r n m) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n)
        (q.val : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p : PolynomialSpace r n) (q.val : PolynomialSpace r n) := by
  have horth :=
    (Submodule.mem_orthogonal'
      (homogeneousTraceFreeCoefficientRange r n m) _).mp
      (simultaneousHarmonicProjection_residual_orthogonal p)
      (homogeneousTraceFreeCoefficientEmbedding r n m q)
      ⟨q, rfl⟩
  rw [inner_sub_left] at horth
  change
    SpherePacking.Fischer.homogeneousInner ((r + 1) * n) m p q.val -
      SpherePacking.Fischer.homogeneousInner ((r + 1) * n) m
        (simultaneousHarmonicProjection r n m p).val q.val = 0 at horth
  rw [SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
    SpherePacking.Fischer.homogeneousInner_eq_polynomialInner] at horth
  linarith

theorem polarization_isHomogeneous_harmonicLift {r n m : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n)
    (hp : p.IsHomogeneous m) :
    (polarization r n i j p).IsHomogeneous m := by
  classical
  cases m with
  | zero =>
      have hconstant :
          p = MvPolynomial.C (AddMonoidAlgebra.coeff p 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hp)
      rw [hconstant]
      simp [polarization_apply, MvPolynomial.isHomogeneous_zero]
  | succ m =>
      rw [polarization_apply]
      apply MvPolynomial.IsHomogeneous.sum
      intro k _
      simpa [Nat.add_comm] using
        (MvPolynomial.isHomogeneous_X ℝ (variableIndex i k)).mul
          (hp.pderiv (i := variableIndex j k))

def homogeneousPolarization (r n m : ℕ)
    (i j : Fin (r + 1)) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) m →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m :=
  (polarization r n i j).restrict
    (fun p hp => polarization_isHomogeneous_harmonicLift i j p hp)

@[simp] theorem homogeneousPolarization_apply_coe {r n m : ℕ}
    (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    ((homogeneousPolarization r n m i j p :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
        PolynomialSpace r n) =
      polarization r n i j (p : PolynomialSpace r n) := rfl

theorem homogeneousPolarization_mem_traceFree {r n m : ℕ}
    (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (hp : p ∈ homogeneousTraceFreeSubmodule r n m) :
    homogeneousPolarization r n m i j p ∈
      homogeneousTraceFreeSubmodule r n m := by
  rw [mem_homogeneousTraceFreeSubmodule] at hp ⊢
  exact (mem_traceFreeSubmodule _).mp
    (polarization_mem_traceFreeSubmodule i j
      (p : PolynomialSpace r n)
      ((mem_traceFreeSubmodule _).mpr hp))

def traceFreeHomogeneousPolarization (r n m : ℕ)
    (i j : Fin (r + 1)) :
    homogeneousTraceFreeSubmodule r n m →ₗ[ℝ]
      homogeneousTraceFreeSubmodule r n m :=
  (homogeneousPolarization r n m i j).restrict
    (fun p hp => homogeneousPolarization_mem_traceFree i j p hp)

@[simp] theorem traceFreeHomogeneousPolarization_apply_coe
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : homogeneousTraceFreeSubmodule r n m) :
    (((traceFreeHomogeneousPolarization r n m i j p).val :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
        PolynomialSpace r n) =
      polarization r n i j (p.val : PolynomialSpace r n) := rfl

theorem polynomialInner_sub_left_harmonicLift {N : ℕ}
    (p q s : MvPolynomial (Fin N) ℝ) :
    SpherePacking.Fischer.polynomialInner N (p - q) s =
      SpherePacking.Fischer.polynomialInner N p s -
        SpherePacking.Fischer.polynomialInner N q s := by
  rw [sub_eq_add_neg, SpherePacking.Fischer.polynomialInner_add_left]
  have hneg :
      SpherePacking.Fischer.polynomialInner N (-q) s =
        -SpherePacking.Fischer.polynomialInner N q s := by
    rw [← neg_one_smul ℝ q,
      SpherePacking.Fischer.polynomialInner_smul_left]
    ring
  rw [hneg]
  rfl

theorem simultaneousHarmonicProjection_polarization
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    simultaneousHarmonicProjection r n m
        (homogeneousPolarization r n m i j p) =
      traceFreeHomogeneousPolarization r n m i j
        (simultaneousHarmonicProjection r n m p) := by
  let A := simultaneousHarmonicProjection r n m
    (homogeneousPolarization r n m i j p)
  let B := traceFreeHomogeneousPolarization r n m i j
    (simultaneousHarmonicProjection r n m p)
  have hpair (q : homogeneousTraceFreeSubmodule r n m) :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (A.val : PolynomialSpace r n) (q.val : PolynomialSpace r n) =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (B.val : PolynomialSpace r n) (q.val : PolynomialSpace r n) := by
    calc
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (A.val : PolynomialSpace r n) (q.val : PolynomialSpace r n) =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (polarization r n i j (p : PolynomialSpace r n))
          (q.val : PolynomialSpace r n) :=
        simultaneousHarmonicProjection_polynomialInner
          (homogeneousPolarization r n m i j p) q
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (polarization r n j i (q.val : PolynomialSpace r n)) :=
        polynomialInner_polarization_harmonicLift i j _ _
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          ((simultaneousHarmonicProjection r n m p).val :
            PolynomialSpace r n)
          (polarization r n j i (q.val : PolynomialSpace r n)) :=
        (simultaneousHarmonicProjection_polynomialInner p
          (traceFreeHomogeneousPolarization r n m j i q)).symm
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (B.val : PolynomialSpace r n)
          (q.val : PolynomialSpace r n) :=
        (polynomialInner_polarization_harmonicLift i j _ _).symm
  have hzero :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (((A - B).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
              PolynomialSpace r n)
          (((A - B).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
              PolynomialSpace r n) = 0 := by
    change SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      ((A.val : PolynomialSpace r n) - (B.val : PolynomialSpace r n))
      (((A - B).val :
        SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
          PolynomialSpace r n) = 0
    rw [polynomialInner_sub_left_harmonicLift,
      hpair (A - B), sub_self]
  change A = B
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Subtype.ext
  exact (SpherePacking.Fischer.polynomialInner_self_eq_zero
    ((r + 1) * n) _).mp hzero

theorem simultaneousHarmonicProjection_polarization_coe
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    (((simultaneousHarmonicProjection r n m
      (homogeneousPolarization r n m i j p)).val :
        SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
          PolynomialSpace r n) =
      polarization r n i j
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) := by
  exact congrArg
    (fun q : homogeneousTraceFreeSubmodule r n m =>
      (q.val : PolynomialSpace r n))
    (simultaneousHarmonicProjection_polarization i j p)

theorem simultaneousHarmonicProjection_rowWeight
    {r n m : ℕ} (i : Fin (r + 1)) (c : ℝ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (hp : rowEuler r n i (p : PolynomialSpace r n) =
      c • (p : PolynomialSpace r n)) :
    rowEuler r n i
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) =
      c • ((simultaneousHarmonicProjection r n m p).val :
        PolynomialSpace r n) := by
  have hhom : homogeneousPolarization r n m i i p = c • p := by
    apply Subtype.ext
    simpa [polarization_self] using hp
  calc
    rowEuler r n i
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) =
      polarization r n i i
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) := by rw [polarization_self]
    _ = (((simultaneousHarmonicProjection r n m
      (homogeneousPolarization r n m i i p)).val :
        SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
          PolynomialSpace r n) :=
      (simultaneousHarmonicProjection_polarization_coe i i p).symm
    _ = c • ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) := by
      rw [hhom, map_smul]
      rfl

theorem simultaneousHarmonicProjection_polarization_eq_zero
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (hp : polarization r n i j (p : PolynomialSpace r n) = 0) :
    polarization r n i j
      ((simultaneousHarmonicProjection r n m p).val :
        PolynomialSpace r n) = 0 := by
  have hhom : homogeneousPolarization r n m i j p = 0 := by
    apply Subtype.ext
    exact hp
  calc
    polarization r n i j
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) =
      (((simultaneousHarmonicProjection r n m
        (homogeneousPolarization r n m i j p)).val :
          SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
            PolynomialSpace r n) :=
        (simultaneousHarmonicProjection_polarization_coe i j p).symm
    _ = 0 := by rw [hhom, map_zero]; rfl

def homogeneousYoungHighestWeightSubmodule {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.Homogeneous ((r + 1) * n)
        (∑ i, lam i)) :=
  (rowWeightSubmodule (n := n) lam ⊓ highestWeightSubmodule r n).comap
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ i, lam i)).subtype

@[simp] theorem mem_homogeneousYoungHighestWeightSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n)
      (∑ i, lam i)) :
    p ∈ homogeneousYoungHighestWeightSubmodule (n := n) lam ↔
      (∀ i : Fin (r + 1),
        rowEuler r n i (p : PolynomialSpace r n) =
          (lam i : ℝ) • (p : PolynomialSpace r n)) ∧
      (∀ i j : Fin (r + 1), i < j →
        polarization r n i j (p : PolynomialSpace r n) = 0) := by
  change
    (p : PolynomialSpace r n) ∈
      rowWeightSubmodule lam ⊓ highestWeightSubmodule r n ↔ _
  simp only [Submodule.mem_inf, mem_rowWeightSubmodule,
    mem_highestWeightSubmodule]

def harmonicYoungHighestWeightEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n) lam where
  toFun p :=
    ⟨youngHomogeneousEmbedding lam p,
      (mem_homogeneousYoungHighestWeightSubmodule lam
        (youngHomogeneousEmbedding lam p)).mpr
        ⟨((mem_harmonicYoungSubmodule lam
          (p : PolynomialSpace r n)).mp p.property).2.1,
          ((mem_harmonicYoungSubmodule lam
            (p : PolynomialSpace r n)).mp p.property).2.2.2⟩⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (youngHomogeneousEmbedding lam) p q
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (youngHomogeneousEmbedding lam) c p

def youngHarmonicLift {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    homogeneousYoungHighestWeightSubmodule (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam where
  toFun p :=
    ⟨((simultaneousHarmonicProjection r n (∑ i, lam i)
      p.val).val : PolynomialSpace r n), by
      rw [mem_harmonicYoungSubmodule]
      have hseed :=
        (mem_homogeneousYoungHighestWeightSubmodule lam p.val).mp
          p.property
      refine ⟨(simultaneousHarmonicProjection r n
        (∑ i, lam i) p.val).val.property, ?_, ?_, ?_⟩
      · intro i
        exact simultaneousHarmonicProjection_rowWeight i (lam i)
          p.val (hseed.1 i)
      · intro i j
        exact simultaneousHarmonicProjection_traceOperator p.val i j
      · intro i j hij
        exact simultaneousHarmonicProjection_polarization_eq_zero
          i j p.val (hseed.2 i j hij)⟩
  map_add' p q := by
    apply Subtype.ext
    change
      (((simultaneousHarmonicProjection r n (∑ i, lam i)
          (p.val + q.val)).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n)
              (∑ i, lam i)) : PolynomialSpace r n) = _
    rw [map_add]
    rfl
  map_smul' c p := by
    apply Subtype.ext
    change
      (((simultaneousHarmonicProjection r n (∑ i, lam i)
          (c • p.val)).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n)
              (∑ i, lam i)) : PolynomialSpace r n) = _
    rw [map_smul]
    rfl

@[simp] theorem youngHarmonicLift_harmonicYoung
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    youngHarmonicLift lam (harmonicYoungHighestWeightEmbedding lam p) = p := by
  apply Subtype.ext
  let q : homogeneousTraceFreeSubmodule r n (∑ i, lam i) :=
    ⟨youngHomogeneousEmbedding lam p,
      (mem_homogeneousTraceFreeSubmodule
        (youngHomogeneousEmbedding lam p)).mpr
        ((mem_harmonicYoungSubmodule lam
          (p : PolynomialSpace r n)).mp p.property).2.2.1⟩
  change
    (((simultaneousHarmonicProjection r n (∑ i, lam i) q.val).val :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n)
        (∑ i, lam i)) : PolynomialSpace r n) =
      (p : PolynomialSpace r n)
  rw [simultaneousHarmonicProjection_traceFree]
  rfl

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Tableaux

def BoundedTableau (μ : YoungDiagram) (n : ℕ) :=
  {T : SemistandardYoungTableau μ //
    ∀ i j : ℕ, (i, j) ∈ μ → T i j < n}

def BoundedTableau.cellEntry {μ : YoungDiagram} {n : ℕ}
    (T : BoundedTableau μ n) (c : μ.cells) : Fin n :=
  ⟨T.val c.val.1 c.val.2, T.property c.val.1 c.val.2 c.property⟩

theorem boundedTableau_cellEntry_injective (μ : YoungDiagram) (n : ℕ) :
    Function.Injective
      (fun T : BoundedTableau μ n => T.cellEntry) := by
  intro S T h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i, j) ∈ μ
  · let c : μ.cells := ⟨(i, j), hc⟩
    exact congrArg Fin.val (congrFun h c)
  · rw [S.val.zeros hc, T.val.zeros hc]

instance boundedTableau_finite (μ : YoungDiagram) (n : ℕ) :
    Finite (BoundedTableau μ n) :=
  Finite.of_injective _ (boundedTableau_cellEntry_injective μ n)

noncomputable instance boundedTableau_fintype (μ : YoungDiagram) (n : ℕ) :
    Fintype (BoundedTableau μ n) := Fintype.ofFinite _

end Tableaux

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators

theorem mem_youngMultihomogeneousSubmodule_iff_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : PolynomialSpace r n) :
    p ∈ youngMultihomogeneousSubmodule n lam ↔
      ∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p := by
  constructor
  · intro hp i
    exact youngMultihomogeneous_rowEuler lam ⟨p, hp⟩ i
  · intro hp
    change p.support ⊆ youngMultihomogeneousExponents n lam
    intro d hd
    have hdne : p.coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    have hdegree : ∀ i : Fin (r + 1),
        (rowExponent d i).degree = lam i := by
      intro i
      have heuler := congrArg ((fun p => AddMonoidAlgebra.coeff p d)) (hp i)
      rw [coeff_rowEuler, MvPolynomial.coeff_smul] at heuler
      have hmul :
          ((rowExponent d i).degree : ℝ) * p.coeff d =
            (lam i : ℝ) * p.coeff d := by
        simpa [nsmul_eq_mul] using heuler
      exact_mod_cast mul_right_cancel₀ hdne hmul
    unfold youngMultihomogeneousExponents
    rw [Finset.mem_image]
    exact ⟨fun i => rowExponent d i,
      (mem_rowDegreeFamilies lam _).mpr hdegree,
      flattenRowExponents_rowExponent d⟩

theorem polarization_mul_euler {r n : ℕ}
    (i j : Fin (r + 1)) (p q : PolynomialSpace r n) :
    polarization r n i j (p * q) =
      polarization r n i j p * q + p * polarization r n i j q := by
  classical
  simp only [polarization_apply, MvPolynomial.pderiv_mul,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

theorem polarization_X_euler {r n : ℕ}
    (i j a : Fin (r + 1)) (k : Fin n) :
    polarization r n i j (MvPolynomial.X (variableIndex a k)) =
      if j = a then MvPolynomial.X (variableIndex i k) else 0 := by
  classical
  by_cases h : j = a
  · subst a
    simp [polarization_apply, MvPolynomial.pderiv_X, Pi.single_apply,
      variableIndex_eq_iff_harmonicLift]
  · have h' : a ≠ j := Ne.symm h
    simp [polarization_apply, MvPolynomial.pderiv_X,
      variableIndex_eq_iff_harmonicLift, h, h']

theorem rowEuler_polarization_commutator {r n : ℕ}
    (a i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n a (polarization r n i j p) =
      polarization r n i j (rowEuler r n a p) +
        (if a = i then polarization r n i j p else 0) -
          (if a = j then polarization r n i j p else 0) := by
  classical
  let S : PolynomialSpace r n :=
    ∑ k : Fin n,
      MvPolynomial.X (variableIndex a k) *
        polarization r n i j
          (MvPolynomial.pderiv (variableIndex a k) p)
  have hleft :
      rowEuler r n a (polarization r n i j p) =
        (if a = i then polarization r n i j p else 0) + S := by
    rw [rowEuler_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add,
      Finset.sum_add_distrib]
    by_cases hai : a = i
    · subst a
      simp [S, polarization_apply]
    · simp [hai, S]
  have hright :
      polarization r n i j (rowEuler r n a p) =
        (if j = a then polarization r n i j p else 0) + S := by
    rw [rowEuler_apply, map_sum]
    simp_rw [polarization_mul_euler, polarization_X_euler,
      Finset.sum_add_distrib]
    by_cases hja : j = a
    · subst a
      simp [S, polarization_apply]
    · simp [hja, S]
  rw [hleft, hright]
  by_cases hai : a = i
  · subst i
    by_cases hja : j = a
    · subst j
      simp <;> abel
    · have haj : a ≠ j := Ne.symm hja
      simp [hja, haj] <;> abel
  · by_cases hja : j = a
    · subst j
      simp [hai] <;> abel
    · have haj : a ≠ j := Ne.symm hja
      simp [hai, hja, haj] <;> abel

theorem polarization_mem_youngMultihomogeneous_transfer
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i ≠ j)
    {p : PolynomialSpace r n}
    (hp : p ∈ youngMultihomogeneousSubmodule n
      (Function.update lam j (lam j + 1))) :
    polarization r n i j p ∈ youngMultihomogeneousSubmodule n
      (Function.update lam i (lam i + 1)) := by
  have hweight :=
    (mem_youngMultihomogeneousSubmodule_iff_rowEuler
      (Function.update lam j (lam j + 1)) p).mp hp
  apply
    (mem_youngMultihomogeneousSubmodule_iff_rowEuler
      (Function.update lam i (lam i + 1)) _).mpr
  intro k
  rw [rowEuler_polarization_commutator, hweight k, map_smul]
  by_cases hki : k = i
  · subst k
    have hji : j ≠ i := Ne.symm hij
    simp [Function.update, hji, hij, Nat.cast_add, add_smul]
  · by_cases hkj : k = j
    · subst k
      have hji : j ≠ i := Ne.symm hij
      simp [Function.update, hji, hij, Nat.cast_add, add_smul]
    · have hki' : i ≠ k := Ne.symm hki
      have hkj' : j ≠ k := Ne.symm hkj
      simp [Function.update, hki, hkj, hki', hkj']

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def twoRowJointHarmonicSubmodule (n i j : ℕ) :
    Submodule ℝ (youngMultihomogeneousSubmodule n ![i, j]) :=
  (traceFreeSubmodule 1 n).comap
    (youngMultihomogeneousSubmodule n ![i, j]).subtype

abbrev TwoRowJointHarmonicSpace (n i j : ℕ) :=
  ↥(twoRowJointHarmonicSubmodule n i j)

def twoRowJointHarmonicHomogeneousEmbedding (n i j : ℕ) :
    TwoRowJointHarmonicSpace n i j →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous (2 * n) (i + j) where
  toFun p := ⟨(p.val : PolynomialSpace 1 n), by
    simpa [Fin.sum_univ_succ] using
      (youngMultihomogeneous_isHomogeneous ![i, j] p.val)⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

theorem twoRowJointHarmonicHomogeneousEmbedding_injective
    (n i j : ℕ) :
    Function.Injective (twoRowJointHarmonicHomogeneousEmbedding n i j) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous (2 * n) (i + j) =>
      (z : PolynomialSpace 1 n)) h

instance twoRowJointHarmonicSpace_finiteDimensional
    (n i j : ℕ) :
    FiniteDimensional ℝ (TwoRowJointHarmonicSpace n i j) :=
  FiniteDimensional.of_injective
    (twoRowJointHarmonicHomogeneousEmbedding n i j)
    (twoRowJointHarmonicHomogeneousEmbedding_injective n i j)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

section DoubleQuadraticRoots

open Polynomial Module

variable {R : Type*} [CommRing R]

def quadPoly (a : R) : R[X] := X ^ 2 + C a

abbrev QuadRoot (a : R) := AdjoinRoot (quadPoly a)

instance quadRoot_nontrivial [IsDomain R] (a : R) : Nontrivial (QuadRoot a) :=
  AdjoinRoot.nontrivial (quadPoly a) (by
    rw [quadPoly, Polynomial.degree_X_pow_add_C (by norm_num : 0 < (2 : ℕ))]
    norm_num)

variable [IsDomain R]

end DoubleQuadraticRoots

end

noncomputable section

set_option autoImplicit false

theorem youngMultihomogeneous_pderiv_eq_zero_of_rowDegree_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (a : Fin (r + 1)) (ha : lam a = 0) (k : Fin n) :
    MvPolynomial.pderiv (variableIndex a k)
      (p : PolynomialSpace r n) = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_pderiv]
  have hcoeff :
      (p : PolynomialSpace r n).coeff
          (d + Finsupp.single (variableIndex a k) 1) = 0 := by
    by_contra hnonzero
    have hdegree := youngMultihomogeneous_rowExponent_degree
      lam p.property hnonzero a
    have hrow :
        rowExponent (d + Finsupp.single (variableIndex a k) 1) a = 0 :=
      (Finsupp.degree_eq_zero_iff _).mp (hdegree.trans ha)
    have hcoordinate := congrArg (fun e : Fin n →₀ ℕ => e k) hrow
    simp [rowExponent_apply] at hcoordinate
  simp [hcoeff]

theorem youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (a b : Fin (r + 1)) (hb : lam b = 0) :
    polarization r n a b (p : PolynomialSpace r n) = 0 := by
  rw [polarization_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [youngMultihomogeneous_pderiv_eq_zero_of_rowDegree_zero
    lam p b hb k, mul_zero]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace BranchingDimension

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherYoungGraphAssembly
open MetricCodes.Spherical.MixedTensorRepresentations

def FullBranchWeight {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  { mu : (∀ i : Fin (r + 1), Fin (lam i + 1)) //
      ∀ i : Fin r, lam i.succ ≤ (mu i.castSucc).val }

instance fullBranchWeight_fintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (FullBranchWeight lam) := by
  classical
  unfold FullBranchWeight
  infer_instance

noncomputable instance fullBranchWeight_decidableEq {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : DecidableEq (FullBranchWeight lam) :=
  Classical.decEq _

def fullBranchSignature {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) : Fin (r + 1) → ℕ :=
  fun i => (mu.val i).val

theorem fullBranchSignature_le {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) (i : Fin (r + 1)) :
    fullBranchSignature mu i ≤ lam i := by
  have h := (mu.val i).isLt
  exact Nat.lt_succ_iff.mp h

theorem fullBranchSignature_succ_le {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) (i : Fin r) :
    lam i.succ ≤ fullBranchSignature mu i.castSucc :=
  mu.property i

theorem fullBranchSignature_antitone {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) : Antitone (fullBranchSignature mu) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (fullBranchSignature_le mu i.succ).trans
    (fullBranchSignature_succ_le mu i)

def fullBranchOfInterlaces {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) : FullBranchWeight lam := by
  let signature : Fin (r + 1) → ℕ := Fin.snoc mu 0
  let weight : ∀ i : Fin (r + 1), Fin (lam i + 1) :=
    fun i => ⟨signature i, by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [signature]
      · simp [signature]
        exact (h j).1⟩
  refine ⟨weight, ?_⟩
  intro i
  change lam i.succ ≤ signature i.castSucc
  simpa [signature] using (h i).2

@[simp] theorem fullBranchOfInterlaces_castSucc {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) (i : Fin r) :
    fullBranchSignature (fullBranchOfInterlaces mu h) i.castSucc =
      mu i := by
  simp [fullBranchOfInterlaces, fullBranchSignature]

@[simp] theorem fullBranchOfInterlaces_last {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) :
    fullBranchSignature (fullBranchOfInterlaces mu h) (Fin.last r) =
      0 := by
  simp [fullBranchOfInterlaces, fullBranchSignature]

theorem fullBranchOfInterlaces_signature {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) :
    fullBranchSignature (fullBranchOfInterlaces mu h) = Fin.snoc mu 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

def WeylBranchingRecurrence {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) : Prop :=
  Weyl.dimension n lam =
    ∑ mu : FullBranchWeight lam,
      Weyl.dimension (n - 1) (fullBranchSignature mu)

end BranchingDimension

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def polynomialRealPart {σ : Type*} :
    MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap Complex.reLm).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap)

def polynomialImaginaryPart {σ : Type*} :
    MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap Complex.imLm).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap)

@[simp] theorem coeff_polynomialRealPart {σ : Type*}
    (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (polynomialRealPart p).coeff d = (p.coeff d).re := rfl

@[simp] theorem coeff_polynomialImaginaryPart {σ : Type*}
    (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (polynomialImaginaryPart p).coeff d = (p.coeff d).im := rfl

theorem polynomialRealPart_ne_zero_or_polynomialImaginaryPart_ne_zero
    {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    polynomialRealPart p ≠ 0 ∨ polynomialImaginaryPart p ≠ 0 := by
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hp
  by_cases hre : (p.coeff d).re = 0
  · right
    intro him
    have hi : (p.coeff d).im = 0 := by
      simpa using congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) him
    apply hd
    apply Complex.ext <;> simp [hre, hi]
  · left
    intro hreal
    exact hre (by
      simpa using congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) hreal)

theorem polynomialRealPart_pderiv {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialRealPart (MvPolynomial.pderiv i p) =
      MvPolynomial.pderiv i (polynomialRealPart p) := by
  apply MvPolynomial.ext
  intro d
  simp [MvPolynomial.coeff_pderiv, Complex.mul_re]

theorem polynomialImaginaryPart_pderiv {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialImaginaryPart (MvPolynomial.pderiv i p) =
      MvPolynomial.pderiv i (polynomialImaginaryPart p) := by
  apply MvPolynomial.ext
  intro d
  simp [MvPolynomial.coeff_pderiv, Complex.mul_im]

theorem polynomialRealPart_X_mul {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialRealPart (MvPolynomial.X i * p) =
      MvPolynomial.X i * polynomialRealPart p := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases h : d i = 0 <;> simp [MvPolynomial.coeff_X_mul', h]

theorem polynomialImaginaryPart_X_mul {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialImaginaryPart (MvPolynomial.X i * p) =
      MvPolynomial.X i * polynomialImaginaryPart p := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases h : d i = 0 <;> simp [MvPolynomial.coeff_X_mul', h]

theorem polynomialRealPart_isHomogeneous {σ : Type*}
    {p : MvPolynomial σ ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) :
    (polynomialRealPart p).IsHomogeneous k := by
  intro d hd
  apply hp
  intro hzero
  exact hd (by simp [hzero])

theorem polynomialImaginaryPart_isHomogeneous {σ : Type*}
    {p : MvPolynomial σ ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) :
    (polynomialImaginaryPart p).IsHomogeneous k := by
  intro d hd
  apply hp
  intro hzero
  exact hd (by simp [hzero])

def complexRowEuler {r n : ℕ} (i : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ j : Fin n,
    MvPolynomial.X (variableIndex i j) *
      MvPolynomial.pderiv (variableIndex i j) p

def complexTraceOperator {r n : ℕ} (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ k : Fin n,
    MvPolynomial.pderiv (variableIndex i k)
      (MvPolynomial.pderiv (variableIndex j k) p)

def complexPolarization {r n : ℕ} (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ k : Fin n,
    MvPolynomial.X (variableIndex i k) *
      MvPolynomial.pderiv (variableIndex j k) p

theorem polynomialRealPart_complexRowEuler {r n : ℕ}
    (i : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialRealPart (complexRowEuler i p) =
      rowEuler r n i (polynomialRealPart p) := by
  simp only [complexRowEuler, map_sum, polynomialRealPart_X_mul,
    polynomialRealPart_pderiv, rowEuler_apply]

theorem polynomialImaginaryPart_complexRowEuler {r n : ℕ}
    (i : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialImaginaryPart (complexRowEuler i p) =
      rowEuler r n i (polynomialImaginaryPart p) := by
  simp only [complexRowEuler, map_sum, polynomialImaginaryPart_X_mul,
    polynomialImaginaryPart_pderiv, rowEuler_apply]

theorem polynomialRealPart_complexTraceOperator {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialRealPart (complexTraceOperator i j p) =
      traceOperator r n i j (polynomialRealPart p) := by
  simp only [complexTraceOperator, map_sum, polynomialRealPart_pderiv,
    traceOperator_apply]

theorem polynomialImaginaryPart_complexTraceOperator {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialImaginaryPart (complexTraceOperator i j p) =
      traceOperator r n i j (polynomialImaginaryPart p) := by
  simp only [complexTraceOperator, map_sum,
    polynomialImaginaryPart_pderiv, traceOperator_apply]

theorem polynomialRealPart_complexPolarization {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialRealPart (complexPolarization i j p) =
      polarization r n i j (polynomialRealPart p) := by
  simp only [complexPolarization, map_sum, polynomialRealPart_X_mul,
    polynomialRealPart_pderiv, polarization_apply]

theorem polynomialImaginaryPart_complexPolarization {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialImaginaryPart (complexPolarization i j p) =
      polarization r n i j (polynomialImaginaryPart p) := by
  simp only [complexPolarization, map_sum,
    polynomialImaginaryPart_X_mul, polynomialImaginaryPart_pderiv,
    polarization_apply]

structure ComplexHighestWeightWitness {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) where
  polynomial : MvPolynomial (Fin ((r + 1) * n)) ℂ
  nonzero : polynomial ≠ 0
  homogeneous : polynomial.IsHomogeneous (∑ i, lam i)
  rowEuler : ∀ i : Fin (r + 1),
    complexRowEuler i polynomial = (lam i : ℝ) • polynomial
  traceFree : ∀ i j : Fin (r + 1),
    complexTraceOperator i j polynomial = 0
  highestWeight : ∀ i j : Fin (r + 1), i < j →
    complexPolarization i j polynomial = 0

theorem ComplexHighestWeightWitness.realPart_mem {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    polynomialRealPart w.polynomial ∈
      harmonicYoungSubmodule (n := n) lam := by
  rw [mem_harmonicYoungSubmodule]
  refine ⟨polynomialRealPart_isHomogeneous w.homogeneous, ?_, ?_, ?_⟩
  · intro i
    rw [← polynomialRealPart_complexRowEuler, w.rowEuler, map_smul]
  · intro i j
    rw [← polynomialRealPart_complexTraceOperator, w.traceFree, map_zero]
  · intro i j hij
    rw [← polynomialRealPart_complexPolarization,
      w.highestWeight i j hij, map_zero]

theorem ComplexHighestWeightWitness.imaginaryPart_mem {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    polynomialImaginaryPart w.polynomial ∈
      harmonicYoungSubmodule (n := n) lam := by
  rw [mem_harmonicYoungSubmodule]
  refine ⟨polynomialImaginaryPart_isHomogeneous w.homogeneous,
    ?_, ?_, ?_⟩
  · intro i
    rw [← polynomialImaginaryPart_complexRowEuler, w.rowEuler, map_smul]
  · intro i j
    rw [← polynomialImaginaryPart_complexTraceOperator,
      w.traceFree, map_zero]
  · intro i j hij
    rw [← polynomialImaginaryPart_complexPolarization,
      w.highestWeight i j hij, map_zero]

theorem exists_nonzero_harmonicYoung_of_complexWitness {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    ∃ p : HarmonicYoungSpace (n := n) lam, p ≠ 0 := by
  rcases polynomialRealPart_ne_zero_or_polynomialImaginaryPart_ne_zero
    w.nonzero with hreal | himaginary
  · refine ⟨⟨polynomialRealPart w.polynomial, w.realPart_mem⟩, ?_⟩
    intro hzero
    exact hreal (congrArg Subtype.val hzero)
  · refine ⟨⟨polynomialImaginaryPart w.polynomial, w.imaginaryPart_mem⟩,
      ?_⟩
    intro hzero
    exact himaginary (congrArg Subtype.val hzero)

theorem finrank_harmonicYoung_pos_of_complexWitness {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    0 < Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) := by
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    (exists_nonzero_harmonicYoung_of_complexWitness w)

def nullEvenCoordinate {m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin m) : Fin n :=
  ⟨2 * i.val, by have hi := i.isLt; omega⟩

def nullOddCoordinate {m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin m) : Fin n :=
  ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩

@[simp] theorem nullEvenCoordinate_inj {m n : ℕ} (hn : 2 * m ≤ n)
    {i j : Fin m} : nullEvenCoordinate hn i = nullEvenCoordinate hn j ↔
      i = j := by
  constructor
  · intro h
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp [nullEvenCoordinate] at hval
    omega
  · intro h
    exact congrArg (nullEvenCoordinate hn) h

@[simp] theorem nullOddCoordinate_inj {m n : ℕ} (hn : 2 * m ≤ n)
    {i j : Fin m} : nullOddCoordinate hn i = nullOddCoordinate hn j ↔
      i = j := by
  constructor
  · intro h
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp [nullOddCoordinate] at hval
    omega
  · intro h
    exact congrArg (nullOddCoordinate hn) h

theorem nullEvenCoordinate_ne_nullOddCoordinate {m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin m) :
    nullEvenCoordinate hn i ≠ nullOddCoordinate hn j := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [nullEvenCoordinate, nullOddCoordinate] at hval
  omega

def nullCoordinateCoefficient {m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin m) (k : Fin n) : ℂ :=
  if k = nullEvenCoordinate hn i then 1
  else if k = nullOddCoordinate hn i then Complex.I
  else 0

theorem sum_nullCoordinateCoefficient_mul {m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin m) :
    (∑ k : Fin n,
      nullCoordinateCoefficient hn i k *
        nullCoordinateCoefficient hn j k) = 0 := by
  classical
  have hsplit (k : Fin n) :
      nullCoordinateCoefficient hn i k *
          nullCoordinateCoefficient hn j k =
        (if k = nullEvenCoordinate hn i then
          nullCoordinateCoefficient hn j k else 0) +
        (if k = nullOddCoordinate hn i then
          Complex.I * nullCoordinateCoefficient hn j k else 0) := by
    by_cases he : k = nullEvenCoordinate hn i
    · subst k
      have hne := nullEvenCoordinate_ne_nullOddCoordinate hn i i
      simp [nullCoordinateCoefficient, hne]
    · by_cases ho : k = nullOddCoordinate hn i
      · subst k
        have hne := nullEvenCoordinate_ne_nullOddCoordinate hn i i
        simp [nullCoordinateCoefficient, Ne.symm hne]
      · simp [nullCoordinateCoefficient, he, ho]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  by_cases hij : i = j
  · subst j
    have hne := nullEvenCoordinate_ne_nullOddCoordinate hn i i
    simp [nullCoordinateCoefficient, Ne.symm hne,
      Complex.I_mul_I]
  · have heven :
        nullEvenCoordinate hn i ≠ nullEvenCoordinate hn j :=
      fun h => hij ((nullEvenCoordinate_inj hn).mp h)
    have hodd :
        nullOddCoordinate hn i ≠ nullOddCoordinate hn j :=
      fun h => hij ((nullOddCoordinate_inj hn).mp h)
    have heo := nullEvenCoordinate_ne_nullOddCoordinate hn i j
    have hoe : nullOddCoordinate hn i ≠ nullEvenCoordinate hn j :=
      Ne.symm (nullEvenCoordinate_ne_nullOddCoordinate hn j i)
    simp [nullCoordinateCoefficient, heven, hodd, heo, hoe]

theorem variableIndex_eq_iff {r n : ℕ}
    (i j : Fin (r + 1)) (k l : Fin n) :
    variableIndex i k = variableIndex j l ↔ i = j ∧ k = l := by
  constructor
  · intro h
    have hp : (i, k) = (j, l) :=
      variableIndex_injective (r := r) (n := n) h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def nullRowLinearForm {r m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin (r + 1)) (j : Fin m) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ k : Fin n,
    MvPolynomial.C (nullCoordinateCoefficient hn j k) *
      MvPolynomial.X (variableIndex i k)

theorem pderiv_nullRowLinearForm {r m n : ℕ}
    (hn : 2 * m ≤ n) (h i : Fin (r + 1))
    (j : Fin m) (k : Fin n) :
    MvPolynomial.pderiv (variableIndex h k)
        (nullRowLinearForm hn i j) =
      if h = i then MvPolynomial.C (nullCoordinateCoefficient hn j k)
      else 0 := by
  classical
  unfold nullRowLinearForm
  simp only [map_sum, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, zero_mul, zero_add,
    MvPolynomial.pderiv_X, Pi.single_apply,
    variableIndex_eq_iff]
  by_cases hi : h = i
  · subst i
    simp
  · simp [hi, Ne.symm hi]

def nullSubstitution {r m n : ℕ} (hn : 2 * m ≤ n) :
    MvPolynomial (Fin (r + 1) × Fin m) ℂ →ₐ[ℂ]
      MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.aeval fun z => nullRowLinearForm hn z.1 z.2

@[simp] theorem nullSubstitution_X {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (j : Fin m) :
    nullSubstitution (r := r) hn (MvPolynomial.X (i, j)) =
      nullRowLinearForm hn i j := by
  simp [nullSubstitution]

theorem pderiv_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (k : Fin n)
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    MvPolynomial.pderiv (variableIndex i k)
        (nullSubstitution (r := r) hn q) =
      ∑ j : Fin m,
        MvPolynomial.C (nullCoordinateCoefficient hn j k) *
          nullSubstitution hn
            (MvPolynomial.pderiv (i, j) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
      simp [nullSubstitution]
  | add p q hp hq =>
      simp [hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X q z hq =>
      rcases z with ⟨h, j⟩
      simp only [map_mul, nullSubstitution_X,
        MvPolynomial.pderiv_mul, hq,
        pderiv_nullRowLinearForm,
        MvPolynomial.pderiv_X, Pi.single_apply,
        Prod.mk.injEq, map_add, map_mul,
        nullSubstitution_X]
      by_cases hrow : i = h
      · subst h
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          ring
        · simp [mul_ite, mul_comm]
      · have hrow' : h ≠ i := Ne.symm hrow
        simp only [hrow, hrow', false_and, ↓reduceIte,
          map_zero, mul_zero, add_zero]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring

theorem complexTraceOperator_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    complexTraceOperator i j (nullSubstitution hn q) = 0 := by
  classical
  unfold complexTraceOperator
  simp_rw [pderiv_nullSubstitution hn j,
    map_sum, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, zero_mul, zero_add,
    pderiv_nullSubstitution hn i,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hnull :
      (∑ k : Fin n,
        (MvPolynomial.C (nullCoordinateCoefficient hn b k) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) *
            MvPolynomial.C (nullCoordinateCoefficient hn a k)) = 0 := by
    simp_rw [← map_mul]
    rw [← map_sum, sum_nullCoordinateCoefficient_mul hn b a, map_zero]
  rw [hnull, zero_mul]

def sourcePolarization {r m : ℕ} (i j : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    MvPolynomial (Fin (r + 1) × Fin m) ℂ :=
  ∑ a : Fin m, MvPolynomial.X (i, a) * MvPolynomial.pderiv (j, a) q

theorem complexPolarization_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    complexPolarization i j (nullSubstitution hn q) =
      nullSubstitution hn (sourcePolarization i j q) := by
  classical
  unfold complexPolarization sourcePolarization
  simp_rw [pderiv_nullSubstitution hn j, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [map_sum, map_mul, nullSubstitution_X]
  apply Finset.sum_congr rfl
  intro a _
  rw [nullRowLinearForm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem nullRowLinearForm_eq_even_add_I_odd {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (j : Fin m) :
    nullRowLinearForm hn i j =
      MvPolynomial.X (variableIndex i (nullEvenCoordinate hn j)) +
        MvPolynomial.C Complex.I *
          MvPolynomial.X (variableIndex i (nullOddCoordinate hn j)) := by
  classical
  unfold nullRowLinearForm
  have hsplit (k : Fin n) :
      MvPolynomial.C (nullCoordinateCoefficient hn j k) *
          MvPolynomial.X (variableIndex i k) =
        (if k = nullEvenCoordinate hn j then
          MvPolynomial.X (variableIndex i k) else 0) +
        (if k = nullOddCoordinate hn j then
          MvPolynomial.C Complex.I *
            MvPolynomial.X (variableIndex i k) else 0) := by
    by_cases he : k = nullEvenCoordinate hn j
    · subst k
      have hne := nullEvenCoordinate_ne_nullOddCoordinate hn j j
      simp [nullCoordinateCoefficient, hne]
    · by_cases ho : k = nullOddCoordinate hn j
      · subst k
        have hne := nullEvenCoordinate_ne_nullOddCoordinate hn j j
        simp [nullCoordinateCoefficient, Ne.symm hne]
      · simp [nullCoordinateCoefficient, he, ho]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']

def nullRetraction {r m n : ℕ} (hn : 2 * m ≤ n) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (r + 1) × Fin m) ℂ :=
  MvPolynomial.aeval fun z =>
    let ik := (finProdFinEquiv (m := r + 1) (n := n)).symm z
    ∑ a : Fin m,
      if ik.2 = nullEvenCoordinate hn a then
        MvPolynomial.X (ik.1, a) else 0

@[simp] theorem nullRetraction_X_variableIndex {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (k : Fin n) :
    nullRetraction hn (MvPolynomial.X (variableIndex i k)) =
      ∑ a : Fin m,
        if k = nullEvenCoordinate hn a then
          MvPolynomial.X (i, a) else 0 := by
  simp only [nullRetraction, MvPolynomial.aeval_X]
  change
    (∑ a : Fin m,
      if ((finProdFinEquiv (m := r + 1) (n := n)).symm
          ((finProdFinEquiv (m := r + 1) (n := n)) (i, k))).2 =
          nullEvenCoordinate hn a then
        MvPolynomial.X (R := ℂ)
          (((finProdFinEquiv (m := r + 1) (n := n)).symm
            ((finProdFinEquiv (m := r + 1) (n := n)) (i, k))).1, a)
      else 0) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem nullRetraction_X_even {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (a : Fin m) :
    nullRetraction hn
        (MvPolynomial.X (variableIndex i (nullEvenCoordinate hn a))) =
      MvPolynomial.X (i, a) := by
  rw [nullRetraction_X_variableIndex]
  simp [nullEvenCoordinate_inj]

@[simp] theorem nullRetraction_X_odd {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (a : Fin m) :
    nullRetraction hn
        (MvPolynomial.X (variableIndex i (nullOddCoordinate hn a))) = 0 := by
  rw [nullRetraction_X_variableIndex]
  apply Finset.sum_eq_zero
  intro b _
  simp [Ne.symm (nullEvenCoordinate_ne_nullOddCoordinate hn b a)]

theorem nullRetraction_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n)
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    nullRetraction hn (nullSubstitution hn q) = q := by
  have hcomp :
      (nullRetraction hn).comp (nullSubstitution (r := r) hn) =
        AlgHom.id ℂ (MvPolynomial (Fin (r + 1) × Fin m) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro z
    rcases z with ⟨i, a⟩
    change nullRetraction hn
      (nullSubstitution hn (MvPolynomial.X (i, a))) =
        MvPolynomial.X (i, a)
    rw [nullSubstitution_X, nullRowLinearForm_eq_even_add_I_odd,
      map_add, map_mul, nullRetraction_X_even, nullRetraction_X_odd]
    simp
  exact DFunLike.congr_fun hcomp q

theorem nullSubstitution_injective {r m n : ℕ}
    (hn : 2 * m ≤ n) :
    Function.Injective (nullSubstitution (r := r) hn) :=
  Function.LeftInverse.injective (nullRetraction_nullSubstitution hn)

namespace DeterminantVectors

def evenCoordinate {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (j : Fin (r + 1)) : Fin n :=
  ⟨2 * j.val, by have := j.isLt; omega⟩

def oddCoordinate {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (j : Fin (r + 1)) : Fin n :=
  ⟨2 * j.val + 1, by have := j.isLt; omega⟩

@[simp] theorem evenCoordinate_val {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (j : Fin (r + 1)) :
    (evenCoordinate h j).val = 2 * j.val := rfl

@[simp] theorem oddCoordinate_val {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (j : Fin (r + 1)) :
    (oddCoordinate h j).val = 2 * j.val + 1 := rfl

@[simp] theorem evenCoordinate_inj {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    evenCoordinate h i = evenCoordinate h j ↔ i = j := by
  constructor
  · intro heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    simp only [evenCoordinate_val] at hv
    omega
  · rintro rfl
    rfl

@[simp] theorem oddCoordinate_inj {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    oddCoordinate h i = oddCoordinate h j ↔ i = j := by
  constructor
  · intro heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    simp only [oddCoordinate_val] at hv
    omega
  · rintro rfl
    rfl

theorem evenCoordinate_ne_oddCoordinate {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    evenCoordinate h i ≠ oddCoordinate h j := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [evenCoordinate_val, oddCoordinate_val] at hv
  omega

@[simp] theorem variableIndex_eq_iff {r n : ℕ}
    (i j : Fin (r + 1)) (a b : Fin n) :
    variableIndex i a = variableIndex j b ↔ i = j ∧ a = b := by
  constructor
  · intro heq
    have hpair : (i, a) = (j, b) := variableIndex_injective heq
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def isotropicVariable {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (i j : Fin (r + 1)) : MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.X (variableIndex i (evenCoordinate h j)) +
    MvPolynomial.C Complex.I *
      MvPolynomial.X (variableIndex i (oddCoordinate h j))

theorem isotropicVariable_isHomogeneous {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    (isotropicVariable h i j).IsHomogeneous 1 := by
  exact (MvPolynomial.isHomogeneous_X _ _).add
    ((MvPolynomial.isHomogeneous_X _ _).C_mul _)

def rowDerivation {r n : ℕ} (i j : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin n,
    (MvPolynomial.X (variableIndex i a) :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      (MvPolynomial.pderiv (variableIndex j a) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ))

@[simp] theorem rowDerivation_apply {r n : ℕ}
    (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation i j p =
      ∑ a : Fin n, MvPolynomial.X (variableIndex i a) *
        MvPolynomial.pderiv (variableIndex j a) p := by
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin n,
        (MvPolynomial.X (variableIndex i a) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          (MvPolynomial.pderiv (variableIndex j a) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem rowDerivation_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (i j a b : Fin (r + 1)) :
    rowDerivation i j (isotropicVariable h a b) =
      if j = a then isotropicVariable h i b else 0 := by
  classical
  rw [rowDerivation_apply]
  simp only [isotropicVariable, map_add, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_X]
  by_cases hja : j = a
  · subst a
    simp only [Pi.single_apply, variableIndex_eq_iff, true_and,
      mul_add, Finset.sum_add_distrib]
    simp [mul_comm]
  · have hne (c : Fin n) (d : Fin n) :
        variableIndex a d ≠ variableIndex j c := by
      intro heq
      exact hja ((variableIndex_eq_iff a j d c).mp heq).1.symm
    simp [hja, hne]

theorem derivation_prod_eq_zero {σ α : Type*}
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (s : Finset α) (f : α → MvPolynomial σ ℂ)
    (h : ∀ a ∈ s, D (f a) = 0) :
    D (∏ a ∈ s, f a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, D.leibniz,
        h a (Finset.mem_insert_self a s),
        ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]
      simp

theorem derivation_prod_update {σ α : Type*} [DecidableEq α]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (s : Finset α) (f : α → MvPolynomial σ ℂ)
    (a : α) (ha : a ∈ s)
    (h : ∀ b ∈ s, b ≠ a → D (f b) = 0) :
    D (∏ b ∈ s, f b) =
      ∏ b ∈ s, if b = a then D (f a) else f b := by
  classical
  have herase :
      D (∏ b ∈ s.erase a, f b) = 0 := by
    apply derivation_prod_eq_zero
    intro b hb
    exact h b (Finset.mem_of_mem_erase hb)
      (Finset.ne_of_mem_erase hb)
  rw [← Finset.mul_prod_erase s f ha, D.leibniz, herase]
  simp only [smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Finset.mul_prod_erase s
    (fun b => if b = a then D (f a) else f b) ha]
  simp only [if_true]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  simp [Finset.ne_of_mem_erase hb]

theorem derivation_det_singleRow {σ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (a : ι)
    (h : ∀ b c, b ≠ a → D (A b c) = 0) :
    D A.det = (A.updateRow a (fun c => D (A a c))).det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', map_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [D.leibniz, D.map_intCast]
  simp only [smul_eq_mul, mul_zero, add_zero]
  congr 1
  rw [derivation_prod_update D Finset.univ
    (fun c => A (π c) c) (π.symm a) (Finset.mem_univ _)]
  · apply Finset.prod_congr rfl
    intro c _
    by_cases hc : π c = a
    · have hc' : c = π.symm a := by
        simpa using congrArg π.symm hc
      simp [Matrix.updateRow_apply, hc, hc']
    · have hc' : c ≠ π.symm a := by
        intro hc'
        apply hc
        simp [hc']
      simp [Matrix.updateRow_apply, hc, hc']
  · intro b _ hb
    apply h
    intro heq
    apply hb
    simpa using congrArg π.symm heq

theorem derivation_det_eq_zero {σ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (A : Matrix ι ι (MvPolynomial σ ℂ))
    (h : ∀ a b, D (A a b) = 0) : D A.det = 0 := by
  classical
  rw [Matrix.det_apply', map_sum]
  apply Finset.sum_eq_zero
  intro π _
  rw [D.leibniz, D.map_intCast,
    derivation_prod_eq_zero D Finset.univ
      (fun c => A (π c) c) (fun c _ => h (π c) c)]
  simp

def minorIndex {r : ℕ} (k : Fin (r + 1))
    (i : Fin (k.val + 1)) : Fin (r + 1) :=
  ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩

def leadingMinor {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (k : Fin (r + 1)) : MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  Matrix.det (fun i j : Fin (k.val + 1) =>
    isotropicVariable h (minorIndex k i) (minorIndex k j))

theorem leadingMinor_isHomogeneous {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (k : Fin (r + 1)) :
    (leadingMinor h k).IsHomogeneous (k.val + 1) := by
  classical
  unfold leadingMinor
  erw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro π _
  have hprod :
      (∏ i : Fin (k.val + 1),
        isotropicVariable h (minorIndex k (π i)) (minorIndex k i))
          |>.IsHomogeneous (k.val + 1) := by
    convert MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k (π i)) (minorIndex k i))
      (fun _ => 1)
      (fun i _ => isotropicVariable_isHomogeneous h
        (minorIndex k (π i)) (minorIndex k i)) using 1 <;> simp
  simpa using
    hprod.C_mul (((Equiv.Perm.sign π : ℤ) : ℂ))

theorem rowDerivation_leadingMinor_upper {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (i j : Fin (r + 1)) (hij : i < j) (k : Fin (r + 1)) :
    rowDerivation i j (leadingMinor h k) = 0 := by
  classical
  unfold leadingMinor
  by_cases hj : j.val ≤ k.val
  · let jj : Fin (k.val + 1) := ⟨j.val, by omega⟩
    let ii : Fin (k.val + 1) := ⟨i.val, by
      have hijv : i.val < j.val := hij
      omega⟩
    have hjj : minorIndex k jj = j := Fin.ext rfl
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [derivation_det_singleRow
      (rowDerivation (n := n) i j)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) jj]
    · have hrow :
          (fun b : Fin (k.val + 1) =>
            rowDerivation i j
              (isotropicVariable h (minorIndex k jj) (minorIndex k b))) =
          (fun b : Fin (k.val + 1) =>
            isotropicVariable h (minorIndex k ii) (minorIndex k b)) := by
        funext b
        rw [rowDerivation_isotropicVariable, hjj, hii, if_pos rfl]
      rw [hrow]
      apply Matrix.det_updateRow_eq_zero
      intro hbad
      have hvals := congrArg Fin.val hbad
      have hijv : i.val < j.val := hij
      change i.val = j.val at hvals
      omega
    · intro a b hab
      rw [rowDerivation_isotropicVariable]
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
    rw [rowDerivation_isotropicVariable]
    have hne : j ≠ minorIndex k a := by
      intro heq
      have hv := congrArg Fin.val heq
      change j.val = a.val at hv
      have ha := a.isLt
      omega
    simp [hne]

theorem rowDerivation_leadingMinor_self {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (i : Fin (r + 1)) (k : Fin (r + 1)) :
    rowDerivation i i (leadingMinor h k) =
      if i ≤ k then leadingMinor h k else 0 := by
  classical
  unfold leadingMinor
  by_cases hi : i.val ≤ k.val
  · let ii : Fin (k.val + 1) := ⟨i.val, by omega⟩
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [if_pos (show i ≤ k from hi), derivation_det_singleRow
      (rowDerivation (n := n) i i)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) ii]
    · have hrow :
          (fun b : Fin (k.val + 1) =>
            rowDerivation i i
              (isotropicVariable h (minorIndex k ii) (minorIndex k b))) =
          (fun b : Fin (k.val + 1) =>
            isotropicVariable h (minorIndex k ii) (minorIndex k b)) := by
        funext b
        rw [rowDerivation_isotropicVariable, hii, if_pos rfl]
      erw [hrow, Matrix.updateRow_eq_self]
    · intro a b hab
      rw [rowDerivation_isotropicVariable]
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
    rw [rowDerivation_isotropicVariable]
    have hne : i ≠ minorIndex k a := by
      intro heq
      have hv := congrArg Fin.val heq
      change i.val = a.val at hv
      have ha := a.isLt
      omega
    simp [hne]

theorem isotropicVariable_eq_nullRowLinearForm {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    isotropicVariable h i j = nullRowLinearForm h i j := by
  classical
  unfold nullRowLinearForm
  have heq : evenCoordinate h j = nullEvenCoordinate h j := rfl
  have hoq : oddCoordinate h j = nullOddCoordinate h j := rfl
  have hsplit (a : Fin n) :
      MvPolynomial.C (nullCoordinateCoefficient h j a) *
          MvPolynomial.X (variableIndex i a) =
        (if a = evenCoordinate h j then
          MvPolynomial.X (variableIndex i a) else 0) +
        (if a = oddCoordinate h j then
          MvPolynomial.C Complex.I *
            MvPolynomial.X (variableIndex i a) else 0) := by
    by_cases he : a = evenCoordinate h j
    · subst a
      have hne := evenCoordinate_ne_oddCoordinate h j j
      simp [nullCoordinateCoefficient, ← heq, ← hoq, hne]
    · by_cases ho : a = oddCoordinate h j
      · subst a
        have hne := evenCoordinate_ne_oddCoordinate h j j
        simp [nullCoordinateCoefficient, ← heq, ← hoq, Ne.symm hne]
      · simp [nullCoordinateCoefficient, ← heq, ← hoq, he, ho]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  rfl

def sourceLeadingMinor {r : ℕ} (k : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ :=
  Matrix.det (fun i j : Fin (k.val + 1) =>
    MvPolynomial.X (minorIndex k i, minorIndex k j))

theorem nullSubstitution_sourceLeadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (k : Fin (r + 1)) :
    nullSubstitution h (sourceLeadingMinor k) = leadingMinor h k := by
  unfold sourceLeadingMinor leadingMinor
  erw [(nullSubstitution h).map_det]
  congr 1
  funext i j
  change nullSubstitution h
    (MvPolynomial.X (minorIndex k i, minorIndex k j)) = _
  rw [nullSubstitution_X, ← isotropicVariable_eq_nullRowLinearForm]

def diagonalEvaluation {r n : ℕ} : Fin ((r + 1) * n) → ℂ :=
  fun a =>
    let z := (finProdFinEquiv (m := r + 1) (n := n)).symm a
    if z.2.val = 2 * z.1.val then 1 else 0

@[simp] theorem diagonalEvaluation_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    diagonalEvaluation (variableIndex i j) =
      if j.val = 2 * i.val then 1 else 0 := by
  simp [diagonalEvaluation, variableIndex]

theorem eval_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    MvPolynomial.eval diagonalEvaluation (isotropicVariable h i j) =
      if i = j then 1 else 0 := by
  simp only [isotropicVariable, map_add, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, diagonalEvaluation_variableIndex,
    evenCoordinate_val, oddCoordinate_val]
  by_cases hij : i = j
  · subst j
    simp
  · have hv : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
    have heven : 2 * j.val ≠ 2 * i.val := by omega
    have hodd : 2 * j.val + 1 ≠ 2 * i.val := by omega
    simp [hij, heven, hodd]

theorem eval_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (k : Fin (r + 1)) :
    MvPolynomial.eval diagonalEvaluation (leadingMinor h k) = 1 := by
  unfold leadingMinor
  erw [(MvPolynomial.eval diagonalEvaluation).map_det]
  have hmatrix :
      (fun i j : Fin (k.val + 1) =>
        MvPolynomial.eval diagonalEvaluation
          (isotropicVariable h (minorIndex k i) (minorIndex k j))) =
        (1 : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) ℂ) := by
    ext i j
    rw [eval_isotropicVariable]
    simp [minorIndex, Fin.ext_iff, Matrix.one_apply]
  change
    Matrix.det (fun i j : Fin (k.val + 1) =>
      MvPolynomial.eval diagonalEvaluation
        (isotropicVariable h (minorIndex k i) (minorIndex k j))) = 1
  rw [hmatrix, Matrix.det_one]

def highestWeightPolynomial {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (e : Fin (r + 1) → ℕ) : MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∏ k : Fin (r + 1), leadingMinor h k ^ e k

def sourceHighestWeightPolynomial {r : ℕ}
    (e : Fin (r + 1) → ℕ) :
    MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ :=
  ∏ k : Fin (r + 1), sourceLeadingMinor k ^ e k

theorem nullSubstitution_sourceHighestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    nullSubstitution h (sourceHighestWeightPolynomial e) =
      highestWeightPolynomial h e := by
  simp [sourceHighestWeightPolynomial, highestWeightPolynomial,
    nullSubstitution_sourceLeadingMinor]

theorem complexTraceOperator_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    complexTraceOperator i j (highestWeightPolynomial h e) = 0 := by
  rw [← nullSubstitution_sourceHighestWeightPolynomial]
  exact complexTraceOperator_nullSubstitution h i j
    (sourceHighestWeightPolynomial e)

theorem rowDerivation_highestWeightPolynomial_upper {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i < j) :
    rowDerivation i j (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(rowDerivation i j).leibniz_pow,
    rowDerivation_leadingMinor_upper h i j hij k]
  simp

theorem highestWeightPolynomial_isHomogeneous_minorDegrees {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    (highestWeightPolynomial h e).IsHomogeneous
      (∑ k : Fin (r + 1), (k.val + 1) * e k) := by
  unfold highestWeightPolynomial
  apply MvPolynomial.IsHomogeneous.prod
  intro k _
  exact (leadingMinor_isHomogeneous h k).pow (e k)

theorem derivation_prod_eigen {σ α : Type*}
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (s : Finset α) (f : α → MvPolynomial σ ℂ) (c : α → ℕ)
    (h : ∀ a ∈ s, D (f a) = (c a : ℂ) • f a) :
    D (∏ a ∈ s, f a) = (∑ a ∈ s, c a : ℂ) • ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        D.leibniz, h a (Finset.mem_insert_self a s),
        ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]
      simp only [Algebra.smul_def, map_add,
        Algebra.algebraMap_self_apply]
      ring

theorem eval_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    MvPolynomial.eval diagonalEvaluation
      (highestWeightPolynomial h e) = 1 := by
  simp [highestWeightPolynomial, eval_leadingMinor]

theorem highestWeightPolynomial_ne_zero {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    highestWeightPolynomial h e ≠ 0 := by
  intro hz
  have := eval_highestWeightPolynomial h e
  simp [hz] at this

def determinantWeight {r : ℕ} (e : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : ℕ :=
  ∑ k : Fin (r + 1), if i ≤ k then e k else 0

theorem sum_determinantWeight {r : ℕ}
    (e : Fin (r + 1) → ℕ) :
    (∑ i : Fin (r + 1), determinantWeight e i) =
      ∑ k : Fin (r + 1), (k.val + 1) * e k := by
  classical
  unfold determinantWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.univ.filter (fun i : Fin (r + 1) => i ≤ k)) =
        Finset.Iic k := by
    ext i
    simp
  rw [hfilter, Finset.sum_const, Fin.card_Iic]
  simp [nsmul_eq_mul]

theorem highestWeightPolynomial_isHomogeneous {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    (highestWeightPolynomial h e).IsHomogeneous
      (∑ i : Fin (r + 1), determinantWeight e i) := by
  rw [sum_determinantWeight]
  exact highestWeightPolynomial_isHomogeneous_minorDegrees h e

theorem rowDerivation_highestWeightPolynomial_self {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) :
    rowDerivation i i (highestWeightPolynomial h e) =
      (determinantWeight e i : ℂ) • highestWeightPolynomial h e := by
  classical
  unfold highestWeightPolynomial determinantWeight
  rw [Nat.cast_sum]
  apply derivation_prod_eigen (rowDerivation i i) Finset.univ
    (fun k : Fin (r + 1) => leadingMinor h k ^ e k)
    (fun k => if i ≤ k then e k else 0)
  intro k _
  rw [(rowDerivation i i).leibniz_pow,
    rowDerivation_leadingMinor_self]
  by_cases hik : i ≤ k
  · simp only [hik, if_true]
    cases he : e k with
    | zero => simp [he]
    | succ m =>
        simp [he, Algebra.smul_def, pow_succ, smul_eq_mul]
  · simp [hik]

theorem complexPolarization_eq_rowDerivation {r n : ℕ}
    (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexPolarization i j p = rowDerivation i j p := by
  rw [rowDerivation_apply]
  rfl

theorem complexRowEuler_eq_rowDerivation {r n : ℕ}
    (i : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexRowEuler i p = rowDerivation i i p := by
  rw [rowDerivation_apply]
  rfl

def signatureExponent {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fin (r + 1) → ℕ :=
  Fin.lastCases (lam (Fin.last r))
    (fun i : Fin r => lam i.castSucc - lam i.succ)

@[simp] theorem signatureExponent_last {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    signatureExponent lam (Fin.last r) = lam (Fin.last r) := by
  simp [signatureExponent]

@[simp] theorem signatureExponent_castSucc {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin r) :
    signatureExponent lam i.castSucc =
      lam i.castSucc - lam i.succ := by
  simp [signatureExponent]

@[simp] theorem determinantWeight_last {r : ℕ}
    (e : Fin (r + 1) → ℕ) :
    determinantWeight e (Fin.last r) = e (Fin.last r) := by
  classical
  simp [determinantWeight, Fin.last_le_iff]

theorem determinantWeight_castSucc {r : ℕ}
    (e : Fin (r + 1) → ℕ) (i : Fin r) :
    determinantWeight e i.castSucc =
      e i.castSucc + determinantWeight e i.succ := by
  classical
  unfold determinantWeight
  have hsplit (k : Fin (r + 1)) :
      (if i.castSucc ≤ k then e k else 0) =
        (if k = i.castSucc then e k else 0) +
          (if i.succ ≤ k then e k else 0) := by
    by_cases hk : k = i.castSucc
    · subst k
      have hnot : ¬ i.succ ≤ i.castSucc :=
        not_le_of_gt Fin.castSucc_lt_succ
      simp [hnot]
    · have hvals : k.val ≠ i.val := by
        intro heq
        apply hk
        apply Fin.ext
        exact heq
      have hiff : i.castSucc ≤ k ↔ i.succ ≤ k := by
        change i.val ≤ k.val ↔ i.val + 1 ≤ k.val
        omega
      by_cases hs : i.succ ≤ k
      · have hc : i.castSucc ≤ k := hiff.mpr hs
        simp [hk, hs, hc]
      · have hc : ¬ i.castSucc ≤ k := fun hc => hs (hiff.mp hc)
        simp [hk, hs, hc]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']

theorem determinantWeight_signatureExponent {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    determinantWeight (signatureExponent lam) = lam := by
  funext i
  induction i using Fin.reverseInduction with
  | last => simp
  | cast i ih =>
      rw [determinantWeight_castSucc,
        signatureExponent_castSucc, ih]
      apply Nat.sub_add_cancel
      exact hdom (Fin.castSucc_lt_succ.le)

def dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    ComplexHighestWeightWitness (n := n) lam where
  polynomial := highestWeightPolynomial h (signatureExponent lam)
  nonzero := highestWeightPolynomial_ne_zero h (signatureExponent lam)
  homogeneous := by
    simpa only [determinantWeight_signatureExponent lam hdom] using
      highestWeightPolynomial_isHomogeneous h (signatureExponent lam)
  rowEuler i := by
    rw [complexRowEuler_eq_rowDerivation,
      rowDerivation_highestWeightPolynomial_self]
    have heq := congrFun
      (determinantWeight_signatureExponent lam hdom) i
    rw [heq]
    simp [Algebra.smul_def]
  traceFree i j :=
    complexTraceOperator_highestWeightPolynomial h (signatureExponent lam) i j
  highestWeight i j hij := by
    rw [complexPolarization_eq_rowDerivation]
    exact rowDerivation_highestWeightPolynomial_upper h
      (signatureExponent lam) i j hij

theorem exists_nonzero_harmonicYoung_of_antitone {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    ∃ p : HarmonicYoungSpace (n := n) lam, p ≠ 0 :=
  exists_nonzero_harmonicYoung_of_complexWitness
    (dominantHighestWeightWitness h lam hdom)

theorem finrank_harmonicYoung_pos_of_antitone {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    0 < Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) :=
  finrank_harmonicYoung_pos_of_complexWitness
    (dominantHighestWeightWitness h lam hdom)

def conjugateIsotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.X (variableIndex i (evenCoordinate h j)) -
    MvPolynomial.C Complex.I *
      MvPolynomial.X (variableIndex i (oddCoordinate h j))

theorem pderiv_even_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (isotropicVariable h i j) =
      if a = i ∧ p = j then 1 else 0 := by
  classical
  simp [isotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, variableIndex_eq_iff, evenCoordinate_inj,
    evenCoordinate_ne_oddCoordinate, Ne.symm
      (evenCoordinate_ne_oddCoordinate h p j), eq_comm]

theorem pderiv_odd_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (isotropicVariable h i j) =
      if a = i ∧ p = j then MvPolynomial.C Complex.I else 0 := by
  classical
  simp [isotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, variableIndex_eq_iff, oddCoordinate_inj,
    evenCoordinate_ne_oddCoordinate,
    Ne.symm (evenCoordinate_ne_oddCoordinate h j p), eq_comm]

def ambientPositiveRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1), (
    isotropicVariable h a p •
      ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h q)) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
        (MvPolynomial.C Complex.I :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h q))) -
    conjugateIsotropicVariable h a q •
      ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)) +
        (MvPolynomial.C Complex.I :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))))

theorem ambientPositiveRoot_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h q)) f -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h q)) f) -
          conjugateIsotropicVariable h a q *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)) := by
  classical
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin (r + 1), (
        isotropicVariable h a p •
          ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h q)) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
            (MvPolynomial.C Complex.I :
              MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h q))) -
        conjugateIsotropicVariable h a q •
          ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)) +
            (MvPolynomial.C Complex.I :
              MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))))))
        f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem ambientPositiveRoot_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q i j : Fin (r + 1)) :
    ambientPositiveRoot h p q (isotropicVariable h i j) =
      if q = j then (2 : ℂ) • isotropicVariable h i p else 0 := by
  classical
  rw [ambientPositiveRoot_apply]
  have hterm (a : Fin (r + 1)) :
      (isotropicVariable h a p *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h q))
              (isotropicVariable h i j) -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h q))
                (isotropicVariable h i j)) -
        conjugateIsotropicVariable h a q *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
              (isotropicVariable h i j) +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
                (isotropicVariable h i j))) =
        if a = i ∧ q = j then
          (2 : ℂ) • isotropicVariable h i p else 0 := by
    simp_rw [pderiv_even_isotropicVariable,
      pderiv_odd_isotropicVariable]
    by_cases ha : a = i
    · subst a
      by_cases hq : q = j
      · subst q
        by_cases hp : p = j
        · subst p
          simp [Algebra.smul_def, ← map_mul,
            Complex.I_mul_I]
          rw [map_ofNat (MvPolynomial.C :
            ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
          ring
        · simp [hp, Algebra.smul_def, ← map_mul,
            Complex.I_mul_I]
          rw [map_ofNat (MvPolynomial.C :
            ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
          ring
      · by_cases hp : p = j
        · subst p
          simp [hq, ← map_mul, Complex.I_mul_I]
        · simp [hq, hp]
    · simp [ha]
  simp_rw [hterm]
  by_cases hq : q = j <;> simp [hq]

theorem derivation_det_singleColumn {σ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (a : ι)
    (h : ∀ b c, c ≠ a → D (A b c) = 0) :
    D A.det = (A.updateCol a (fun b => D (A b a))).det := by
  rw [← Matrix.det_transpose A]
  rw [derivation_det_singleRow D A.transpose a]
  · rw [Matrix.updateRow_transpose, Matrix.det_transpose]
    congr 1
  · intro b c hb
    exact h c b hb

theorem ambientPositiveRoot_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p q : Fin (r + 1)) (hpq : p < q) (k : Fin (r + 1)) :
    ambientPositiveRoot h p q (leadingMinor h k) = 0 := by
  classical
  unfold leadingMinor
  by_cases hq : q.val ≤ k.val
  · let qq : Fin (k.val + 1) := ⟨q.val, by omega⟩
    let pp : Fin (k.val + 1) := ⟨p.val, by
      have hpqv : p.val < q.val := hpq
      omega⟩
    have hqq : minorIndex k qq = q := Fin.ext rfl
    have hpp : minorIndex k pp = p := Fin.ext rfl
    rw [derivation_det_singleColumn
      (ambientPositiveRoot h p q)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) qq]
    · have hcol :
          (fun a : Fin (k.val + 1) =>
            ambientPositiveRoot h p q
              (isotropicVariable h (minorIndex k a) (minorIndex k qq))) =
          (MvPolynomial.C (2 : ℂ) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              (fun a : Fin (k.val + 1) =>
                isotropicVariable h (minorIndex k a) (minorIndex k pp)) := by
        funext a
        rw [ambientPositiveRoot_isotropicVariable, hqq,
          if_pos rfl, hpp]
        simp [Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
      erw [hcol, Matrix.det_updateCol_smul,
        Matrix.det_updateCol_eq_zero]
      · simp
      · intro hbad
        have hvals := congrArg Fin.val hbad
        have hpqv : p.val < q.val := hpq
        change p.val = q.val at hvals
        omega
    · intro a b hb
      rw [ambientPositiveRoot_isotropicVariable]
      have hne : q ≠ minorIndex k b := by
        intro heq
        apply hb
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change q.val = b.val at hv
        exact hv.symm
      simp [hne]
  · apply derivation_det_eq_zero
    intro a b
    rw [ambientPositiveRoot_isotropicVariable]
    have hne : q ≠ minorIndex k b := by
      intro heq
      have hv := congrArg Fin.val heq
      change q.val = b.val at hv
      have hb := b.isLt
      omega
    simp [hne]

theorem ambientPositiveRoot_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p q : Fin (r + 1)) (hpq : p < q) :
    ambientPositiveRoot h p q (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(ambientPositiveRoot h p q).leibniz_pow,
    ambientPositiveRoot_leadingMinor h p q hpq k]
  simp

theorem ambientPositiveRoot_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p q : Fin (r + 1)) (hpq : p < q) :
    ambientPositiveRoot h p q
        (dominantHighestWeightWitness h lam hdom).polynomial = 0 := by
  exact ambientPositiveRoot_highestWeightPolynomial h
    (signatureExponent lam) p q hpq

def antiholomorphicDerivative {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ)) +
    (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))

@[simp] theorem antiholomorphicDerivative_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p i j : Fin (r + 1)) :
    antiholomorphicDerivative h a p (isotropicVariable h i j) = 0 := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (isotropicVariable h i j) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (isotropicVariable h i j) = 0
  rw [pderiv_even_isotropicVariable,
    pderiv_odd_isotropicVariable]
  by_cases hij : a = i ∧ p = j
  · simp [hij, ← map_mul, Complex.I_mul_I]
  · simp [hij]

def ambientSumPositiveRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1),
    (isotropicVariable h a p • antiholomorphicDerivative h a q -
      isotropicVariable h a q • antiholomorphicDerivative h a p)

theorem ambientSumPositiveRoot_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q i j : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (isotropicVariable h i j) = 0 := by
  classical
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin (r + 1),
        (isotropicVariable h a p • antiholomorphicDerivative h a q -
          isotropicVariable h a q • antiholomorphicDerivative h a p)))
        (isotropicVariable h i j) = 0
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  change
    isotropicVariable h a p *
        antiholomorphicDerivative h a q (isotropicVariable h i j) -
      isotropicVariable h a q *
        antiholomorphicDerivative h a p (isotropicVariable h i j) = 0
  simp

theorem ambientSumPositiveRoot_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q k : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (leadingMinor h k) = 0 := by
  unfold leadingMinor
  apply derivation_det_eq_zero
  intro a b
  exact ambientSumPositiveRoot_isotropicVariable h p q
    (minorIndex k a) (minorIndex k b)

theorem ambientSumPositiveRoot_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(ambientSumPositiveRoot h p q).leibniz_pow,
    ambientSumPositiveRoot_leadingMinor h p q k]
  simp

theorem ambientSumPositiveRoot_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q
        (dominantHighestWeightWitness h lam hdom).polynomial = 0 :=
  ambientSumPositiveRoot_highestWeightPolynomial h
    (signatureExponent lam) p q

theorem pderiv_outside_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a i j : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a t)
        (isotropicVariable h i j) = 0 := by
  classical
  have he : evenCoordinate h j ≠ t := by
    intro he
    have hv := congrArg Fin.val he
    have hj := j.isLt
    simp only [evenCoordinate_val] at hv
    omega
  have ho : oddCoordinate h j ≠ t := by
    intro ho
    have hv := congrArg Fin.val ho
    have hj := j.isLt
    simp only [oddCoordinate_val] at hv
    omega
  simp [isotropicVariable, variableIndex_eq_iff, he, ho]

def ambientShortPositiveRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p : Fin (r + 1)) (t : Fin n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1),
    (isotropicVariable h a p •
      (MvPolynomial.pderiv (variableIndex a t) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
      (MvPolynomial.X (variableIndex a t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) •
        antiholomorphicDerivative h a p)

theorem ambientShortPositiveRoot_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p i j : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t (isotropicVariable h i j) = 0 := by
  classical
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin (r + 1),
        (isotropicVariable h a p •
          (MvPolynomial.pderiv (variableIndex a t) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
          (MvPolynomial.X (variableIndex a t) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
            antiholomorphicDerivative h a p)))
        (isotropicVariable h i j) = 0
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  change
    isotropicVariable h a p *
      MvPolynomial.pderiv (variableIndex a t)
        (isotropicVariable h i j) -
      MvPolynomial.X (variableIndex a t) *
        antiholomorphicDerivative h a p
          (isotropicVariable h i j) = 0
  rw [pderiv_outside_isotropicVariable h a i j t ht,
    antiholomorphicDerivative_isotropicVariable]
  simp

theorem ambientShortPositiveRoot_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p k : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t (leadingMinor h k) = 0 := by
  unfold leadingMinor
  apply derivation_det_eq_zero
  intro a b
  exact ambientShortPositiveRoot_isotropicVariable h p
    (minorIndex k a) (minorIndex k b) t ht

theorem ambientShortPositiveRoot_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(ambientShortPositiveRoot h p t).leibniz_pow,
    ambientShortPositiveRoot_leadingMinor h p k t ht]
  simp

theorem ambientShortPositiveRoot_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t
        (dominantHighestWeightWitness h lam hdom).polynomial = 0 :=
  ambientShortPositiveRoot_highestWeightPolynomial h
    (signatureExponent lam) p t ht

def ambientCartan {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ambientPositiveRoot h p p

theorem ambientCartan_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p i j : Fin (r + 1)) :
    ambientCartan h p (isotropicVariable h i j) =
      if p = j then (2 : ℂ) • isotropicVariable h i p else 0 :=
  ambientPositiveRoot_isotropicVariable h p p i j

theorem ambientCartan_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p k : Fin (r + 1)) :
    ambientCartan h p (leadingMinor h k) =
      if p ≤ k then (2 : ℂ) • leadingMinor h k else 0 := by
  classical
  unfold leadingMinor
  by_cases hp : p.val ≤ k.val
  · let pp : Fin (k.val + 1) := ⟨p.val, by omega⟩
    have hpp : minorIndex k pp = p := Fin.ext rfl
    rw [if_pos (show p ≤ k from hp), derivation_det_singleColumn
      (ambientCartan h p)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) pp]
    · have hcol :
          (fun a : Fin (k.val + 1) =>
            ambientCartan h p
              (isotropicVariable h (minorIndex k a) (minorIndex k pp))) =
          (MvPolynomial.C (2 : ℂ) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              (fun a : Fin (k.val + 1) =>
                isotropicVariable h (minorIndex k a) (minorIndex k pp)) := by
        funext a
        rw [ambientCartan_isotropicVariable, hpp, if_pos rfl]
        simp [Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
      erw [hcol, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    · intro a b hb
      rw [ambientCartan_isotropicVariable]
      have hne : p ≠ minorIndex k b := by
        intro heq
        apply hb
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change p.val = b.val at hv
        exact hv.symm
      simp [hne]
  · rw [if_neg (show ¬ p ≤ k from hp)]
    apply derivation_det_eq_zero
    intro a b
    rw [ambientCartan_isotropicVariable]
    have hne : p ≠ minorIndex k b := by
      intro heq
      have hv := congrArg Fin.val heq
      change p.val = b.val at hv
      have hb := b.isLt
      omega
    simp [hne]

theorem ambientCartan_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) :
    ambientCartan h p (highestWeightPolynomial h e) =
      ((2 * determinantWeight e p : ℕ) : ℂ) •
        highestWeightPolynomial h e := by
  classical
  have hsum :
      (∑ k : Fin (r + 1), if p ≤ k then 2 * e k else 0) =
        2 * determinantWeight e p := by
    unfold determinantWeight
    calc
      (∑ k : Fin (r + 1), if p ≤ k then 2 * e k else 0) =
          ∑ k : Fin (r + 1), 2 * (if p ≤ k then e k else 0) := by
            apply Finset.sum_congr rfl
            intro k _
            split_ifs <;> simp
      _ = 2 * ∑ k : Fin (r + 1), if p ≤ k then e k else 0 := by
        rw [Finset.mul_sum]
  unfold highestWeightPolynomial
  rw [← hsum, Nat.cast_sum]
  apply derivation_prod_eigen (ambientCartan h p)
    Finset.univ
    (fun k : Fin (r + 1) => leadingMinor h k ^ e k)
    (fun k => if p ≤ k then 2 * e k else 0)
  intro k _
  rw [(ambientCartan h p).leibniz_pow,
    ambientCartan_leadingMinor]
  by_cases hpk : p ≤ k
  · simp only [hpk, if_true]
    cases he : e k with
    | zero => simp
    | succ m =>
        simp [Algebra.smul_def, pow_succ, smul_eq_mul]
        ring
  · simp [hpk]

theorem ambientCartan_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p : Fin (r + 1)) :
    ambientCartan h p (dominantHighestWeightWitness h lam hdom).polynomial =
      ((2 * lam p : ℕ) : ℂ) •
        (dominantHighestWeightWitness h lam hdom).polynomial := by
  change
    ambientCartan h p (highestWeightPolynomial h (signatureExponent lam)) =
      ((2 * lam p : ℕ) : ℂ) •
        highestWeightPolynomial h (signatureExponent lam)
  rw [ambientCartan_highestWeightPolynomial,
    congrFun (determinantWeight_signatureExponent lam hdom) p]

#print axioms ambientCartan_dominantHighestWeightWitness

end DeterminantVectors

end

end HigherHarmonicYoung
end Spherical
end MetricCodes

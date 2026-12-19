/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 55311–56032.
-/
import OpenMetric05

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungActualGraphAssembly

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungGraphAssembly
open MetricCodes.Spherical.HigherYoungMovingFibres
open MetricCodes.Spherical.HigherProjectionInstantiation

abbrev YoungAmbient {I : Type*} [Fintype I] [DecidableEq I]
    {r : ℕ} (n : ℕ) (lam : I → Fin (r + 1) → ℕ) :=
  VertexAmbient (YoungVertex (n := n) lam)

abbrev YoungCoordinateAmbient {I : Type*} [Fintype I] [DecidableEq I]
    {r : ℕ} (n : ℕ) (lam : I → Fin (r + 1) → ℕ) :=
  SpherePacking.Euclidean n ⊗[ℝ] YoungAmbient n lam

def coordinateInclusion {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (i : I) :
    (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam i) →ₗᵢ[ℝ]
      YoungCoordinateAmbient n lam :=
  TensorProduct.mapIsometry
    (LinearIsometryEquiv.refl ℝ
      (SpherePacking.Euclidean n)).toLinearIsometry
    (vertexInclusion (YoungVertex (n := n) lam) i)

@[simp] theorem coordinateInclusion_tmul
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (i : I)
    (x : SpherePacking.Euclidean n) (v : YoungVertex (n := n) lam i) :
    coordinateInclusion (n := n) lam i (x ⊗ₜ[ℝ] v) =
      x ⊗ₜ[ℝ] vertexInclusion (YoungVertex (n := n) lam) i v := rfl

theorem coordinateInclusion_orthogonal
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    {i j : I} (hij : i ≠ j) :
    (coordinateInclusion (n := n) lam i).adjoint.comp
      (coordinateInclusion (n := n) lam j).toLinearMap = 0 := by
  apply LinearMap.ext
  intro t
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x v
  rw [LinearMap.zero_apply, inner_zero_left]
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y w =>
      change
        ⟪coordinateInclusion (n := n) lam j (y ⊗ₜ[ℝ] w),
          coordinateInclusion (n := n) lam i (x ⊗ₜ[ℝ] v)⟫_ℝ = 0
      rw [coordinateInclusion_tmul, coordinateInclusion_tmul,
        TensorProduct.inner_tmul]
      have hblock :
          ⟪vertexInclusion (YoungVertex (n := n) lam) i v,
            vertexInclusion (YoungVertex (n := n) lam) j w⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hki : k = i
        · subst k
          rw [vertexInclusion_apply_self,
            vertexInclusion_apply_ne (YoungVertex (n := n) lam) hij]
          exact inner_zero_right _
        · rw [vertexInclusion_apply_ne (YoungVertex (n := n) lam) hki]
          exact inner_zero_left _
      have hblock' :
          ⟪vertexInclusion (YoungVertex (n := n) lam) j w,
            vertexInclusion (YoungVertex (n := n) lam) i v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hblock
      rw [hblock', mul_zero]
  | add t s ht hs =>
      rw [map_add, inner_add_left, ht, hs, add_zero]

@[simp] theorem coordinateInclusion_adjoint_axis_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (i : I)
    (x : SpherePacking.Euclidean n) (v : YoungVertex (n := n) lam i) :
    (coordinateInclusion (n := n) lam i).adjoint
      (x ⊗ₜ[ℝ] vertexInclusion (YoungVertex (n := n) lam) i v) =
        x ⊗ₜ[ℝ] v := by
  rw [← coordinateInclusion_tmul]
  change
    ((coordinateInclusion (n := n) lam i).adjoint.comp
      (coordinateInclusion (n := n) lam i).toLinearMap) (x ⊗ₜ[ℝ] v) = _
  rw [(coordinateInclusion (n := n) lam i).adjoint_comp_self']
  rfl

@[simp] theorem coordinateInclusion_adjoint_axis_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (i j : I) (hij : i ≠ j)
    (x : SpherePacking.Euclidean n) (v : YoungVertex (n := n) lam j) :
    (coordinateInclusion (n := n) lam i).adjoint
      (x ⊗ₜ[ℝ] vertexInclusion (YoungVertex (n := n) lam) j v) = 0 := by
  rw [← coordinateInclusion_tmul]
  change
    ((coordinateInclusion (n := n) lam i).adjoint.comp
      (coordinateInclusion (n := n) lam j).toLinearMap) (x ⊗ₜ[ℝ] v) = 0
  rw [coordinateInclusion_orthogonal lam hij]
  rfl

def liftChannel {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (target source : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target)) :
    YoungAmbient n lam →ₗ[ℝ] YoungCoordinateAmbient n lam :=
  ((coordinateInclusion (n := n) lam target).toLinearMap.comp T.toLinearMap).comp
    (vertexInclusion (YoungVertex (n := n) lam) source).adjoint

theorem liftChannel_adjoint_comp_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (target source : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target)) :
    (liftChannel lam target source T).adjoint.comp
      (liftChannel lam target source T) =
        vertexProjection (YoungVertex (n := n) lam) source := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  change
    ⟪(liftChannel lam target source T).adjoint
        (liftChannel lam target source T v), w⟫_ℝ =
      ⟪vertexInclusion (YoungVertex (n := n) lam) source
        ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v),
          w⟫_ℝ
  rw [LinearMap.adjoint_inner_left]
  calc
    ⟪liftChannel lam target source T v,
      liftChannel lam target source T w⟫_ℝ =
        ⟪(vertexInclusion (YoungVertex (n := n) lam) source).adjoint v,
          (vertexInclusion (YoungVertex (n := n) lam) source).adjoint w⟫_ℝ := by
            change
              ⟪coordinateInclusion (n := n) lam target
                  (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v)),
                coordinateInclusion (n := n) lam target
                  (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w))⟫_ℝ = _
            rw [(coordinateInclusion (n := n) lam target).inner_map_map,
              T.inner_map_map]
            rfl
    _ = ⟪vertexInclusion (YoungVertex (n := n) lam) source
          ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v),
            w⟫_ℝ :=
            LinearMap.adjoint_inner_right
              (vertexInclusion (YoungVertex (n := n) lam) source).toLinearMap
                ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v) w

theorem liftChannel_orthogonal_of_target_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source target' source' : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (T' : YoungVertex (n := n) lam source' →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target'))
    (hne : target ≠ target') :
    (liftChannel lam target source T).adjoint.comp
      (liftChannel lam target' source' T') = 0 := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.zero_apply, inner_zero_left]
  change
    ⟪(liftChannel lam target source T).adjoint
      (liftChannel lam target' source' T' v), w⟫_ℝ = 0
  rw [LinearMap.adjoint_inner_left]
  change
    ⟪coordinateInclusion (n := n) lam target'
        (T' ((vertexInclusion (YoungVertex (n := n) lam) source').adjoint v)),
      coordinateInclusion (n := n) lam target
        (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w))⟫_ℝ = 0
  let z := T' ((vertexInclusion (YoungVertex (n := n) lam) source').adjoint v)
  let q := T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w)
  have hzero := congrArg
    (fun A : (SpherePacking.Euclidean n ⊗[ℝ]
      YoungVertex (n := n) lam target') →ₗ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) lam target) => A z)
    (coordinateInclusion_orthogonal lam hne)
  change
    (coordinateInclusion (n := n) lam target).adjoint
      (coordinateInclusion (n := n) lam target' z) = 0 at hzero
  calc
    ⟪coordinateInclusion (n := n) lam target' z,
      coordinateInclusion (n := n) lam target q⟫_ℝ =
        ⟪(coordinateInclusion (n := n) lam target).adjoint
          (coordinateInclusion (n := n) lam target' z), q⟫_ℝ :=
            (LinearMap.adjoint_inner_left
              (coordinateInclusion (n := n) lam target).toLinearMap q
                (coordinateInclusion (n := n) lam target' z)).symm
    _ = 0 := by simp [hzero]

theorem liftChannel_orthogonal_of_clebsch
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source source' : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (T' : YoungVertex (n := n) lam source' →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (horthogonal : T.adjoint.comp T'.toLinearMap = 0) :
    (liftChannel lam target source T).adjoint.comp
      (liftChannel lam target source' T') = 0 := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.zero_apply, inner_zero_left]
  change
    ⟪(liftChannel lam target source T).adjoint
      (liftChannel lam target source' T' v), w⟫_ℝ = 0
  rw [LinearMap.adjoint_inner_left]
  change
    ⟪coordinateInclusion (n := n) lam target
        (T' ((vertexInclusion (YoungVertex (n := n) lam) source').adjoint v)),
      coordinateInclusion (n := n) lam target
        (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w))⟫_ℝ = 0
  rw [(coordinateInclusion (n := n) lam target).inner_map_map]
  let z := (vertexInclusion (YoungVertex (n := n) lam) source').adjoint v
  let q := (vertexInclusion (YoungVertex (n := n) lam) source).adjoint w
  have hzero := congrArg
    (fun A : YoungVertex (n := n) lam source' →ₗ[ℝ]
      YoungVertex (n := n) lam source => A z)
    horthogonal
  change T.adjoint (T' z) = 0 at hzero
  calc
    ⟪T' z, T q⟫_ℝ = ⟪T.adjoint (T' z), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left T.toLinearMap q (T' z)).symm
    _ = 0 := by
      rw [hzero]
      exact inner_zero_left q

theorem liftChannel_adjoint_axis_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (x : SpherePoint n) (v : YoungVertex (n := n) lam target) :
    (liftChannel lam target source T).adjoint
      (axisTensor x
        (vertexInclusion (YoungVertex (n := n) lam) target v)) =
      vertexInclusion (YoungVertex (n := n) lam) source
        (T.adjoint (x.val ⊗ₜ[ℝ] v)) := by
  unfold liftChannel
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint]
  change
    vertexInclusion (YoungVertex (n := n) lam) source
      (T.adjoint
        ((coordinateInclusion (n := n) lam target).adjoint
          (x.val ⊗ₜ[ℝ]
            vertexInclusion (YoungVertex (n := n) lam) target v))) = _
  rw [coordinateInclusion_adjoint_axis_self]

theorem liftChannel_adjoint_axis_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source j : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (h : target ≠ j)
    (x : SpherePoint n) (v : YoungVertex (n := n) lam j) :
    (liftChannel lam target source T).adjoint
      (axisTensor x
        (vertexInclusion (YoungVertex (n := n) lam) j v)) = 0 := by
  unfold liftChannel
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint]
  change
    vertexInclusion (YoungVertex (n := n) lam) source
      (T.adjoint
        ((coordinateInclusion (n := n) lam target).adjoint
          (x.val ⊗ₜ[ℝ]
            vertexInclusion (YoungVertex (n := n) lam) j v))) = 0
  rw [coordinateInclusion_adjoint_axis_ne lam target j h,
    map_zero, map_zero]

def actualYoungChannel
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (probability : I → I → ℝ)
    (edge : (target source : I) → 0 < probability target source →
      YoungVertex (n := n) lam source →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) lam target))
    (target source : I) :
    YoungAmbient n lam →ₗ[ℝ] YoungCoordinateAmbient n lam :=
  if h : 0 < probability target source then
    liftChannel lam target source (edge target source h)
  else 0

def actualYoungHilbertGraph
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (hfibre : 0 < Module.finrank ℝ E)
    (probability : I → I → ℝ)
    (hprobability : ∀ target source, 0 ≤ probability target source)
    (hbalance : ∀ target source,
      (Module.finrank ℝ (YoungVertex (n := n) lam target) : ℝ) *
          probability target source =
        (Module.finrank ℝ (YoungVertex (n := n) lam source) : ℝ) *
          probability source target)
    (edge : (target source : I) → 0 < probability target source →
      YoungVertex (n := n) lam source →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) lam target))
    (horthogonal : ∀ target source source'
      (h : 0 < probability target source)
      (h' : 0 < probability target source'),
        source ≠ source' →
          (edge target source h).adjoint.comp
            (edge target source' h').toLinearMap = 0)
    (hclebsch : ∀ target source
      (h : 0 < probability target source)
      (x : SpherePoint n) (v : E),
        (edge target source h).adjoint
          (x.val ⊗ₜ[ℝ]
            movingYoungFibre (lam target) o (base target) x v) =
          Real.sqrt (probability target source) •
            movingYoungFibre (lam source) o (base source) x v)
    (eigenvalue : ℝ) (heigenvalue : 0 < eigenvalue)
    (eigenvector : I → ℝ)
    (heigenvector : ∀ i, 0 < eigenvector i)
    (heigenvector_unit : (∑ i, eigenvector i ^ 2) = 1)
    (heigenvector_equation : ∀ i,
      (∑ j, Real.sqrt
        (probability i j * probability j i) * eigenvector j) =
          eigenvalue * eigenvector i) :
    RealizedHilbertGraph I (SpherePoint n) E
      (YoungAmbient n lam) (YoungCoordinateAmbient n lam) where
  dimension i := Module.finrank ℝ (YoungVertex (n := n) lam i)
  dimension_pos i := by
    have hle := LinearMap.finrank_le_finrank_of_injective
      (base i).injective
    omega
  block i := vertexProjection (YoungVertex (n := n) lam) i
  block_adjoint i := vertexProjection_adjoint _ i
  block_idempotent i := vertexProjection_idempotent _ i
  block_orthogonal i j h := vertexProjection_orthogonal _ h
  block_complete := sum_vertexProjection _
  block_trace i := trace_vertexProjection _ i
  fibre i x := movingYoungBlockFibre lam o base i x
  fibre_support i x := movingYoungBlockFibre_support lam o base i x
  correlation x y := ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ
  axis x := axisTensor x
  axis_inner x y := axisTensor_adjoint_comp x y
  probability := probability
  probability_nonneg := hprobability
  balance := hbalance
  channel := actualYoungChannel lam probability edge
  channel_isometry target source := by
    by_cases h : 0 < probability target source
    · simp only [actualYoungChannel, dif_pos h, if_pos h]
      exact liftChannel_adjoint_comp_self lam target source
        (edge target source h)
    · simp [actualYoungChannel, h]
  channel_orthogonal target source target' source' hpair := by
    by_cases h : 0 < probability target source
    · by_cases h' : 0 < probability target' source'
      · simp only [actualYoungChannel, dif_pos h, dif_pos h']
        by_cases htarget : target = target'
        · subst target'
          have hsource : source ≠ source' := by
            intro heq
            apply hpair
            simp [heq]
          exact liftChannel_orthogonal_of_clebsch lam target source source'
            (edge target source h) (edge target source' h')
            (horthogonal target source source' h h' hsource)
        · exact liftChannel_orthogonal_of_target_ne lam
            target source target' source'
            (edge target source h) (edge target' source' h') htarget
      · simp [actualYoungChannel, h']
    · simp [actualYoungChannel, h]
  channel_axis target source j x := by
    by_cases hp : 0 < probability target source
    · simp only [actualYoungChannel, dif_pos hp]
      by_cases hj : target = j
      · subst j
        simp only [if_pos rfl]
        apply LinearMap.ext
        intro v
        change
          (liftChannel lam target source
            (edge target source hp)).adjoint
              (axisTensor x
                (vertexInclusion (YoungVertex (n := n) lam) target
                  (movingYoungFibre (lam target) o (base target) x v))) =
            Real.sqrt (probability target source) •
              vertexInclusion (YoungVertex (n := n) lam) source
                (movingYoungFibre (lam source) o (base source) x v)
        rw [liftChannel_adjoint_axis_self,
          hclebsch target source hp x v, map_smul]
      · simp only [if_neg hj]
        apply LinearMap.ext
        intro v
        change
          (liftChannel lam target source
            (edge target source hp)).adjoint
              (axisTensor x
                (vertexInclusion (YoungVertex (n := n) lam) j
                  (movingYoungFibre (lam j) o (base j) x v))) = 0
        exact liftChannel_adjoint_axis_ne lam target source j
          (edge target source hp) hj x _
    · have hzero : probability target source = 0 :=
        le_antisymm (le_of_not_gt hp)
          (hprobability target source)
      simp [actualYoungChannel, hp, hzero]
  eigenvalue := eigenvalue
  eigenvalue_pos := heigenvalue
  eigenvector := eigenvector
  eigenvector_pos := heigenvector
  eigenvector_unit := heigenvector_unit
  eigenvector_equation := heigenvector_equation

def actualYoungIndexedHierarchyGraph
    {k r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (lam : Fin k → Fin (r + 1) → ℕ)
    (G : RealizedHilbertGraph (Fin k) (SpherePoint n) E
      (YoungAmbient n lam) (YoungCoordinateAmbient n lam)) :
    MetricCodes.Spherical.HigherHierarchy.IndexedHierarchyGraph n where
  vertexCount := k
  ambientDimension := Module.finrank ℝ (YoungAmbient n lam)
  fibreDimension := Module.finrank ℝ E
  channelDimension := Module.finrank ℝ (YoungCoordinateAmbient n lam)
  graph := G.toFiniteData

abbrev BoxIndex (r m : ℕ) :=
  Fin (Fintype.card
    (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex r m))

def boxSignature {r m : ℕ} (a : Fin (r + 1) → ℝ) (n : ℕ)
    (i : BoxIndex r m) : Fin (r + 1) → ℕ :=
  MetricCodes.Spherical.HigherHierarchy.RectangularVertices.signature a n
    ((Fintype.equivFin
      (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex
        r m)).symm i)

theorem sum_boxSignature_weyl
    {r m : ℕ} (a : Fin (r + 1) → ℝ) (n : ℕ) :
    (∑ i : BoxIndex r m,
      MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
        (boxSignature (m := m) a n i)) =
      MetricCodes.Spherical.HigherHierarchy.RectangularVertices.dimensionSum
        (m := m) a n := by
  classical
  unfold boxSignature
  unfold MetricCodes.Spherical.HigherHierarchy.RectangularVertices.dimensionSum
    MetricCodes.Spherical.HigherHierarchy.RectangularVertices.vertexDimension
  exact (Fintype.equivFin
    (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex
      r m)).symm.sum_comp
        (fun v : MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex
          r m =>
            MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
              (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.signature
                a n v))

theorem actualYoungBox_rankQuotient_eq_weyl
    {r m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (G : RealizedHilbertGraph (BoxIndex (r + 1) m) (SpherePoint n) E
      (YoungAmbient n (boxSignature (m := m) a n))
      (YoungCoordinateAmbient n (boxSignature (m := m) a n)))
    (hdimension : ∀ i : BoxIndex (r + 1) m,
      G.dimension i = Module.finrank ℝ
        (YoungVertex (n := n) (boxSignature (m := m) a n) i))
    (hweyl : ∀ i : BoxIndex (r + 1) m,
      MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
        (boxSignature (m := m) a n i) =
        (Module.finrank ℝ
          (YoungVertex (n := n) (boxSignature (m := m) a n) i) : ℝ))
    (hfibre :
      MetricCodes.Spherical.HigherHierarchy.Weyl.dimension (n - 1)
        (MetricCodes.Spherical.HigherHierarchy.Weyl.flooredWeight b
          n) = (Module.finrank ℝ E : ℝ)) :
    ((∑ i : Fin
        (actualYoungIndexedHierarchyGraph
          (boxSignature (m := m) a n) G).vertexCount,
      ((actualYoungIndexedHierarchyGraph
        (boxSignature (m := m) a n) G).graph.dimension i : ℝ)) /
      ((actualYoungIndexedHierarchyGraph
        (boxSignature (m := m) a n) G).fibreDimension : ℝ)) =
      MetricCodes.Spherical.HigherHierarchy.RectangularVertices.dimensionSum
        (m := m) a n /
        MetricCodes.Spherical.HigherHierarchy.Weyl.dimension (n - 1)
          (MetricCodes.Spherical.HigherHierarchy.Weyl.flooredWeight b
            n) := by
  change
    (∑ i : BoxIndex (r + 1) m, (G.dimension i : ℝ)) /
        (Module.finrank ℝ E : ℝ) = _
  rw [← hfibre]
  congr 1
  calc
    (∑ i : BoxIndex (r + 1) m, (G.dimension i : ℝ)) =
        ∑ i : BoxIndex (r + 1) m,
          MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
            (boxSignature (m := m) a n i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hdimension i, ← hweyl i]
    _ = _ := sum_boxSignature_weyl a n

end HigherYoungActualGraphAssembly

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix TensorProduct Topology

namespace HigherHierarchyActualBoxSufficiency

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungMovingFibres

abbrev BoxStabilizer {r : ℕ} (n : ℕ) (b : Fin (r + 1) → ℝ) :=
  HarmonicYoungSpace (n := n - 1) (Weyl.flooredWeight b n)

def boxProbability {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (target source : BoxIndex r m) : ℝ :=
  HigherHierarchyBoxChannels.probability a b n
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source)

structure BoxRepresentationData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ) where
  axis : SpherePoint n
  stabilizer_pos : 0 < Module.finrank ℝ (BoxStabilizer n b)
  stabilizer_weyl :
    Weyl.dimension (n - 1) (Weyl.flooredWeight b n) =
      (Module.finrank ℝ (BoxStabilizer n b) : ℝ)
  vertex_weyl : ∀ i : BoxIndex (r + 1) m,
    Weyl.dimension n (boxSignature (m := m) a n i) =
      (Module.finrank ℝ
        (YoungVertex (n := n) (boxSignature (m := m) a n) i) : ℝ)
  fibre : (i : BoxIndex (r + 1) m) →
    BoxStabilizer n b →ₗᵢ[ℝ]
      YoungVertex (n := n) (boxSignature (m := m) a n) i
  edge : (target source : BoxIndex (r + 1) m) →
    0 < boxProbability a b n target source →
      YoungVertex (n := n) (boxSignature (m := m) a n) source →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) (boxSignature (m := m) a n) target)
  edge_orthogonal : ∀ target source source'
    (h : 0 < boxProbability a b n target source)
    (h' : 0 < boxProbability a b n target source'),
      source ≠ source' →
        (edge target source h).adjoint.comp
          (edge target source' h').toLinearMap = 0
  edge_axis : ∀ target source
    (h : 0 < boxProbability a b n target source)
    (x : SpherePoint n) (v : BoxStabilizer n b),
      (edge target source h).adjoint
          (x.val ⊗ₜ[ℝ]
            movingYoungFibre
              (boxSignature (m := m) a n target)
              axis (fibre target) x v) =
        Real.sqrt (boxProbability a b n target source) •
          movingYoungFibre
            (boxSignature (m := m) a n source)
            axis (fibre source) x v

theorem boxProbability_nonneg {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex r m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (target source : BoxIndex r m) :
    0 ≤ boxProbability (m := m) a b n target source := by
  exact HigherHierarchyBoxChannels.probability_nonneg a b n hstable
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source)

theorem BoxRepresentationData.detailed_balance {r m n : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (A : BoxRepresentationData (m := m) (n := n) a b)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (target source : BoxIndex (r + 1) m) :
    (Module.finrank ℝ
      (YoungVertex (n := n) (boxSignature (m := m) a n) target) : ℝ) *
        boxProbability a b n target source =
      (Module.finrank ℝ
        (YoungVertex (n := n) (boxSignature (m := m) a n) source) : ℝ) *
          boxProbability a b n source target := by
  rw [← A.vertex_weyl target, ← A.vertex_weyl source]
  exact HigherHierarchyBoxChannels.weyl_detailed_balance a b n hstable
    ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm target)
    ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm source)

def indexedEigenvector {r m : ℕ}
    (x : RectangularVertices.Vertex r m → ℝ)
    (i : BoxIndex r m) : ℝ :=
  x ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm i)

theorem indexedEigenvector_unit {r m : ℕ}
    (x : RectangularVertices.Vertex r m → ℝ)
    (hx : (∑ v, x v ^ 2) = 1) :
    (∑ i : BoxIndex r m, indexedEigenvector x i ^ 2) = 1 := by
  rw [← hx]
  exact (Fintype.equivFin (RectangularVertices.Vertex r m)).symm.sum_comp
    (fun v : RectangularVertices.Vertex r m => x v ^ 2)

theorem indexedEigenvector_equation {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (eigenvalue : ℝ)
    (x : RectangularVertices.Vertex r m → ℝ)
    (hx : ∀ v : RectangularVertices.Vertex r m,
      (∑ w : RectangularVertices.Vertex r m,
        HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w * x w) =
          eigenvalue * x v)
    (i : BoxIndex r m) :
    (∑ j : BoxIndex r m,
      Real.sqrt
        (boxProbability a b n i j * boxProbability a b n j i) *
          indexedEigenvector x j) =
      eigenvalue * indexedEigenvector x i := by
  let v : RectangularVertices.Vertex r m :=
    (Fintype.equivFin (RectangularVertices.Vertex r m)).symm i
  calc
    (∑ j : BoxIndex r m,
      Real.sqrt
        (boxProbability a b n i j * boxProbability a b n j i) *
          indexedEigenvector x j) =
        ∑ w : RectangularVertices.Vertex r m,
          Real.sqrt
            (HigherHierarchyBoxChannels.probability a b n v w *
              HigherHierarchyBoxChannels.probability a b n w v) * x w := by
      exact (Fintype.equivFin
        (RectangularVertices.Vertex r m)).symm.sum_comp
          (fun w : RectangularVertices.Vertex r m =>
            Real.sqrt
              (HigherHierarchyBoxChannels.probability a b n v w *
                HigherHierarchyBoxChannels.probability a b n w v) * x w)
    _ = ∑ w : RectangularVertices.Vertex r m,
        HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w *
          x w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [HigherHierarchyBoxChannels.symmetric_probability_eq_trueGrid]
    _ = eigenvalue * indexedEigenvector x i := hx v

structure BoxPerronData {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (s gap : ℝ) where
  eigenvalue : ℝ
  eigenvector : RectangularVertices.Vertex r m → ℝ
  spectral_gap : s + gap < eigenvalue
  positive : ∀ v : RectangularVertices.Vertex r m, 0 < eigenvector v
  unit : (∑ v : RectangularVertices.Vertex r m, eigenvector v ^ 2) = 1
  equation : ∀ v : RectangularVertices.Vertex r m,
    (∑ w : RectangularVertices.Vertex r m,
      HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w *
        eigenvector w) = eigenvalue * eigenvector v

def BoxRepresentationData.toHilbertGraph {r m n : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (A : BoxRepresentationData (m := m) (n := n) a b)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (eigenvalue : ℝ) (heigenvalue : 0 < eigenvalue)
    (x : RectangularVertices.Vertex (r + 1) m → ℝ)
    (hx : ∀ v, 0 < x v)
    (hunit : (∑ v, x v ^ 2) = 1)
    (hequation : ∀ v : RectangularVertices.Vertex (r + 1) m,
      (∑ w : RectangularVertices.Vertex (r + 1) m,
        HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w * x w) =
          eigenvalue * x v) :
    RealizedHilbertGraph
      (BoxIndex (r + 1) m) (SpherePoint n) (BoxStabilizer n b)
      (YoungAmbient n (boxSignature (m := m) a n))
      (YoungCoordinateAmbient n (boxSignature (m := m) a n)) :=
  actualYoungHilbertGraph (boxSignature (m := m) a n)
    A.axis A.fibre A.stabilizer_pos (boxProbability a b n)
    (boxProbability_nonneg a b hstable)
    (A.detailed_balance hstable)
    A.edge A.edge_orthogonal A.edge_axis
    eigenvalue heigenvalue (indexedEigenvector x)
    (fun i => hx
      ((Fintype.equivFin
        (RectangularVertices.Vertex (r + 1) m)).symm i))
    (indexedEigenvector_unit x hunit)
    (indexedEigenvector_equation a b eigenvalue x hequation)

#print axioms indexedEigenvector_equation

end HigherHierarchyActualBoxSufficiency

end

end Spherical
end MetricCodes

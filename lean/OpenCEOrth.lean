/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

The majority of this file, including the proof and its supporting developments,
is original work by OpenAI.

Some sphere-packing fundamentals were adapted from Sphere Packing in Lean and
Math, Inc.'s related fork:
https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean
https://github.com/math-inc/Sphere-Packing-Lean

The reused upstream materials were released under the Apache License, Version
2.0. The original files were modified and adapted for this formalization;
their copyright and attribution notices are retained below.

Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Original authors of those definitions: Sidharth Hariharan and Gareth Ma.

Upstream project authors: Christopher Birkbeck, Sidharth Hariharan, Seewoo Lee,
Gareth Ma, Bhavik Mehta, and Maryna Viazovska.
The Math, Inc. fork includes additional formalization work by its Gauss agent.
-/

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 53523, 53551–53717.
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section

open Set Matrix MeasureTheory

namespace SpherePacking.Alternative

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev OrthogonalGroup (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

theorem orthogonal_entry_abs_le_one {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ (1 : ℝ) := by
  have hdiag := congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B i i)
    ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hA)
  have hsum : (∑ k : Fin d, A i k * A i k) = (1 : ℝ) := by
    simpa [Matrix.mul_apply] using hdiag
  have hterm : A i j * A i j ≤ ∑ k : Fin d, A i k * A i k := by
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k))
      (Finset.mem_univ j)
  exact (abs_le_one_iff_mul_self_le_one).2 (hterm.trans_eq hsum)

theorem orthogonal_isCompact (d : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin d) ℝ :
      Set (Matrix (Fin d) (Fin d) ℝ)) := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).matrix).of_isClosed_subset
    isClosed_unitary ?_
  intro A hA
  change ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1
  intro i j
  exact abs_le.mp (orthogonal_entry_abs_le_one hA i j)

instance orthogonalGroupCompactSpace (d : ℕ) :
    CompactSpace (OrthogonalGroup d) :=
  isCompact_iff_compactSpace.mp (orthogonal_isCompact d)

instance orthogonalGroupMeasurableSpace (d : ℕ) :
    MeasurableSpace (OrthogonalGroup d) :=
  borel (OrthogonalGroup d)

instance orthogonalGroupBorelSpace (d : ℕ) :
    BorelSpace (OrthogonalGroup d) :=
  ⟨rfl⟩

def orthogonalAction {d : ℕ} (U : OrthogonalGroup d) (x : Ambient d) : Ambient d :=
  Matrix.toLpLin 2 2 (U : Matrix (Fin d) (Fin d) ℝ) x

@[simp] theorem orthogonalAction_one {d : ℕ} (x : Ambient d) :
    orthogonalAction (1 : OrthogonalGroup d) x = x := by
  change Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ) x = x
  rw [Matrix.toLpLin_one]
  rfl

@[simp] theorem orthogonalAction_mul {d : ℕ}
    (U V : OrthogonalGroup d) (x : Ambient d) :
    orthogonalAction (U * V) x = orthogonalAction U (orthogonalAction V x) := by
  change Matrix.toLpLin 2 2
    ((U : Matrix (Fin d) (Fin d) ℝ) * (V : Matrix (Fin d) (Fin d) ℝ)) x =
      Matrix.toLpLin 2 2 (U : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.toLpLin 2 2 (V : Matrix (Fin d) (Fin d) ℝ) x)
  rw [Matrix.toLpLin_mul_same]
  rfl

@[simp] theorem orthogonalAction_zero {d : ℕ} (U : OrthogonalGroup d) :
    orthogonalAction U (0 : Ambient d) = 0 := by
  exact map_zero (Matrix.toLpLin 2 2 (U : Matrix (Fin d) (Fin d) ℝ))

def orthogonalIsometryEquiv (d : ℕ) :
    OrthogonalGroup d ≃* (Ambient d ≃ₗᵢ[ℝ] Ambient d) :=
  (Unitary.mapEquiv (StarMulEquiv.ofClass
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)))).toMulEquiv.trans
      Unitary.linearIsometryEquiv

def orthogonalLinearIsometry {d : ℕ} (U : OrthogonalGroup d) :
    Ambient d ≃ₗᵢ[ℝ] Ambient d :=
  orthogonalIsometryEquiv d U

@[simp] theorem orthogonalLinearIsometry_apply {d : ℕ}
    (U : OrthogonalGroup d) (x : Ambient d) :
    orthogonalLinearIsometry U x = orthogonalAction U x := by
  rfl

theorem orthogonalAction_continuous {d : ℕ} (x : Ambient d) :
    Continuous (fun U : OrthogonalGroup d => orthogonalAction U x) := by
  change Continuous (fun U : OrthogonalGroup d =>
    WithLp.toLp 2 ((U : Matrix (Fin d) (Fin d) ℝ) *ᵥ WithLp.ofLp x))
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_subtypeVal.matrix_mulVec continuous_const)

theorem continuous_orthogonalAction_apply {d : ℕ} (x : Ambient d) :
    Continuous (fun U : OrthogonalGroup d => orthogonalAction U x) :=
  orthogonalAction_continuous x

theorem orthogonalAction_joint_continuous (d : ℕ) :
    Continuous (fun p : OrthogonalGroup d × Ambient d =>
      orthogonalAction p.1 p.2) := by
  change Continuous (fun p : OrthogonalGroup d × Ambient d =>
    WithLp.toLp 2
      (((p.1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ WithLp.ofLp p.2)))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp continuous_snd))

def orthogonalMatrixOfIsometry {d : ℕ}
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) : OrthogonalGroup d :=
  ⟨A.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    A.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ)⟩

@[simp] theorem orthogonalMatrixOfIsometry_action {d : ℕ}
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x : Ambient d) :
    orthogonalAction (orthogonalMatrixOfIsometry A) x = A x := by
  change (Matrix.toLpLin 2 2)
    ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
      A.toLinearEquiv.toLinearMap) x = A x
  rw [Matrix.toLpLin_eq_toLin]
  change (Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
      ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
        A.toLinearEquiv.toLinearMap) x = A x
  rw [Matrix.toLin_toMatrix]
  rfl

theorem orthogonal_transitive {d : ℕ} {x y : Ambient d}
    (hxy : ‖x‖ = ‖y‖) :
    ∃ U : OrthogonalGroup d, orthogonalAction U x = y := by
  let A : Ambient d ≃ₗᵢ[ℝ] Ambient d :=
    Submodule.reflection (ℝ ∙ (x - y))ᗮ
  refine ⟨orthogonalMatrixOfIsometry A, ?_⟩
  rw [orthogonalMatrixOfIsometry_action]
  exact Submodule.reflection_sub hxy

def orthogonalPositiveCompacts (d : ℕ) :
    TopologicalSpace.PositiveCompacts (OrthogonalGroup d) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def radialOrthogonalHaar (d : ℕ) : Measure (OrthogonalGroup d) :=
  Measure.haarMeasure (orthogonalPositiveCompacts d)

@[simp] theorem radialOrthogonalHaar_univ (d : ℕ) :
    radialOrthogonalHaar d Set.univ = 1 := by
  simpa [radialOrthogonalHaar, orthogonalPositiveCompacts] using
    (Measure.haarMeasure_self (K₀ := orthogonalPositiveCompacts d))

instance radialOrthogonalHaar_probability (d : ℕ) :
    IsProbabilityMeasure (radialOrthogonalHaar d) :=
  ⟨radialOrthogonalHaar_univ d⟩

instance radialOrthogonalHaar_isHaar (d : ℕ) :
    (radialOrthogonalHaar d).IsHaarMeasure := by
  unfold radialOrthogonalHaar
  infer_instance

instance radialOrthogonalHaar_leftInvariant (d : ℕ) :
    (radialOrthogonalHaar d).IsMulLeftInvariant := by
  unfold radialOrthogonalHaar
  infer_instance

instance radialOrthogonalHaar_finite (d : ℕ) :
    IsFiniteMeasure (radialOrthogonalHaar d) := by
  infer_instance

end SpherePacking.Alternative

end

#print axioms SpherePacking.Alternative.orthogonalAction_joint_continuous
#print axioms SpherePacking.Alternative.radialOrthogonalHaar_probability

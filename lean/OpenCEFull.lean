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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 53444–55616.
import OpenCE00
import OpenCEOrth
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap

section

set_option maxHeartbeats 800000

noncomputable section

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace PackingBounds

structure FullAdmissible (d : ℕ) where
  function : CohnElkies.TestFunction d
  real : ∀ x : CohnElkies.Euclidean d, (function x).im = 0
  fourier_real :
    ∀ x : CohnElkies.Euclidean d, ((𝓕 function) x).im = 0
  fourier_nonneg :
    ∀ x : CohnElkies.Euclidean d, 0 ≤ ((𝓕 function) x).re
  fourier_zero_pos :
    0 < ((𝓕 function) (0 : CohnElkies.Euclidean d)).re
  outside_nonpos :
    ∀ x : CohnElkies.Euclidean d, 1 ≤ ‖x‖ → (function x).re ≤ 0

def fullQuotient {d : ℕ} (f : FullAdmissible d) : ℝ :=
  (f.function (0 : CohnElkies.Euclidean d)).re /
    ((𝓕 f.function) (0 : CohnElkies.Euclidean d)).re

def fullQuotientSet (d : ℕ) : Set ℝ :=
  Set.range (fullQuotient (d := d))

def fullLinearProgram (d : ℕ) : ℝ :=
  CohnElkies.unitBallVolume d / (2 : ℝ) ^ d *
    sInf (fullQuotientSet d)

def radialToFull {d : ℕ}
    (f : CohnElkies.Admissible d) : FullAdmissible d where
  function := f.function
  real := f.real
  fourier_real := f.fourier_real
  fourier_nonneg := f.fourier_nonneg
  fourier_zero_pos := f.fourier_zero_pos
  outside_nonpos := f.outside_nonpos

theorem fullQuotient_radialToFull {d : ℕ}
    (f : CohnElkies.Admissible d) :
    fullQuotient (radialToFull f) = CohnElkies.quotient f := by
  rfl

theorem fullQuotientSet_eq_radial_iff (d : ℕ) :
    fullQuotientSet d = CohnElkies.quotientSet d ↔
      ∀ f : FullAdmissible d,
        ∃ g : CohnElkies.Admissible d,
          CohnElkies.quotient g = fullQuotient f := by
  constructor
  · intro h f
    have hf : fullQuotient f ∈ fullQuotientSet d := ⟨f, rfl⟩
    rw [h] at hf
    exact hf
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨f, rfl⟩
      exact h f
    · rintro _ ⟨f, rfl⟩
      exact ⟨radialToFull f, fullQuotient_radialToFull f⟩

end PackingBounds

end

end

noncomputable section

open scoped FourierTransform Real Topology

namespace SpherePacking.Alternative


abbrev Schwartz (d : ℕ) := SchwartzMap (Ambient d) ℂ

def IsRealValued {d : ℕ} (f : Schwartz d) : Prop :=
  ∀ x, (f x).im = 0

def IsRadial {d : ℕ} (f : Schwartz d) : Prop :=
  ∀ x y : Ambient d, ‖x‖ = ‖y‖ → f x = f y

def fourierReal {d : ℕ} (f : Schwartz d) (x : Ambient d) : ℝ :=
  ((𝓕 f : Schwartz d) x).re

structure IsAdmissible {d : ℕ} (f : Schwartz d) : Prop where
  real_valued : IsRealValued f
  radial : IsRadial f
  fourier_real_valued : IsRealValued (𝓕 f : Schwartz d)
  fourier_zero_pos : 0 < fourierReal f 0
  fourier_nonneg : ∀ x, 0 ≤ fourierReal f x
  eventually_nonpos : ∀ x : Ambient d, 1 ≤ ‖x‖ → (f x).re ≤ 0

def quotient {d : ℕ} (f : Schwartz d) : ℝ :=
  (f 0).re / fourierReal f 0

end SpherePacking.Alternative

end
noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace SpherePacking.Alternative

noncomputable def radialIsometrySchwartzOrbit {d : ℕ}
    (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (f : Schwartz d) : Schwartz d :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    U.toContinuousLinearEquiv f

@[simp]
theorem radialIsometrySchwartzOrbit_apply {d : ℕ}
    (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (f : Schwartz d)
    (x : Ambient d) :
    radialIsometrySchwartzOrbit U f x = f (U x) := by
  rfl

@[simp]
theorem radialIsometrySchwartzOrbit_symm_apply {d : ℕ}
    (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (f : Schwartz d) :
    radialIsometrySchwartzOrbit U.symm
      (radialIsometrySchwartzOrbit U f) = f := by
  ext x
  simp

theorem radialIsometrySchwartzOrbit_iteratedFDeriv_norm {d : ℕ}
    (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (f : Schwartz d)
    (n : ℕ) (x : Ambient d) :
    ‖iteratedFDeriv ℝ n
        (radialIsometrySchwartzOrbit U f : Ambient d → ℂ) x‖ =
      ‖iteratedFDeriv ℝ n (f : Ambient d → ℂ) (U x)‖ := by
  change
    ‖iteratedFDeriv ℝ n
      ((f : Ambient d → ℂ) ∘ (U : Ambient d → Ambient d)) x‖ = _
  exact U.norm_iteratedFDeriv_comp_right (f : Ambient d → ℂ) x n

theorem radialIsometrySchwartzOrbit_iteratedFDeriv {d : ℕ}
    (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (f : Schwartz d)
    (n : ℕ) (x : Ambient d) :
    iteratedFDeriv ℝ n
        (radialIsometrySchwartzOrbit U f : Ambient d → ℂ) x =
      (iteratedFDeriv ℝ n (f : Ambient d → ℂ) (U x)).compContinuousLinearMap
        (fun _ ↦ U.toContinuousLinearMap) := by
  change
    iteratedFDeriv ℝ n
        ((f : Ambient d → ℂ) ∘ (U : Ambient d → Ambient d)) x = _
  exact U.toContinuousLinearMap.iteratedFDeriv_comp_right
    (f.smooth ⊤) x (mod_cast le_top)

theorem radialIsometrySchwartzOrbit_weighted_iteratedFDeriv_le
    {d : ℕ} (U : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (f : Schwartz d) (k n : ℕ) (x : Ambient d) :
    ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n
          (radialIsometrySchwartzOrbit U f : Ambient d → ℂ) x‖ ≤
      SchwartzMap.seminorm ℂ k n f := by
  rw [radialIsometrySchwartzOrbit_iteratedFDeriv_norm,
    ← U.norm_map x]
  exact SchwartzMap.le_seminorm ℂ k n f (U x)

theorem radialIsometrySchwartzOrbit_seminorm_le {d : ℕ}
    (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (f : Schwartz d)
    (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (radialIsometrySchwartzOrbit U f) ≤
      SchwartzMap.seminorm ℂ k n f := by
  apply SchwartzMap.seminorm_le_bound ℂ k n
    (radialIsometrySchwartzOrbit U f)
    (apply_nonneg (SchwartzMap.seminorm ℂ k n) f)
  exact radialIsometrySchwartzOrbit_weighted_iteratedFDeriv_le U f k n

theorem radialIsometrySchwartzOrbit_seminorm_eq {d : ℕ}
    (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (f : Schwartz d)
    (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (radialIsometrySchwartzOrbit U f) =
      SchwartzMap.seminorm ℂ k n f := by
  apply le_antisymm (radialIsometrySchwartzOrbit_seminorm_le U f k n)
  have h := radialIsometrySchwartzOrbit_seminorm_le U.symm
    (radialIsometrySchwartzOrbit U f) k n
  simpa using h

end SpherePacking.Alternative

end

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace SpherePacking.Alternative

theorem orthogonalLinearIsometry_continuousLinearMap_continuous
    (d : ℕ) :
    Continuous (fun U : OrthogonalGroup d =>
      (orthogonalLinearIsometry U).toContinuousLinearMap) := by
  change Continuous (fun U : OrthogonalGroup d =>
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (U : Matrix (Fin d) (Fin d) ℝ))
  exact
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
      |>.comp continuous_subtype_val

theorem orthogonalSchwartzIteratedFDeriv_continuous
    {d : ℕ} (f : Schwartz d) (n : ℕ) (x : Ambient d) :
    Continuous (fun U : OrthogonalGroup d =>
      iteratedFDeriv ℝ n
        (radialIsometrySchwartzOrbit
          (orthogonalLinearIsometry U) f : Ambient d → ℂ) x) := by
  have hderiv :
      Continuous (fun U : OrthogonalGroup d =>
        iteratedFDeriv ℝ n (f : Ambient d → ℂ)
          (orthogonalAction U x)) :=
    ((f.smooth ⊤).continuous_iteratedFDeriv
      (mod_cast le_top)).comp (orthogonalAction_continuous x)
  have hmaps :
      Continuous (fun U : OrthogonalGroup d =>
        fun _ : Fin n =>
          (orthogonalLinearIsometry U).toContinuousLinearMap) :=
    continuous_pi fun _ =>
      orthogonalLinearIsometry_continuousLinearMap_continuous d
  have hcomp :
      Continuous
        (fun p :
          ContinuousMultilinearMap ℝ
              (fun _ : Fin n => Ambient d) ℂ ×
            (Fin n → Ambient d →L[ℝ] Ambient d) =>
          p.1.compContinuousLinearMap p.2) := by
    exact continuous_iff_continuousAt.2 fun p =>
      (ContinuousMultilinearMap.hasStrictFDerivAt_compContinuousLinearMap
        p).continuousAt
  have h := hcomp.comp (hderiv.prodMk hmaps)
  simpa [Function.comp_def, radialIsometrySchwartzOrbit_iteratedFDeriv,
    orthogonalLinearIsometry_apply] using h

theorem orthogonalSchwartzInverseIteratedFDeriv_continuous
    {d : ℕ} (f : Schwartz d) (n : ℕ) (x : Ambient d) :
    Continuous (fun U : OrthogonalGroup d =>
      iteratedFDeriv ℝ n
        (radialIsometrySchwartzOrbit
          (orthogonalLinearIsometry U⁻¹) f : Ambient d → ℂ) x) :=
  (orthogonalSchwartzIteratedFDeriv_continuous f n x).comp continuous_inv

theorem orthogonalSchwartzInverseIteratedFDeriv_aestronglyMeasurable
    {d : ℕ} (f : Schwartz d) (n : ℕ) (x : Ambient d) :
    AEStronglyMeasurable
      (fun U : OrthogonalGroup d =>
        iteratedFDeriv ℝ n
          (radialIsometrySchwartzOrbit
            (orthogonalLinearIsometry U⁻¹) f : Ambient d → ℂ) x)
      (radialOrthogonalHaar d) :=
  (orthogonalSchwartzInverseIteratedFDeriv_continuous
    f n x).aestronglyMeasurable_of_compactSpace

end SpherePacking.Alternative

namespace SpherePacking.Alternative

section ProbabilityAverage

variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ]
variable {d : ℕ} (g : α → Schwartz d) (C : ℕ → ℕ → ℝ)

theorem radialSchwartzParametricDerivativeIntegrable
    (hmeas : ∀ (n : ℕ) (x : Ambient d),
      AEStronglyMeasurable
        (fun a : α ↦ iteratedFDeriv ℝ n
          (g a : Ambient d → ℂ) x) μ)
    (hbound : ∀ (a : α) (k n : ℕ),
      SchwartzMap.seminorm ℂ k n (g a) ≤ C k n)
    (n : ℕ) (x : Ambient d) :
    Integrable
      (fun a : α ↦ iteratedFDeriv ℝ n
        (g a : Ambient d → ℂ) x) μ := by
  apply Integrable.of_bound (hmeas n x) (C 0 n)
  filter_upwards [] with a
  exact
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (g a) n x).trans
      (hbound a 0 n)

theorem radialSchwartzParametric_hasFDerivAt_iteratedIntegral
    (hmeas : ∀ (n : ℕ) (x : Ambient d),
      AEStronglyMeasurable
        (fun a : α ↦ iteratedFDeriv ℝ n
          (g a : Ambient d → ℂ) x) μ)
    (hbound : ∀ (a : α) (k n : ℕ),
      SchwartzMap.seminorm ℂ k n (g a) ≤ C k n)
    (n : ℕ) (x : Ambient d) :
    HasFDerivAt
      (fun y : Ambient d ↦
        ∫ a : α, iteratedFDeriv ℝ n
          (g a : Ambient d → ℂ) y ∂μ)
      (∫ a : α, fderiv ℝ
        (iteratedFDeriv ℝ n (g a : Ambient d → ℂ)) x ∂μ)
      x := by
  have hderiv_meas :
      AEStronglyMeasurable
        (fun a : α ↦
          fderiv ℝ
            (iteratedFDeriv ℝ n (g a : Ambient d → ℂ)) x) μ := by
    have h :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) ↦ Ambient d) ℂ).continuous.comp_aestronglyMeasurable
          (hmeas (n + 1) x)
    simpa only [fderiv_iteratedFDeriv, Function.comp_apply] using h
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ)
    (F := fun y : Ambient d ↦ fun a : α ↦
      iteratedFDeriv ℝ n (g a : Ambient d → ℂ) y)
    (F' := fun y : Ambient d ↦ fun a : α ↦
      fderiv ℝ (iteratedFDeriv ℝ n (g a : Ambient d → ℂ)) y)
    (bound := fun _ : α ↦ C 0 (n + 1))
    (s := Set.univ)
    Filter.univ_mem
    (Filter.Eventually.of_forall (fun y ↦ hmeas n y))
    (radialSchwartzParametricDerivativeIntegrable μ g C
      hmeas hbound n x)
    hderiv_meas
    (by
      filter_upwards [] with a y _
      calc
        ‖fderiv ℝ
          (iteratedFDeriv ℝ n (g a : Ambient d → ℂ)) y‖ =
          ‖iteratedFDeriv ℝ (n + 1)
            (g a : Ambient d → ℂ) y‖ :=
            norm_fderiv_iteratedFDeriv
        _ ≤ SchwartzMap.seminorm ℂ 0 (n + 1) (g a) :=
          SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ
            (g a) (n + 1) y
        _ ≤ C 0 (n + 1) := hbound a 0 (n + 1))
    (integrable_const (C 0 (n + 1)))
  filter_upwards [] with a y _
  exact
    (((g a).smooth ⊤).differentiable_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop
        (le_refl _) n)).differentiableAt.hasFDerivAt

theorem radialSchwartzParametric_iteratedFDeriv_integral
    (hmeas : ∀ (n : ℕ) (x : Ambient d),
      AEStronglyMeasurable
        (fun a : α ↦ iteratedFDeriv ℝ n
          (g a : Ambient d → ℂ) x) μ)
    (hbound : ∀ (a : α) (k n : ℕ),
      SchwartzMap.seminorm ℂ k n (g a) ≤ C k n)
    (n : ℕ) (x : Ambient d) :
    iteratedFDeriv ℝ n
        (fun y : Ambient d ↦ ∫ a : α, (g a) y ∂μ) x =
      ∫ a : α, iteratedFDeriv ℝ n
        (g a : Ambient d → ℂ) x ∂μ := by
  induction n generalizing x with
  | zero =>
      ext v
      rw [ContinuousMultilinearMap.integral_apply
        (radialSchwartzParametricDerivativeIntegrable μ g C
          hmeas hbound 0 x)]
      simp
  | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      have hprevious :
          iteratedFDeriv ℝ n
              (fun y : Ambient d ↦ ∫ a : α, (g a) y ∂μ) =
            fun y : Ambient d ↦
              ∫ a : α, iteratedFDeriv ℝ n
                (g a : Ambient d → ℂ) y ∂μ := by
        funext y
        exact ih y
      rw [hprevious,
        (radialSchwartzParametric_hasFDerivAt_iteratedIntegral
          μ g C hmeas hbound n x).fderiv]
      calc
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (n + 1) ↦ Ambient d) ℂ).symm
            (∫ a : α, fderiv ℝ
              (iteratedFDeriv ℝ n (g a : Ambient d → ℂ)) x ∂μ) =
            ∫ a : α,
              (continuousMultilinearCurryLeftEquiv ℝ
                (fun _ : Fin (n + 1) ↦ Ambient d) ℂ).symm
                  (fderiv ℝ
                    (iteratedFDeriv ℝ n (g a : Ambient d → ℂ)) x)
                  ∂μ := by
              exact
                (LinearIsometry.integral_comp_comm
                  (𝕜 := ℝ)
                  (LinearIsometryEquiv.toLinearIsometry
                    ((continuousMultilinearCurryLeftEquiv ℝ
                      (fun _ : Fin (n + 1) ↦ Ambient d) ℂ).symm))
                  (fun a : α ↦ fderiv ℝ
                    (iteratedFDeriv ℝ n
                      (g a : Ambient d → ℂ)) x)).symm
        _ = ∫ a : α, iteratedFDeriv ℝ (n + 1)
              (g a : Ambient d → ℂ) x ∂μ := by
              apply integral_congr_ae
              filter_upwards [] with a
              rw [iteratedFDeriv_succ_eq_comp_left]
              rfl

end ProbabilityAverage

end SpherePacking.Alternative

end

noncomputable section

open MeasureTheory
open scoped Topology

namespace SpherePacking.Alternative

def radialSymmetrizationAverage {d : ℕ}
    (f : Schwartz d) (x : Ambient d) : ℂ :=
  ∫ U : OrthogonalGroup d,
    f (orthogonalAction U⁻¹ x) ∂radialOrthogonalHaar d

theorem radialSymmetrizationAverage_integrable {d : ℕ}
    (f : Schwartz d) (x : Ambient d) :
    Integrable (fun U : OrthogonalGroup d ↦
      f (orthogonalAction U⁻¹ x)) (radialOrthogonalHaar d) := by
  have hcontinuous : Continuous
      (fun U : OrthogonalGroup d ↦ f (orthogonalAction U⁻¹ x)) :=
    f.continuous.comp ((continuous_orthogonalAction_apply x).comp continuous_inv)
  simpa using hcontinuous.continuousOn.integrableOn_compact isCompact_univ

theorem radialSymmetrizationAverage_comp_orthogonal {d : ℕ}
    (f : Schwartz d) (A : OrthogonalGroup d) (x : Ambient d) :
    radialSymmetrizationAverage f (orthogonalAction A x) =
      radialSymmetrizationAverage f x := by
  unfold radialSymmetrizationAverage
  calc
    (∫ U : OrthogonalGroup d,
        f (orthogonalAction U⁻¹ (orthogonalAction A x))
          ∂radialOrthogonalHaar d) =
      ∫ U : OrthogonalGroup d,
        f (orthogonalAction (A * U)⁻¹ (orthogonalAction A x))
          ∂radialOrthogonalHaar d :=
      (integral_mul_left_eq_self
        (μ := radialOrthogonalHaar d)
        (fun U : OrthogonalGroup d ↦
          f (orthogonalAction U⁻¹ (orthogonalAction A x))) A).symm
    _ = ∫ U : OrthogonalGroup d,
        f (orthogonalAction U⁻¹ x) ∂radialOrthogonalHaar d := by
      apply integral_congr_ae
      filter_upwards with U
      simp only [mul_inv_rev, orthogonalAction_mul]
      rw [← orthogonalAction_mul A⁻¹ A x]
      simp

theorem radialSymmetrizationAverage_eq_of_norm_eq {d : ℕ}
    (f : Schwartz d) {x y : Ambient d} (hxy : ‖x‖ = ‖y‖) :
    radialSymmetrizationAverage f x = radialSymmetrizationAverage f y := by
  obtain ⟨A, hA⟩ := orthogonal_transitive hxy
  rw [← hA]
  exact (radialSymmetrizationAverage_comp_orthogonal f A x).symm

@[simp] theorem radialSymmetrizationAverage_zero {d : ℕ}
    (f : Schwartz d) :
    radialSymmetrizationAverage f 0 = f 0 := by
  simp [radialSymmetrizationAverage]

end SpherePacking.Alternative

end

noncomputable section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace SpherePacking.Alternative

theorem scalarProbabilityAverage_weighted_iteratedFDeriv_le
    {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsProbabilityMeasure μ]
    {d : ℕ} (F : ι → Schwartz d) (C : ℕ → ℕ → ℝ)
    (hbound : ∀ (k n : ℕ) (a : ι) (x : Ambient d),
      ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n (fun y : Ambient d ↦ F a y) x‖ ≤ C k n)
    (hderiv : ∀ (n : ℕ) (x : Ambient d),
      iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ ∫ a, F a y ∂μ) x =
        ∫ a, iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ F a y) x ∂μ)
    (k n : ℕ) (x : Ambient d) :
    ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ ∫ a, F a y ∂μ) x‖ ≤ C k n := by
  rw [hderiv n x]
  calc
    ‖x‖ ^ k *
        ‖∫ a, iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ F a y) x ∂μ‖
        ≤ ‖x‖ ^ k *
          ∫ a, ‖iteratedFDeriv ℝ n
            (fun y : Ambient d ↦ F a y) x‖ ∂μ :=
          mul_le_mul_of_nonneg_left
            (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ a, ‖x‖ ^ k *
          ‖iteratedFDeriv ℝ n
            (fun y : Ambient d ↦ F a y) x‖ ∂μ := by
          rw [integral_const_mul]
    _ ≤ ∫ _a : ι, C k n ∂μ := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall (fun _ ↦ by positivity)
          · exact integrable_const _
          · exact Eventually.of_forall (fun a ↦ hbound k n a x)
    _ = C k n := by simp

noncomputable def scalarProbabilitySchwartzAverage
    {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsProbabilityMeasure μ]
    {d : ℕ} (F : ι → Schwartz d) (C : ℕ → ℕ → ℝ)
    (hsmooth : ContDiff ℝ ∞
      (fun x : Ambient d ↦ ∫ a, F a x ∂μ))
    (hderiv : ∀ (n : ℕ) (x : Ambient d),
      iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ ∫ a, F a y ∂μ) x =
        ∫ a, iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ F a y) x ∂μ)
    (hbound : ∀ (k n : ℕ) (a : ι) (x : Ambient d),
      ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n (fun y : Ambient d ↦ F a y) x‖ ≤ C k n) :
    Schwartz d where
  toFun x := ∫ a, F a x ∂μ
  smooth' := hsmooth
  decay' k n :=
    ⟨C k n,
      scalarProbabilityAverage_weighted_iteratedFDeriv_le
        μ F C hbound hderiv k n⟩

noncomputable def radialSymmetrization {d : ℕ}
    (f : Schwartz d) : Schwartz d := by
  let F : OrthogonalGroup d → Schwartz d :=
    fun U ↦ radialIsometrySchwartzOrbit
      (orthogonalLinearIsometry U⁻¹) f
  let C : ℕ → ℕ → ℝ :=
    fun k n ↦ SchwartzMap.seminorm ℂ k n f
  have hmeas : ∀ (n : ℕ) (x : Ambient d),
      AEStronglyMeasurable
        (fun U : OrthogonalGroup d ↦ iteratedFDeriv ℝ n
          (F U : Ambient d → ℂ) x)
        (radialOrthogonalHaar d) := by
    intro n x
    exact orthogonalSchwartzInverseIteratedFDeriv_aestronglyMeasurable
      f n x
  have hseminorm : ∀ (U : OrthogonalGroup d) (k n : ℕ),
      SchwartzMap.seminorm ℂ k n (F U) ≤ C k n := by
    intro U k n
    exact (radialIsometrySchwartzOrbit_seminorm_eq
      (orthogonalLinearIsometry U⁻¹) f k n).le
  have hderiv : ∀ (n : ℕ) (x : Ambient d),
      iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ ∫ U, F U y ∂radialOrthogonalHaar d) x =
        ∫ U, iteratedFDeriv ℝ n
          (fun y : Ambient d ↦ F U y) x ∂radialOrthogonalHaar d := by
    intro n x
    exact radialSchwartzParametric_iteratedFDeriv_integral
      (radialOrthogonalHaar d) F C hmeas hseminorm n x
  have hsmooth : ContDiff ℝ ∞
      (fun x : Ambient d ↦ ∫ U, F U x ∂radialOrthogonalHaar d) := by
    refine contDiff_of_differentiable_iteratedFDeriv ?_
    intro n _
    have heq := funext (hderiv n)
    rw [heq]
    intro x
    exact (radialSchwartzParametric_hasFDerivAt_iteratedIntegral
      (radialOrthogonalHaar d) F C hmeas hseminorm n x).differentiableAt
  have hweighted : ∀ (k n : ℕ) (U : OrthogonalGroup d)
      (x : Ambient d),
      ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n (fun y : Ambient d ↦ F U y) x‖ ≤ C k n := by
    intro k n U x
    exact radialIsometrySchwartzOrbit_weighted_iteratedFDeriv_le
      (orthogonalLinearIsometry U⁻¹) f k n x
  exact scalarProbabilitySchwartzAverage
    (radialOrthogonalHaar d) F C hsmooth hderiv hweighted

@[simp]
theorem radialSymmetrization_apply {d : ℕ}
    (f : Schwartz d) (x : Ambient d) :
    radialSymmetrization f x = radialSymmetrizationAverage f x := by
  rfl

end SpherePacking.Alternative

end

noncomputable section

open MeasureTheory
open scoped FourierTransform Topology

namespace SpherePacking.Alternative

def orthogonalScalarAverage
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    (μ : Measure G)
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    (f : Schwartz d) (x : Ambient d) : ℂ :=
  ∫ U : G, f (A U x) ∂μ

theorem orthogonalScalarAverage_im_eq_zero
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    {μ : Measure G}
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    {f : Schwartz d} (hf : IsRealValued f)
    (x : Ambient d)
    (hint : Integrable (fun U : G ↦ f (A U x)) μ) :
    (orthogonalScalarAverage μ A f x).im = 0 := by
  unfold orthogonalScalarAverage
  calc
    (∫ U : G, f (A U x) ∂μ).im =
        ∫ U : G, (f (A U x)).im ∂μ := (integral_im hint).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with U
      exact hf (A U x)

theorem orthogonalScalarAverage_re
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    {μ : Measure G}
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    (f : Schwartz d) (x : Ambient d)
    (hint : Integrable (fun U : G ↦ f (A U x)) μ) :
    (orthogonalScalarAverage μ A f x).re =
      ∫ U : G, (f (A U x)).re ∂μ := by
  unfold orthogonalScalarAverage
  exact (integral_re hint).symm

theorem orthogonalScalarAverage_nonneg_of_nonneg
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    {μ : Measure G}
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    {f : Schwartz d}
    (hf : ∀ y : Ambient d, 0 ≤ (f y).re)
    (x : Ambient d)
    (hint : Integrable (fun U : G ↦ f (A U x)) μ) :
    0 ≤ (orthogonalScalarAverage μ A f x).re := by
  rw [orthogonalScalarAverage_re A f x hint]
  exact integral_nonneg (fun U ↦ hf (A U x))

theorem orthogonalScalarAverage_nonpos_of_norm_ge
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    {μ : Measure G}
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    {f : Schwartz d} {R : ℝ}
    (hf : ∀ y : Ambient d, R ≤ ‖y‖ → (f y).re ≤ 0)
    {x : Ambient d} (hx : R ≤ ‖x‖)
    (hint : Integrable (fun U : G ↦ f (A U x)) μ) :
    (orthogonalScalarAverage μ A f x).re ≤ 0 := by
  rw [orthogonalScalarAverage_re A f x hint]
  apply integral_nonpos
  intro U
  apply hf (A U x)
  simpa only [(A U).norm_map] using hx

theorem radialSymmetrizationAverage_eq_orthogonalScalarAverage
    {d : ℕ} (f : Schwartz d) (x : Ambient d) :
    radialSymmetrizationAverage f x =
      orthogonalScalarAverage (radialOrthogonalHaar d)
        (fun U : OrthogonalGroup d ↦ orthogonalLinearIsometry U⁻¹) f x := by
  rfl

theorem radialSymmetrizationAverage_im_eq_zero
    {d : ℕ} {f : Schwartz d} (hf : IsRealValued f)
    (x : Ambient d) :
    (radialSymmetrizationAverage f x).im = 0 := by
  rw [radialSymmetrizationAverage_eq_orthogonalScalarAverage]
  exact orthogonalScalarAverage_im_eq_zero
    (fun U : OrthogonalGroup d ↦ orthogonalLinearIsometry U⁻¹)
    hf x (radialSymmetrizationAverage_integrable f x)

theorem radialSymmetrizationAverage_nonneg_of_nonneg
    {d : ℕ} {f : Schwartz d}
    (hf : ∀ y : Ambient d, 0 ≤ (f y).re)
    (x : Ambient d) :
    0 ≤ (radialSymmetrizationAverage f x).re := by
  rw [radialSymmetrizationAverage_eq_orthogonalScalarAverage]
  exact orthogonalScalarAverage_nonneg_of_nonneg
    (fun U : OrthogonalGroup d ↦ orthogonalLinearIsometry U⁻¹)
    hf x (radialSymmetrizationAverage_integrable f x)

theorem radialSymmetrizationAverage_nonpos_of_norm_ge
    {d : ℕ} {f : Schwartz d} {R : ℝ}
    (hf : ∀ y : Ambient d, R ≤ ‖y‖ → (f y).re ≤ 0)
    {x : Ambient d} (hx : R ≤ ‖x‖) :
    (radialSymmetrizationAverage f x).re ≤ 0 := by
  rw [radialSymmetrizationAverage_eq_orthogonalScalarAverage]
  exact orthogonalScalarAverage_nonpos_of_norm_ge
    (fun U : OrthogonalGroup d ↦ orthogonalLinearIsometry U⁻¹)
    hf hx (radialSymmetrizationAverage_integrable f x)

theorem radialSymmetrizationAverage_nonpos_of_one_le_norm
    {d : ℕ} {f : Schwartz d}
    (hf : ∀ y : Ambient d, 1 ≤ ‖y‖ → (f y).re ≤ 0)
    {x : Ambient d} (hx : 1 ≤ ‖x‖) :
    (radialSymmetrizationAverage f x).re ≤ 0 :=
  radialSymmetrizationAverage_nonpos_of_norm_ge hf hx

end SpherePacking.Alternative

end

noncomputable section

open MeasureTheory
open scoped FourierTransform Real Topology

namespace SpherePacking.Alternative

theorem IsRadial.neg_apply {d : ℕ} {f : Schwartz d}
    (hf : IsRadial f) (x : Ambient d) : f (-x) = f x := by
  exact hf (-x) x (norm_neg x)

theorem IsRealValued.fourier_conj {d : ℕ} {f : Schwartz d}
    (hf : IsRealValued f) (x : Ambient d) :
    (starRingEnd ℂ) ((𝓕 f : Schwartz d) x) =
      (𝓕 f : Schwartz d) (-x) := by
  change (starRingEnd ℂ) (𝓕 (f : Ambient d → ℂ) x) =
    𝓕 (f : Ambient d → ℂ) (-x)
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  have hy : (starRingEnd ℂ) (f y) = f y :=
    Complex.conj_eq_iff_im.mpr (hf y)
  simp [smul_eq_mul, ← Complex.exp_conj, hy, real_inner_comm, map_ofNat]

theorem IsRadial.fourier_realValued {d : ℕ} {f : Schwartz d}
    (hradial : IsRadial f) (hreal : IsRealValued f) :
    IsRealValued (𝓕 f : Schwartz d) := by
  intro x
  apply Complex.conj_eq_iff_im.mp
  rw [hreal.fourier_conj x]
  change 𝓕 (f : Ambient d → ℂ) (-x) = 𝓕 (f : Ambient d → ℂ) x
  rw [Real.fourier_eq', Real.fourier_eq']
  have hneg :
      (fun y : Ambient d ↦
        Complex.exp ((↑(-2 * Real.pi * @inner ℝ _ _ y (-x)) : ℂ) * Complex.I) * f y) =
        (fun y : Ambient d ↦
          Complex.exp ((↑(-2 * Real.pi * @inner ℝ _ _ (-y) x) : ℂ) * Complex.I) *
            f (-y)) := by
    funext y
    rw [hradial.neg_apply y]
    congr 2
    simp
  simp only [smul_eq_mul]
  rw [hneg]
  exact (LinearIsometryEquiv.neg ℝ (E := Ambient d)).measurePreserving.integral_comp
    (LinearIsometryEquiv.neg ℝ (E := Ambient d)).toHomeomorph.measurableEmbedding
    (fun y : Ambient d ↦
      Complex.exp ((↑(-2 * Real.pi * @inner ℝ _ _ y x) : ℂ) * Complex.I) * f y)

end SpherePacking.Alternative

end

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform Real Topology

namespace SpherePacking.Alternative

def radialFourierCharacter {d : ℕ}
    (ξ x : Ambient d) : ℂ :=
  Complex.exp
    (((-2 * Real.pi * @inner ℝ _ _ x ξ : ℝ) : ℂ) * Complex.I)

theorem radialFourierCharacter_continuous {d : ℕ} (ξ : Ambient d) :
    Continuous (radialFourierCharacter ξ) := by
  unfold radialFourierCharacter
  fun_prop

theorem radialFourierCharacter_norm {d : ℕ}
    (ξ x : Ambient d) :
    ‖radialFourierCharacter ξ x‖ = 1 := by
  unfold radialFourierCharacter
  exact Complex.norm_exp_ofReal_mul_I _

def radialFourierOrbitAverage
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    (μ : Measure G)
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    (f : Schwartz d) (x : Ambient d) : ℂ :=
  ∫ g : G, f (A g x) ∂μ

def radialFourierOrbitKernel
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    (f : Schwartz d) (ξ : Ambient d)
    (p : G × Ambient d) : ℂ :=
  radialFourierCharacter ξ p.2 * f (A p.1 p.2)

theorem radialFourier_orthogonalOrbit_integrable
    {d : ℕ} (f : Schwartz d)
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    Integrable (fun x : Ambient d ↦ f (A x)) := by
  change Integrable ((f : Ambient d → ℂ) ∘ A)
  exact (A.measurePreserving.integrable_comp_emb
    A.toHomeomorph.measurableEmbedding).2 f.integrable

theorem radialFourier_orthogonalCharacterOrbit_integrable
    {d : ℕ} (f : Schwartz d) (ξ : Ambient d)
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    Integrable
      (fun x : Ambient d ↦
        radialFourierCharacter ξ x * f (A x)) := by
  refine (radialFourier_orthogonalOrbit_integrable f A).bdd_mul
    (c := (1 : ℝ))
    (radialFourierCharacter_continuous ξ).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [radialFourierCharacter_norm]

theorem radialFourier_orthogonalCharacterOrbit_integral_norm
    {d : ℕ} (f : Schwartz d) (ξ : Ambient d)
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    (∫ x : Ambient d,
      ‖radialFourierCharacter ξ x * f (A x)‖) =
      ∫ x : Ambient d, ‖f x‖ := by
  calc
    (∫ x : Ambient d,
      ‖radialFourierCharacter ξ x * f (A x)‖) =
        ∫ x : Ambient d, ‖f (A x)‖ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [norm_mul, radialFourierCharacter_norm, one_mul]
    _ = ∫ x : Ambient d, ‖f x‖ :=
      A.measurePreserving.integral_comp
        A.toHomeomorph.measurableEmbedding
        (fun x : Ambient d ↦ ‖f x‖)

theorem radialFourier_orthogonalCharacterOrbit_integral
    {d : ℕ} (f : Schwartz d) (ξ : Ambient d)
    (A : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    (∫ x : Ambient d,
      radialFourierCharacter ξ x * f (A x)) =
      (𝓕 f : Schwartz d) (A ξ) := by
  rw [congrFun (SchwartzMap.fourier_coe f) (A ξ)]
  rw [← Real.fourier_comp_linearIsometry A
    (f : Ambient d → ℂ) ξ]
  rw [Real.fourier_eq']
  rfl

theorem radialFourierOrbitKernel_integrable
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasure μ]
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    (f : Schwartz d) (ξ : Ambient d)
    (horbit :
      Measurable (fun p : G × Ambient d ↦ f (A p.1 p.2))) :
    Integrable (radialFourierOrbitKernel A f ξ)
      (μ.prod volume) := by
  have hcharacter :
      Measurable
        (fun p : G × Ambient d ↦
          radialFourierCharacter ξ p.2) :=
    (radialFourierCharacter_continuous ξ).measurable.comp
      measurable_snd
  have hmeas :
      AEStronglyMeasurable
        (radialFourierOrbitKernel A f ξ)
        (μ.prod volume) := by
    exact (hcharacter.mul horbit).aestronglyMeasurable
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [] with g
    exact radialFourier_orthogonalCharacterOrbit_integrable
      f ξ (A g)
  · have hconstant :
        (fun g : G ↦
          ∫ x : Ambient d,
            ‖radialFourierOrbitKernel A f ξ (g, x)‖) =
          fun _ : G ↦ ∫ x : Ambient d, ‖f x‖ := by
      funext g
      exact radialFourier_orthogonalCharacterOrbit_integral_norm
        f ξ (A g)
    rw [hconstant]
    exact integrable_const _

theorem radialFourierOrbitAverage_fourier
    {d : ℕ} {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasure μ]
    (A : G → (Ambient d ≃ₗᵢ[ℝ] Ambient d))
    (f : Schwartz d) (ξ : Ambient d)
    (horbit :
      Measurable (fun p : G × Ambient d ↦ f (A p.1 p.2))) :
    (𝓕 (radialFourierOrbitAverage μ A f) : Ambient d → ℂ) ξ =
      ∫ g : G, (𝓕 f : Schwartz d) (A g ξ) ∂μ := by
  have hprod :=
    radialFourierOrbitKernel_integrable μ A f ξ horbit
  have hprod' :
      Integrable
        (Function.uncurry
          (fun g : G ↦ fun x : Ambient d ↦
            radialFourierCharacter ξ x * f (A g x)))
        (μ.prod volume) := hprod
  calc
    (𝓕 (radialFourierOrbitAverage μ A f) : Ambient d → ℂ) ξ =
        ∫ x : Ambient d,
          radialFourierCharacter ξ x *
            (∫ g : G, f (A g x) ∂μ) := by
      rw [Real.fourier_eq']
      rfl
    _ = ∫ x : Ambient d,
          ∫ g : G,
            radialFourierCharacter ξ x * f (A g x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul]
    _ = ∫ g : G,
          (∫ x : Ambient d,
            radialFourierCharacter ξ x * f (A g x)) ∂μ := by
      exact (integral_integral_swap hprod').symm
    _ = ∫ g : G, (𝓕 f : Schwartz d) (A g ξ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      exact radialFourier_orthogonalCharacterOrbit_integral
        f ξ (A g)

theorem radialOrthogonalHaarOrbit_measurable
    {d : ℕ} (f : Schwartz d) :
    Measurable
      (fun p : OrthogonalGroup d × Ambient d ↦
        f (orthogonalLinearIsometry (p.1⁻¹) p.2)) := by
  have hforward :
      Measurable
        (fun p : OrthogonalGroup d × Ambient d ↦
          f (orthogonalAction p.1 p.2)) :=
    (f.continuous.comp (orthogonalAction_joint_continuous d)).measurable
  have hinverse :
      Measurable
        (fun p : OrthogonalGroup d × Ambient d ↦
          (p.1⁻¹, p.2)) :=
    ((continuous_inv.comp continuous_fst).prodMk
      continuous_snd).measurable
  have hcomposed :
      Measurable
        ((fun p : OrthogonalGroup d × Ambient d ↦
            f (orthogonalAction p.1 p.2)) ∘
          (fun p : OrthogonalGroup d × Ambient d ↦
            (p.1⁻¹, p.2))) :=
    hforward.comp hinverse
  have heq :
      ((fun p : OrthogonalGroup d × Ambient d ↦
            f (orthogonalAction p.1 p.2)) ∘
          (fun p : OrthogonalGroup d × Ambient d ↦
            (p.1⁻¹, p.2))) =
        (fun p : OrthogonalGroup d × Ambient d ↦
          f (orthogonalLinearIsometry (p.1⁻¹) p.2)) := by
    funext p
    simp only [Function.comp_apply, orthogonalLinearIsometry_apply]
  rw [← heq]
  exact hcomposed

theorem radialOrthogonalHaar_radialFourierOrbitAverage_eq
    {d : ℕ} (f : Schwartz d) :
    radialFourierOrbitAverage
        (radialOrthogonalHaar d)
        (fun U : OrthogonalGroup d ↦
          orthogonalLinearIsometry (U⁻¹)) f =
      fun x : Ambient d ↦
        ∫ U : OrthogonalGroup d,
          f (orthogonalAction (U⁻¹) x)
            ∂radialOrthogonalHaar d := by
  funext x
  simp only [radialFourierOrbitAverage,
    orthogonalLinearIsometry_apply]

theorem radialOrthogonalHaar_fourier_average
    {d : ℕ} (f : Schwartz d) (ξ : Ambient d) :
    (𝓕 (fun x : Ambient d ↦
      ∫ U : OrthogonalGroup d,
        f (orthogonalAction (U⁻¹) x)
          ∂radialOrthogonalHaar d) : Ambient d → ℂ) ξ =
      ∫ U : OrthogonalGroup d,
        (𝓕 f : Schwartz d) (orthogonalAction (U⁻¹) ξ)
          ∂radialOrthogonalHaar d := by
  have h := radialFourierOrbitAverage_fourier
    (radialOrthogonalHaar d)
    (fun U : OrthogonalGroup d ↦ orthogonalLinearIsometry (U⁻¹))
    f ξ (radialOrthogonalHaarOrbit_measurable f)
  rw [radialOrthogonalHaar_radialFourierOrbitAverage_eq] at h
  simpa only [orthogonalLinearIsometry_apply] using h

theorem fourier_radialSymmetrizationAverage
    {d : ℕ} (f : Schwartz d) (ξ : Ambient d) :
    (𝓕 (radialSymmetrizationAverage f) : Ambient d → ℂ) ξ =
      radialSymmetrizationAverage (𝓕 f : Schwartz d) ξ := by
  change
    (𝓕 (fun x : Ambient d ↦
      ∫ U : OrthogonalGroup d,
        f (orthogonalAction (U⁻¹) x)
          ∂radialOrthogonalHaar d) : Ambient d → ℂ) ξ =
      ∫ U : OrthogonalGroup d,
        (𝓕 f : Schwartz d) (orthogonalAction (U⁻¹) ξ)
          ∂radialOrthogonalHaar d
  exact radialOrthogonalHaar_fourier_average f ξ

end SpherePacking.Alternative

end

noncomputable section

open MeasureTheory
open scoped FourierTransform Real Topology

namespace SpherePacking.Alternative

structure IsUnrestrictedAdmissible {d : ℕ} (f : Schwartz d) : Prop where
  real_valued : IsRealValued f
  fourier_real_valued : IsRealValued (𝓕 f : Schwartz d)
  fourier_zero_pos : 0 < fourierReal f 0
  fourier_nonneg : ∀ x, 0 ≤ fourierReal f x
  eventually_nonpos : ∀ x : Ambient d, 1 ≤ ‖x‖ → (f x).re ≤ 0

end SpherePacking.Alternative

namespace SpherePacking.Alternative

theorem quotient_eq_of_origin_and_fourier_origin
    {d : ℕ} {f g : Schwartz d}
    (horigin : g 0 = f 0)
    (hfourier : fourierReal g 0 = fourierReal f 0) :
    quotient g = quotient f := by
  simp only [quotient, horigin, hfourier]

theorem IsUnrestrictedAdmissible.radialAdmissible_of_average_data
    {d : ℕ} {f g : Schwartz d}
    (hf : IsUnrestrictedAdmissible f)
    (hreal : IsRealValued g)
    (hradial : IsRadial g)
    (hfourier_zero : fourierReal g 0 = fourierReal f 0)
    (hfourier_nonneg : ∀ x : Ambient d, 0 ≤ fourierReal g x)
    (hexterior : ∀ x : Ambient d, 1 ≤ ‖x‖ → (g x).re ≤ 0) :
    IsAdmissible g where
  real_valued := hreal
  radial := hradial
  fourier_real_valued := hradial.fourier_realValued hreal
  fourier_zero_pos := hfourier_zero.symm ▸ hf.fourier_zero_pos
  fourier_nonneg := hfourier_nonneg
  eventually_nonpos := hexterior

theorem radial_of_radialSymmetrizationAverage
    {d : ℕ} {f g : Schwartz d}
    (haverage : ∀ x : Ambient d,
      g x = radialSymmetrizationAverage f x) :
    IsRadial g := by
  intro x y hxy
  rw [haverage x, haverage y]
  exact radialSymmetrizationAverage_eq_of_norm_eq f hxy

theorem radialSymmetrizationAverage_schwartz_zero
    {d : ℕ} {f g : Schwartz d}
    (haverage : ∀ x : Ambient d,
      g x = radialSymmetrizationAverage f x) :
    g 0 = f 0 := by
  rw [haverage 0, radialSymmetrizationAverage_zero]

theorem radialSymmetrizationAverage_fourier_zero
    {d : ℕ} {f g : Schwartz d}
    (hfourier : ∀ x : Ambient d,
      (𝓕 g : Schwartz d) x =
        radialSymmetrizationAverage (𝓕 f : Schwartz d) x) :
    fourierReal g 0 = fourierReal f 0 := by
  unfold fourierReal
  rw [hfourier 0, radialSymmetrizationAverage_zero]

theorem IsUnrestrictedAdmissible.radialAdmissible_of_radialSymmetrizationAverage
    {d : ℕ} {f g : Schwartz d}
    (hf : IsUnrestrictedAdmissible f)
    (haverage : ∀ x : Ambient d,
      g x = radialSymmetrizationAverage f x)
    (hfourier : ∀ x : Ambient d,
      (𝓕 g : Schwartz d) x =
        radialSymmetrizationAverage (𝓕 f : Schwartz d) x) :
    IsAdmissible g := by
  apply hf.radialAdmissible_of_average_data
  · intro x
    rw [haverage x]
    exact radialSymmetrizationAverage_im_eq_zero hf.real_valued x
  · exact radial_of_radialSymmetrizationAverage haverage
  · exact radialSymmetrizationAverage_fourier_zero hfourier
  · intro x
    change 0 ≤ ((𝓕 g : Schwartz d) x).re
    rw [hfourier x]
    apply radialSymmetrizationAverage_nonneg_of_nonneg
    intro y
    exact hf.fourier_nonneg y
  · intro x hx
    rw [haverage x]
    exact radialSymmetrizationAverage_nonpos_of_one_le_norm
      hf.eventually_nonpos hx

theorem quotient_eq_of_radialSymmetrizationAverage
    {d : ℕ} {f g : Schwartz d}
    (haverage : ∀ x : Ambient d,
      g x = radialSymmetrizationAverage f x)
    (hfourier : ∀ x : Ambient d,
      (𝓕 g : Schwartz d) x =
        radialSymmetrizationAverage (𝓕 f : Schwartz d) x) :
    quotient g = quotient f := by
  exact quotient_eq_of_origin_and_fourier_origin
    (radialSymmetrizationAverage_schwartz_zero haverage)
    (radialSymmetrizationAverage_fourier_zero hfourier)

theorem radialSymmetrization_fourier_average_apply_for_admissibility
    {d : ℕ} (f : Schwartz d) (x : Ambient d) :
    (𝓕 (radialSymmetrization f) : Schwartz d) x =
      radialSymmetrizationAverage (𝓕 f : Schwartz d) x := by
  have hfun : (radialSymmetrization f : Ambient d → ℂ) =
      radialSymmetrizationAverage f := by
    funext y
    exact radialSymmetrization_apply f y
  calc
    (𝓕 (radialSymmetrization f) : Schwartz d) x =
        (𝓕 (radialSymmetrization f : Ambient d → ℂ)) x :=
      congrFun (SchwartzMap.fourier_coe (radialSymmetrization f)) x
    _ = (𝓕 (radialSymmetrizationAverage f) : Ambient d → ℂ) x := by
      rw [hfun]
    _ = radialSymmetrizationAverage (𝓕 f : Schwartz d) x :=
      fourier_radialSymmetrizationAverage f x

theorem IsUnrestrictedAdmissible.radialSymmetrization_admissible
    {d : ℕ} {f : Schwartz d}
    (hf : IsUnrestrictedAdmissible f) :
    IsAdmissible (radialSymmetrization f) := by
  exact hf.radialAdmissible_of_radialSymmetrizationAverage
    (radialSymmetrization_apply f)
    (radialSymmetrization_fourier_average_apply_for_admissibility f)

theorem IsUnrestrictedAdmissible.quotient_radialSymmetrization
    {d : ℕ} {f : Schwartz d}
    (_hf : IsUnrestrictedAdmissible f) :
    quotient (radialSymmetrization f) = quotient f := by
  exact quotient_eq_of_radialSymmetrizationAverage
    (radialSymmetrization_apply f)
    (radialSymmetrization_fourier_average_apply_for_admissibility f)

end SpherePacking.Alternative
end

noncomputable section

open Filter
open scoped FourierTransform SchwartzMap Topology

namespace PackingBounds

theorem FullAdmissible.toAlternative {d : ℕ} (f : FullAdmissible d) :
    SpherePacking.Alternative.IsUnrestrictedAdmissible f.function where
  real_valued := f.real
  fourier_real_valued := f.fourier_real
  fourier_zero_pos := f.fourier_zero_pos
  fourier_nonneg := f.fourier_nonneg
  eventually_nonpos := f.outside_nonpos

def FullAdmissible.ofAlternative {d : ℕ}
    {f : SpherePacking.Alternative.Schwartz d}
    (hf : SpherePacking.Alternative.IsUnrestrictedAdmissible f) :
    FullAdmissible d where
  function := f
  real := hf.real_valued
  fourier_real := hf.fourier_real_valued
  fourier_nonneg := hf.fourier_nonneg
  fourier_zero_pos := hf.fourier_zero_pos
  outside_nonpos := hf.eventually_nonpos

def FullAdmissible.radialization {d : ℕ} (f : FullAdmissible d) :
    CohnElkies.Admissible d :=
  let hf := f.toAlternative
  let g := SpherePacking.Alternative.radialSymmetrization f.function
  let hg := hf.radialSymmetrization_admissible
  { function := g
    real := hg.real_valued
    radial := hg.radial
    fourier_real := hg.fourier_real_valued
    fourier_nonneg := hg.fourier_nonneg
    fourier_zero_pos := hg.fourier_zero_pos
    outside_nonpos := hg.eventually_nonpos }

theorem FullAdmissible.quotient_radialization {d : ℕ}
    (f : FullAdmissible d) :
    CohnElkies.quotient f.radialization = fullQuotient f := by
  change
    SpherePacking.Alternative.quotient
        (SpherePacking.Alternative.radialSymmetrization f.function) =
      SpherePacking.Alternative.quotient f.function
  exact f.toAlternative.quotient_radialSymmetrization

theorem exists_radial_admissible_of_full {d : ℕ}
    (f : FullAdmissible d) :
    ∃ g : CohnElkies.Admissible d,
      CohnElkies.quotient g = fullQuotient f := by
  exact ⟨f.radialization, f.quotient_radialization⟩

theorem fullQuotientSet_eq_radial (d : ℕ) :
    fullQuotientSet d = CohnElkies.quotientSet d := by
  apply (fullQuotientSet_eq_radial_iff d).2
  exact exists_radial_admissible_of_full

theorem fullLinearProgram_eq_radial (d : ℕ) :
    fullLinearProgram d = CohnElkies.linearProgram d := by
  simp only [fullLinearProgram, CohnElkies.linearProgram,
    fullQuotientSet_eq_radial]

#print axioms fullLinearProgram_eq_radial

end PackingBounds
end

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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 1982–7967.
import OpenCE01C

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace Topology

theorem norm_saddleShellExponential_le {ε ℓ : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (t : ℝ) :
    ‖Complex.exp
        ((ℓ : ℂ) * mellinShellPhase ε
          ((t : ℂ) / (ℓ : ℂ)))‖ ≤
      Real.exp (2 * |ℓ| * saddleShellTotalVariation ε) := by
  have harg :
      (t : ℂ) / (ℓ : ℂ) = ((t / ℓ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [harg, mellinShellPhase_ofReal, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  apply Real.exp_le_exp.mpr
  calc
    ℓ * realOscillatoryShellPhase ε (t / ℓ)
      ≤ |ℓ * realOscillatoryShellPhase ε (t / ℓ)| :=
          le_abs_self _
    _ = |ℓ| * |realOscillatoryShellPhase ε (t / ℓ)| :=
          abs_mul _ _
    _ ≤ |ℓ| * (2 * saddleShellTotalVariation ε) := by
          gcongr
          exact abs_realOscillatoryShellPhase_le hε horder (t / ℓ)
    _ = 2 * |ℓ| * saddleShellTotalVariation ε := by ring

theorem saddleEnvelope_vertical_polynomial_bound {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (t : ℝ) (k : ℕ) :
    |t| ^ k * ‖saddleEnvelope ε ℓ t‖ ≤
      (2 : ℝ) ^ k * Real.Gamma (ℓ / 2 + k) *
        Real.exp (2 * |ℓ| * saddleShellTotalVariation ε) := by
  let z : ℂ := ((ℓ : ℂ) - Complex.I * (t : ℂ)) / 2
  have hz : 0 < z.re := by
    try dsimp [z]
    simpa using! half_pos hℓ
  have hgamma :
      (|t| / 2) ^ k * ‖Complex.Gamma z‖ ≤
        Real.Gamma (ℓ / 2 + k) := by
    simpa [z, abs_div] using!
      complexGamma_vertical_polynomial_bound hz k
  have hscaled :
      |t| ^ k * ‖Complex.Gamma z‖ ≤
        (2 : ℝ) ^ k * Real.Gamma (ℓ / 2 + k) := by
    calc
      |t| ^ k * ‖Complex.Gamma z‖ =
          (2 : ℝ) ^ k *
            ((|t| / 2) ^ k * ‖Complex.Gamma z‖) := by
              rw [div_pow]
              field_simp
      _ ≤ (2 : ℝ) ^ k * Real.Gamma (ℓ / 2 + k) := by
              gcongr
  have hunit :
      ‖Complex.exp
        (Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ) / 2)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  calc
    |t| ^ k * ‖saddleEnvelope ε ℓ t‖ =
        (|t| ^ k * ‖Complex.Gamma z‖) *
          ‖Complex.exp ((ℓ : ℂ) *
            mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ)))‖ := by
            unfold saddleEnvelope
            rw [norm_mul, norm_mul, hunit]
            try dsimp [z]
            ring
    _ ≤ ((2 : ℝ) ^ k * Real.Gamma (ℓ / 2 + k)) *
          Real.exp (2 * |ℓ| * saddleShellTotalVariation ε) := by
            gcongr
            exact norm_saddleShellExponential_le hε horder t

theorem norm_plusPolynomial_scaled_le {ε ℓ t : ℝ}
    (hℓ : 0 < ℓ) (ht : 1 ≤ |t|) :
    ‖plusPolynomial ε ((t : ℂ) / (ℓ : ℂ))‖ ≤
      (1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 * |t| ^ 3 := by
  have hnorm : ‖(t : ℂ) / (ℓ : ℂ)‖ = |t| / ℓ := by
    rw [norm_div]
    simp [abs_of_pos hℓ]
  have hlinear :
      1 + |t| / ℓ ≤ (1 + ℓ⁻¹) * |t| := by
    rw [inv_eq_one_div]
    field_simp [hℓ.ne']
    nlinarith
  calc
    ‖plusPolynomial ε ((t : ℂ) / (ℓ : ℂ))‖
      ≤ (1 + |beta ε|) *
        (1 + ‖(t : ℂ) / (ℓ : ℂ)‖) ^ 3 :=
          norm_plusPolynomial_le ε _
    _ = (1 + |beta ε|) * (1 + |t| / ℓ) ^ 3 := by
          rw [hnorm]
    _ ≤ (1 + |beta ε|) *
        ((1 + ℓ⁻¹) * |t|) ^ 3 := by
          gcongr
    _ = (1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 * |t| ^ 3 := by
          ring

theorem norm_minusPolynomial_scaled_le {ε ℓ t : ℝ}
    (hℓ : 0 < ℓ) (ht : 1 ≤ |t|) :
    ‖minusPolynomial ε ((t : ℂ) / (ℓ : ℂ))‖ ≤
      (1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 * |t| ^ 3 := by
  have hnorm : ‖(t : ℂ) / (ℓ : ℂ)‖ = |t| / ℓ := by
    rw [norm_div]
    simp [abs_of_pos hℓ]
  have hlinear :
      1 + |t| / ℓ ≤ (1 + ℓ⁻¹) * |t| := by
    rw [inv_eq_one_div]
    field_simp [hℓ.ne']
    nlinarith
  calc
    ‖minusPolynomial ε ((t : ℂ) / (ℓ : ℂ))‖
      ≤ (1 + |beta ε|) *
        (1 + ‖(t : ℂ) / (ℓ : ℂ)‖) ^ 3 :=
          norm_minusPolynomial_le ε _
    _ = (1 + |beta ε|) * (1 + |t| / ℓ) ^ 3 := by
          rw [hnorm]
    _ ≤ (1 + |beta ε|) *
        ((1 + ℓ⁻¹) * |t|) ^ 3 := by
          gcongr
    _ = (1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 * |t| ^ 3 := by
          ring

theorem plusSaddleSpectrum_vertical_polynomial_bound {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {t : ℝ} (ht : 1 ≤ |t|) (k : ℕ) :
    |t| ^ k * ‖plusSaddleSpectrum ε ℓ t‖ ≤
      ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
        ((2 : ℝ) ^ (k + 3) *
          Real.Gamma (ℓ / 2 + (k + 3)) *
          Real.exp (2 * |ℓ| * saddleShellTotalVariation ε)) := by
  have hpoly := norm_plusPolynomial_scaled_le
    (ε := ε) hℓ ht
  have hgamma := saddleEnvelope_vertical_polynomial_bound
    hε hℓ horder t (k + 3)
  calc
    |t| ^ k * ‖plusSaddleSpectrum ε ℓ t‖ =
        |t| ^ k * ‖saddleEnvelope ε ℓ t‖ *
          ‖plusPolynomial ε ((t : ℂ) / (ℓ : ℂ))‖ := by
            unfold plusSaddleSpectrum
            rw [norm_mul]
            ring
    _ ≤ |t| ^ k * ‖saddleEnvelope ε ℓ t‖ *
          ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 * |t| ^ 3) := by
            gcongr
    _ = ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
          (|t| ^ (k + 3) * ‖saddleEnvelope ε ℓ t‖) := by
            rw [pow_add]
            ring
    _ ≤ ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
        ((2 : ℝ) ^ (k + 3) *
          Real.Gamma (ℓ / 2 + (k + 3)) *
          Real.exp (2 * |ℓ| * saddleShellTotalVariation ε)) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using!
              (mul_le_mul_of_nonneg_left hgamma
                (show 0 ≤ (1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 by
                  positivity))

theorem minusSaddleSpectrum_vertical_polynomial_bound {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {t : ℝ} (ht : 1 ≤ |t|) (k : ℕ) :
    |t| ^ k * ‖minusSaddleSpectrum ε ℓ t‖ ≤
      ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
        ((2 : ℝ) ^ (k + 3) *
          Real.Gamma (ℓ / 2 + (k + 3)) *
          Real.exp (2 * |ℓ| * saddleShellTotalVariation ε)) := by
  have hpoly := norm_minusPolynomial_scaled_le
    (ε := ε) hℓ ht
  have hgamma := saddleEnvelope_vertical_polynomial_bound
    hε hℓ horder t (k + 3)
  calc
    |t| ^ k * ‖minusSaddleSpectrum ε ℓ t‖ =
        |t| ^ k * ‖saddleEnvelope ε ℓ t‖ *
          ‖minusPolynomial ε ((t : ℂ) / (ℓ : ℂ))‖ := by
            unfold minusSaddleSpectrum
            rw [norm_mul]
            ring
    _ ≤ |t| ^ k * ‖saddleEnvelope ε ℓ t‖ *
          ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 * |t| ^ 3) := by
            gcongr
    _ = ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
          (|t| ^ (k + 3) * ‖saddleEnvelope ε ℓ t‖) := by
            rw [pow_add]
            ring
    _ ≤ ((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
        ((2 : ℝ) ^ (k + 3) *
          Real.Gamma (ℓ / 2 + (k + 3)) *
          Real.exp (2 * |ℓ| * saddleShellTotalVariation ε)) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using!
              (mul_le_mul_of_nonneg_left hgamma
                (show 0 ≤ (1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3 by
                  positivity))

theorem integrable_of_continuous_polynomial_decay
    {F : ℝ → ℂ} (hF : Continuous F)
    (hdecay : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 1 ≤ |t| → |t| ^ j * ‖F t‖ ≤ C)
    (k : ℕ) : Integrable (fun t : ℝ => (t : ℂ) ^ k * F t) := by
  have hcompact : IsCompact (Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hF.norm.continuousOn
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> norm_num
  have hMnonneg : 0 ≤ M :=
    (norm_nonneg (F 0)).trans
      (hM (Set.mem_image_of_mem (fun t : ℝ => ‖F t‖) hzero))
  obtain ⟨C, hC, htail⟩ := hdecay (k + 2)
  have hmajor : Integrable (fun t : ℝ =>
      (2 * (M + C)) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (2 * (M + C))
  have hmoment : Continuous (fun t : ℝ =>
      (t : ℂ) ^ k * F t) := by
    exact ((Complex.continuous_ofReal.comp continuous_id).pow k).mul hF
  apply hmajor.mono' hmoment.aestronglyMeasurable
  filter_upwards [] with t
  have hden : 0 < 1 + t ^ 2 := by positivity
  change ‖(t : ℂ) ^ k * F t‖ ≤
    2 * (M + C) / (1 + t ^ 2)
  apply (le_div_iff₀ hden).2
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  by_cases ht : |t| ≤ (1 : ℝ)
  · have htmem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · linarith [neg_abs_le t]
      · linarith [le_abs_self t]
    have hnorm : ‖F t‖ ≤ M :=
      hM (Set.mem_image_of_mem (fun u : ℝ => ‖F u‖) htmem)
    have hpow : |t| ^ k ≤ 1 :=
      pow_le_one₀ (abs_nonneg t) ht
    have hsquare : t ^ 2 ≤ 1 := by
      have habs : |t| ^ 2 ≤ (1 : ℝ) := by
        nlinarith [mul_nonneg (abs_nonneg t)
          (sub_nonneg.mpr ht)]
      simpa only [sq_abs] using! habs
    have hweighted : |t| ^ k * ‖F t‖ ≤ M := by
      calc
        |t| ^ k * ‖F t‖ ≤ 1 * ‖F t‖ := by
          gcongr
        _ = ‖F t‖ := one_mul _
        _ ≤ M := hnorm
    calc
      (|t| ^ k * ‖F t‖) * (1 + t ^ 2)
        ≤ M * 2 :=
          mul_le_mul hweighted (by linarith)
            (by positivity) hMnonneg
      _ ≤ 2 * (M + C) := by nlinarith
  · have htlarge : 1 ≤ |t| :=
      (lt_of_not_ge ht).le
    have hsquare : (1 : ℝ) ≤ t ^ 2 := by
      have habs : (1 : ℝ) ≤ |t| ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg t)
          (sub_nonneg.mpr htlarge)]
      simpa only [sq_abs] using! habs
    calc
      (|t| ^ k * ‖F t‖) * (1 + t ^ 2)
        ≤ (|t| ^ k * ‖F t‖) * (2 * t ^ 2) := by
          gcongr
          linarith
      _ = 2 * (|t| ^ (k + 2) * ‖F t‖) := by
          rw [pow_add, sq_abs]
          ring
      _ ≤ 2 * C := by
          gcongr
          exact htail t htlarge
      _ ≤ 2 * (M + C) := by
          nlinarith

theorem saddleShiftedLine_ne_pole
    {a : ℝ}
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (t : ℝ) (n : ℕ) :
    (a : ℂ) + (t : ℂ) * Complex.I ≠
      (-((2 * n : ℕ) : ℂ)) := by
  intro heq
  apply hpole n
  have hre := congrArg Complex.re heq
  simpa using! hre

theorem plusSaddleMellinData_shiftedLine_continuous
    {ε a : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ)) :
    Continuous (fun t : ℝ =>
      plusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hcomplex :
      DifferentiableAt ℂ (plusSaddleMellinData ε ℓ)
        ((a : ℂ) + (t : ℂ) * Complex.I) :=
    plusSaddleMellinData_differentiableAt_of_not_pole
      hε horder ℓ (saddleShiftedLine_ne_pole hpole t)
  have hline : ContinuousAt
      (fun u : ℝ => (a : ℂ) + (u : ℂ) * Complex.I) t := by
    fun_prop
  simpa [Function.comp_def] using!
    hcomplex.continuousAt.comp_of_eq hline (by rfl)

theorem minusSaddleMellinData_shiftedLine_continuous
    {ε a : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ)) :
    Continuous (fun t : ℝ =>
      minusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hcomplex :
      DifferentiableAt ℂ (minusSaddleMellinData ε ℓ)
        ((a : ℂ) + (t : ℂ) * Complex.I) :=
    minusSaddleMellinData_differentiableAt_of_not_pole
      hε horder ℓ (saddleShiftedLine_ne_pole hpole t)
  have hline : ContinuousAt
      (fun u : ℝ => (a : ℂ) + (u : ℂ) * Complex.I) t := by
    fun_prop
  simpa [Function.comp_def] using!
    hcomplex.continuousAt.comp_of_eq hline (by rfl)

theorem plusSaddleMellinData_shiftedLine_moment_integrable
    {ε ℓ a : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (j : ℕ) :
    Integrable (fun t : ℝ =>
      (t : ℂ) ^ j * plusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  apply integrable_of_continuous_polynomial_decay
    (plusSaddleMellinData_shiftedLine_continuous
      hε horder ℓ hpole)
  intro m
  obtain ⟨k, hk⟩ := exists_nat_gt (-(a / 2))
  have hshift : 0 < a / 2 + (k : ℝ) := by
    linarith
  refine ⟨saddleShiftedLineMajorant ε ℓ a k m,
    saddleShiftedLineMajorant_nonneg hℓ k m hshift, ?_⟩
  intro t ht
  exact plusSaddleMellinData_shiftedLine_polynomial_bound
    hε hℓ horder a ht k m hshift

theorem minusSaddleMellinData_shiftedLine_moment_integrable
    {ε ℓ a : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (j : ℕ) :
    Integrable (fun t : ℝ =>
      (t : ℂ) ^ j * minusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  apply integrable_of_continuous_polynomial_decay
    (minusSaddleMellinData_shiftedLine_continuous
      hε horder ℓ hpole)
  intro m
  obtain ⟨k, hk⟩ := exists_nat_gt (-(a / 2))
  have hshift : 0 < a / 2 + (k : ℝ) := by
    linarith
  refine ⟨saddleShiftedLineMajorant ε ℓ a k m,
    saddleShiftedLineMajorant_nonneg hℓ k m hshift, ?_⟩
  intro t ht
  exact minusSaddleMellinData_shiftedLine_polynomial_bound
    hε hℓ horder a ht k m hshift

theorem saddleMellinInversePower_shiftedLine_norm
    {r : ℝ} (hr : 0 < r) (a t : ℝ) :
    ‖saddleMellinInversePower r
      ((a : ℂ) + (t : ℂ) * Complex.I)‖ =
      r ^ (-a) := by
  unfold saddleMellinInversePower
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp

theorem saddleMellinInversePower_shiftedLine_continuous
    {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Continuous (fun t : ℝ =>
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  exact (saddleMellinInversePower_differentiable hr).continuous.comp
    (by fun_prop)

theorem plusSaddleMellinData_shiftedLine_weighted_moment_integrable
    {ε ℓ a r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (hr : 0 < r) (j : ℕ) :
    Integrable (fun t : ℝ =>
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        ((t : ℂ) ^ j * plusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I))) := by
  have hmoment :=
    plusSaddleMellinData_shiftedLine_moment_integrable
      hε hℓ horder hpole j
  have hweight :=
    saddleMellinInversePower_shiftedLine_continuous hr a
  apply (hmoment.norm.const_mul (r ^ (-a))).mono'
  · exact hweight.aestronglyMeasurable.mul
      hmoment.aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul, saddleMellinInversePower_shiftedLine_norm hr a t]

theorem minusSaddleMellinData_shiftedLine_weighted_moment_integrable
    {ε ℓ a r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (hr : 0 < r) (j : ℕ) :
    Integrable (fun t : ℝ =>
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        ((t : ℂ) ^ j * minusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I))) := by
  have hmoment :=
    minusSaddleMellinData_shiftedLine_moment_integrable
      hε hℓ horder hpole j
  have hweight :=
    saddleMellinInversePower_shiftedLine_continuous hr a
  apply (hmoment.norm.const_mul (r ^ (-a))).mono'
  · exact hweight.aestronglyMeasurable.mul
      hmoment.aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul, saddleMellinInversePower_shiftedLine_norm hr a t]

theorem plusSaddleMellinData_shiftedLine_weighted_integrable
    {ε ℓ a r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (hr : 0 < r) :
    Integrable (fun t : ℝ =>
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        plusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  simpa using!
    plusSaddleMellinData_shiftedLine_weighted_moment_integrable
      hε hℓ horder hpole hr 0

theorem minusSaddleMellinData_shiftedLine_weighted_integrable
    {ε ℓ a r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (hr : 0 < r) :
    Integrable (fun t : ℝ =>
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        minusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  simpa using!
    minusSaddleMellinData_shiftedLine_weighted_moment_integrable
      hε hℓ horder hpole hr 0

theorem saddleGaussianPoleRepresentative_shiftedLine_norm
    (a t : ℝ) (n : ℕ) :
    ‖saddleGaussianPoleRepresentative n
      ((a : ℂ) + (t : ℂ) * Complex.I)‖ =
      Real.exp
        ((a + ((2 * n : ℕ) : ℝ)) ^ 2 - t ^ 2) /
        ‖(a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)‖ := by
  unfold saddleGaussianPoleRepresentative
  rw [norm_div, Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]

theorem saddleGaussianPoleRepresentative_shiftedLine_continuous
    {a : ℝ} (n : ℕ)
    (ha : a ≠ -((2 * n : ℕ) : ℝ)) :
    Continuous (fun t : ℝ =>
      saddleGaussianPoleRepresentative n
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hline : Continuous
      (fun t : ℝ =>
        (a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)) := by
    fun_prop
  have hnonzero : ∀ t : ℝ,
      (a : ℂ) + (t : ℂ) * Complex.I +
        ((2 * n : ℕ) : ℂ) ≠ 0 := by
    intro t hzero
    apply ha
    have hre := congrArg Complex.re hzero
    norm_num [Complex.mul_re] at hre
    push_cast
    linarith
  unfold saddleGaussianPoleRepresentative
  exact (Complex.continuous_exp.comp (hline.pow 2)).div
    hline hnonzero

theorem saddleGaussianPoleRepresentative_shiftedLine_bound
    {a : ℝ} (n : ℕ)
    (ha : a ≠ -((2 * n : ℕ) : ℝ)) (t : ℝ) :
    ‖saddleGaussianPoleRepresentative n
      ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2) /
          |a + ((2 * n : ℕ) : ℝ)|) *
        Real.exp (-t ^ 2) := by
  have hreal : a + ((2 * n : ℕ) : ℝ) ≠ 0 := by
    intro hzero
    apply ha
    linarith
  have habs : 0 < |a + ((2 * n : ℕ) : ℝ)| :=
    abs_pos.mpr hreal
  have hden :
      |a + ((2 * n : ℕ) : ℝ)| ≤
        ‖(a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)‖ := by
    simpa [Complex.mul_re] using!
      (Complex.abs_re_le_norm
        ((a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)))
  rw [saddleGaussianPoleRepresentative_shiftedLine_norm,
    sub_eq_add_neg, Real.exp_add]
  calc
    Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2) *
        Real.exp (-t ^ 2) /
        ‖(a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)‖ ≤
      Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2) *
        Real.exp (-t ^ 2) /
          |a + ((2 * n : ℕ) : ℝ)| := by
        gcongr
    _ = (Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2) /
          |a + ((2 * n : ℕ) : ℝ)|) *
        Real.exp (-t ^ 2) := by
          ring

theorem saddleGaussianPoleRepresentative_shiftedLine_integrable
    {a : ℝ} (n : ℕ)
    (ha : a ≠ -((2 * n : ℕ) : ℝ)) :
    Integrable (fun t : ℝ =>
      saddleGaussianPoleRepresentative n
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hgaussian : Integrable
      (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using!
      (integrable_exp_neg_mul_sq (b := (1 : ℝ))
        (by norm_num : (0 : ℝ) < 1))
  let C : ℝ :=
    Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2) /
      |a + ((2 * n : ℕ) : ℝ)|
  apply (hgaussian.const_mul C).mono'
  · exact (saddleGaussianPoleRepresentative_shiftedLine_continuous
      n ha).aestronglyMeasurable
  · filter_upwards [] with t
    exact saddleGaussianPoleRepresentative_shiftedLine_bound
      n ha t

theorem saddleGaussianPoleRepresentative_shiftedLine_weighted_integrable
    {a r : ℝ} (n : ℕ)
    (ha : a ≠ -((2 * n : ℕ) : ℝ))
    (hr : 0 < r) :
    Integrable (fun t : ℝ =>
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hrepresentative :=
    saddleGaussianPoleRepresentative_shiftedLine_integrable
      n ha
  have hweight :=
    saddleMellinInversePower_shiftedLine_continuous hr a
  apply (hrepresentative.norm.const_mul (r ^ (-a))).mono'
  · exact hweight.aestronglyMeasurable.mul
      hrepresentative.aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul, saddleMellinInversePower_shiftedLine_norm hr a t]

theorem plusSaddleFiniteRapidContourIntegrand_shiftedLine_integrable
    {ε ℓ a r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < a)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (hr : 0 < r) :
    Integrable (fun t : ℝ =>
      plusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hdata :=
    plusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder hpole hr
  have hsum : Integrable (fun t : ℝ =>
      ∑ n ∈ Finset.range (N + 1),
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          (plusSaddlePoleResidue ε ℓ n *
            saddleGaussianPoleRepresentative n
              ((a : ℂ) + (t : ℂ) * Complex.I))) := by
    apply integrable_finsetSum
    intro n _
    have hterm :=
      (saddleGaussianPoleRepresentative_shiftedLine_weighted_integrable
        n (hpole n) hr).const_mul
          (plusSaddlePoleResidue ε ℓ n)
    exact hterm.congr
      (Filter.Eventually.of_forall (fun t => by ring))
  apply (hdata.sub hsum).congr
  filter_upwards [] with t
  have hz :
      (a : ℂ) + (t : ℂ) * Complex.I ∈
        saddleFinitePoleHalfPlane N := by
    change
      -(2 * ((N : ℝ) + 1)) <
        ((a : ℂ) + (t : ℂ) * Complex.I).re
    simpa [Complex.mul_re] using! hhalf
  unfold plusSaddleFiniteRapidContourIntegrand
  rw [plusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
    hε horder ℓ N hz (saddleShiftedLine_ne_pole hpole t)]
  unfold plusSaddleFiniteRapidPoleSubtraction
  rw [mul_sub, Finset.mul_sum]
  rfl

theorem minusSaddleFiniteRapidContourIntegrand_shiftedLine_integrable
    {ε ℓ a r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < a)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ))
    (hr : 0 < r) :
    Integrable (fun t : ℝ =>
      minusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hdata :=
    minusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder hpole hr
  have hsum : Integrable (fun t : ℝ =>
      ∑ n ∈ Finset.range (N + 1),
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          (minusSaddlePoleResidue ε ℓ n *
            saddleGaussianPoleRepresentative n
              ((a : ℂ) + (t : ℂ) * Complex.I))) := by
    apply integrable_finsetSum
    intro n _
    have hterm :=
      (saddleGaussianPoleRepresentative_shiftedLine_weighted_integrable
        n (hpole n) hr).const_mul
          (minusSaddlePoleResidue ε ℓ n)
    exact hterm.congr
      (Filter.Eventually.of_forall (fun t => by ring))
  apply (hdata.sub hsum).congr
  filter_upwards [] with t
  have hz :
      (a : ℂ) + (t : ℂ) * Complex.I ∈
        saddleFinitePoleHalfPlane N := by
    change
      -(2 * ((N : ℝ) + 1)) <
        ((a : ℂ) + (t : ℂ) * Complex.I).re
    simpa [Complex.mul_re] using! hhalf
  unfold minusSaddleFiniteRapidContourIntegrand
  rw [minusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
    hε horder ℓ N hz (saddleShiftedLine_ne_pole hpole t)]
  unfold minusSaddleFiniteRapidPoleSubtraction
  rw [mul_sub, Finset.mul_sum]
  rfl

theorem saddleMellinInversePower_horizontalStrip_bounded
    {r A B : ℝ} (hr : 0 < r) (hAB : A ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        ‖saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  have hpower : Continuous
      (fun a : ℝ => r ^ (-a)) :=
    (Real.continuous_const_rpow hr.ne').comp
      (by fun_prop)
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.bddAbove_image hpower.continuousOn
  have hAmem : A ∈ Set.Icc A B := ⟨le_rfl, hAB⟩
  have hnonneg : 0 ≤ C :=
    (Real.rpow_nonneg hr.le (-A)).trans
      (hC (Set.mem_image_of_mem _ hAmem))
  refine ⟨C, hnonneg, ?_⟩
  intro a ha t
  rw [saddleMellinInversePower_shiftedLine_norm hr a t]
  exact hC (Set.mem_image_of_mem _ ha)

theorem plusSaddleMellinData_weighted_horizontalStrip_polynomial_bound
    {ε ℓ r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r)
    {A B : ℝ} (hAB : A ≤ B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| ^ m *
            ‖saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              plusSaddleMellinData ε ℓ
                ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨R, hR, hweight⟩ :=
    saddleMellinInversePower_horizontalStrip_bounded hr hAB
  obtain ⟨C, hC, hdata⟩ :=
    plusSaddleMellinData_horizontalStrip_polynomial_bound
      hε hℓ horder hAB m
  refine ⟨R * C, mul_nonneg hR hC, ?_⟩
  intro a ha t ht
  calc
    |t| ^ m *
        ‖saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          plusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
        (|t| ^ m *
          ‖plusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
        rw [norm_mul]
        ring
    _ ≤ R * C := by
      gcongr
      · exact hweight a ha t
      · exact hdata a ha t ht

theorem minusSaddleMellinData_weighted_horizontalStrip_polynomial_bound
    {ε ℓ r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r)
    {A B : ℝ} (hAB : A ≤ B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| ^ m *
            ‖saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              minusSaddleMellinData ε ℓ
                ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨R, hR, hweight⟩ :=
    saddleMellinInversePower_horizontalStrip_bounded hr hAB
  obtain ⟨C, hC, hdata⟩ :=
    minusSaddleMellinData_horizontalStrip_polynomial_bound
      hε hℓ horder hAB m
  refine ⟨R * C, mul_nonneg hR hC, ?_⟩
  intro a ha t ht
  calc
    |t| ^ m *
        ‖saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          minusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
        (|t| ^ m *
          ‖minusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
        rw [norm_mul]
        ring
    _ ≤ R * C := by
      gcongr
      · exact hweight a ha t
      · exact hdata a ha t ht

theorem saddleHorizontalIntegral_tendsto_zero
    {F : ℂ → ℂ} {A B C : ℝ}
    (hAB : A ≤ B)
    (hdecay : ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
      1 ≤ |t| →
        |t| * ‖F ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C)
    (s : ℝ) (hs : |s| = 1) :
    Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          F ((a : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
  have hdiv : Tendsto
      (fun T : ℝ => C / T)
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hmajor : Tendsto
      (fun T : ℝ => C / T * |B - A|)
      Filter.atTop (𝓝 0) := by
    simpa using! hdiv.mul_const |B - A|
  apply squeeze_zero_norm' (a := fun T : ℝ =>
    C / T * |B - A|) ?_ hmajor
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro a ha
  rw [uIoc_of_le hAB] at ha
  have ha' : a ∈ Set.Icc A B := ⟨ha.1.le, ha.2⟩
  have habs : |s * T| = T := by
    rw [abs_mul, hs, one_mul, abs_of_nonneg hTpos.le]
  have htail := hdecay a ha' (s * T) (by rw [habs]; exact hT)
  rw [habs] at htail
  apply (le_div_iff₀ hTpos).2
  simpa [mul_comm] using! htail

theorem plusSaddleMellinData_weighted_horizontalIntegral_tendsto_zero
    {ε ℓ r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r)
    {A B : ℝ} (hAB : A ≤ B)
    (s : ℝ) (hs : |s| = 1) :
    Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleMellinInversePower r
            ((a : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I) *
            plusSaddleMellinData ε ℓ
              ((a : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    plusSaddleMellinData_weighted_horizontalStrip_polynomial_bound
      hε hℓ horder hr hAB 1
  apply saddleHorizontalIntegral_tendsto_zero
    (F := fun z : ℂ =>
      saddleMellinInversePower r z *
        plusSaddleMellinData ε ℓ z)
    hAB (C := C) ?_ s hs
  simpa using! hbound

theorem minusSaddleMellinData_weighted_horizontalIntegral_tendsto_zero
    {ε ℓ r : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r)
    {A B : ℝ} (hAB : A ≤ B)
    (s : ℝ) (hs : |s| = 1) :
    Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleMellinInversePower r
            ((a : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I) *
            minusSaddleMellinData ε ℓ
              ((a : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    minusSaddleMellinData_weighted_horizontalStrip_polynomial_bound
      hε hℓ horder hr hAB 1
  apply saddleHorizontalIntegral_tendsto_zero
    (F := fun z : ℂ =>
      saddleMellinInversePower r z *
        minusSaddleMellinData ε ℓ z)
    hAB (C := C) ?_ s hs
  simpa using! hbound

theorem saddleGaussianPoleRepresentative_weighted_horizontalStrip_bound
    {r A B : ℝ} (hr : 0 < r) (hAB : A ≤ B)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| *
            ‖saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  have hpower : Continuous
      (fun a : ℝ => r ^ (-a)) :=
    (Real.continuous_const_rpow hr.ne').comp
      (by fun_prop)
  have hgaussian : Continuous
      (fun a : ℝ =>
        Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2)) := by
    fun_prop
  have hcoefficient : Continuous
      (fun a : ℝ =>
        r ^ (-a) *
          Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2)) :=
    hpower.mul hgaussian
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.bddAbove_image
      hcoefficient.continuousOn
  have hAmem : A ∈ Set.Icc A B := ⟨le_rfl, hAB⟩
  have hnonneg : 0 ≤ C :=
    (show 0 ≤ r ^ (-A) *
      Real.exp ((A + ((2 * n : ℕ) : ℝ)) ^ 2) by
        positivity).trans
          (hC (Set.mem_image_of_mem _ hAmem))
  refine ⟨C, hnonneg, ?_⟩
  intro a ha t ht
  have hden :
      |t| ≤
        ‖(a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)‖ := by
    simpa [Complex.mul_im] using!
      (Complex.abs_im_le_norm
        ((a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)))
  have hdenpos :
      0 < ‖(a : ℂ) + (t : ℂ) * Complex.I +
        ((2 * n : ℕ) : ℂ)‖ :=
    (lt_of_lt_of_le zero_lt_one ht).trans_le hden
  have hfrac :
      |t| /
        ‖(a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)‖ ≤ 1 :=
    (div_le_one hdenpos).2 hden
  have hexp : Real.exp (-t ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (sq_nonneg t))
  rw [norm_mul,
    saddleMellinInversePower_shiftedLine_norm hr a t,
    saddleGaussianPoleRepresentative_shiftedLine_norm,
    sub_eq_add_neg, Real.exp_add]
  calc
    |t| *
        (r ^ (-a) *
          (Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2) *
            Real.exp (-t ^ 2) /
            ‖(a : ℂ) + (t : ℂ) * Complex.I +
              ((2 * n : ℕ) : ℂ)‖)) =
      (r ^ (-a) *
        Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2)) *
        (Real.exp (-t ^ 2) *
          (|t| /
            ‖(a : ℂ) + (t : ℂ) * Complex.I +
              ((2 * n : ℕ) : ℂ)‖)) := by
        ring
    _ ≤ (r ^ (-a) *
        Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2)) * 1 := by
      apply mul_le_mul_of_nonneg_left
        (mul_le_one₀ hexp
          (div_nonneg (abs_nonneg t) (norm_nonneg _)) hfrac)
      positivity
    _ = r ^ (-a) *
        Real.exp ((a + ((2 * n : ℕ) : ℝ)) ^ 2) :=
      mul_one _
    _ ≤ C := hC (Set.mem_image_of_mem _ ha)

theorem saddleFiniteGaussianPoleWeighted_horizontalStrip_bound
    {r A B : ℝ} (hr : 0 < r) (hAB : A ≤ B)
    (c : ℕ → ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| *
            ‖saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              (∑ n ∈ Finset.range (N + 1),
                c n * saddleGaussianPoleRepresentative n
                  ((a : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C := by
  choose G hG hbound using
    (fun n : ℕ =>
      saddleGaussianPoleRepresentative_weighted_horizontalStrip_bound
        hr hAB n)
  let C : ℝ :=
    ∑ n ∈ Finset.range (N + 1), ‖c n‖ * G n
  have hC : 0 ≤ C := by
    unfold C
    exact Finset.sum_nonneg
      (fun n _ => mul_nonneg (norm_nonneg _) (hG n))
  refine ⟨C, hC, ?_⟩
  intro a ha t ht
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  change
    |t| *
      ‖saddleMellinInversePower r z *
        (∑ n ∈ Finset.range (N + 1),
          c n * saddleGaussianPoleRepresentative n z)‖ ≤ C
  calc
    |t| *
        ‖saddleMellinInversePower r z *
          (∑ n ∈ Finset.range (N + 1),
            c n * saddleGaussianPoleRepresentative n z)‖ =
      |t| *
        ‖∑ n ∈ Finset.range (N + 1),
          saddleMellinInversePower r z *
            (c n * saddleGaussianPoleRepresentative n z)‖ := by
        rw [Finset.mul_sum]
    _ ≤ |t| *
        ∑ n ∈ Finset.range (N + 1),
          ‖saddleMellinInversePower r z *
            (c n * saddleGaussianPoleRepresentative n z)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = ∑ n ∈ Finset.range (N + 1),
          ‖c n‖ *
            (|t| *
              ‖saddleMellinInversePower r z *
                saddleGaussianPoleRepresentative n z‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_mul, norm_mul, norm_mul]
        ring
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          ‖c n‖ * G n := by
        apply Finset.sum_le_sum
        intro n _
        exact mul_le_mul_of_nonneg_left
          (by simpa [z] using! hbound n a ha t ht)
          (norm_nonneg _)
    _ = C := rfl

theorem saddleNonzeroFrequency_ne_pole
    (a : ℝ) {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    (a : ℂ) + (t : ℂ) * Complex.I ≠
      (-((2 * n : ℕ) : ℂ)) := by
  intro heq
  have him := congrArg Complex.im heq
  norm_num [Complex.mul_im] at him
  exact ht him

theorem plusSaddleFiniteRapidContourIntegrand_horizontalStrip_bound
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| *
            ‖plusSaddleFiniteRapidContourIntegrand ε ℓ N r
              ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨D, hD, hdata⟩ :=
    plusSaddleMellinData_weighted_horizontalStrip_polynomial_bound
      hε hℓ horder hr hAB 1
  obtain ⟨G, hG, hgaussian⟩ :=
    saddleFiniteGaussianPoleWeighted_horizontalStrip_bound
      hr hAB (plusSaddlePoleResidue ε ℓ) N
  refine ⟨D + G, add_nonneg hD hG, ?_⟩
  intro a ha t ht
  have htne : t ≠ 0 := by
    intro hzero
    norm_num [hzero] at ht
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  have hz : z ∈ saddleFinitePoleHalfPlane N := by
    change -(2 * ((N : ℝ) + 1)) < z.re
    try dsimp [z]
    simpa [Complex.mul_re] using! hhalf.trans_le ha.1
  have hpoles : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ)) := by
    intro n
    exact saddleNonzeroFrequency_ne_pole a htne n
  change
    |t| *
      ‖plusSaddleFiniteRapidContourIntegrand ε ℓ N r z‖ ≤
        D + G
  unfold plusSaddleFiniteRapidContourIntegrand
  rw [plusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
    hε horder ℓ N hz hpoles]
  unfold plusSaddleFiniteRapidPoleSubtraction
  rw [mul_sub]
  calc
    |t| *
        ‖saddleMellinInversePower r z *
            plusSaddleMellinData ε ℓ z -
          saddleMellinInversePower r z *
            (∑ n ∈ Finset.range (N + 1),
              plusSaddlePoleResidue ε ℓ n *
                saddleGaussianPoleRepresentative n z)‖ ≤
      |t| *
        (‖saddleMellinInversePower r z *
            plusSaddleMellinData ε ℓ z‖ +
          ‖saddleMellinInversePower r z *
            (∑ n ∈ Finset.range (N + 1),
              plusSaddlePoleResidue ε ℓ n *
                saddleGaussianPoleRepresentative n z)‖) := by
        gcongr
        exact norm_sub_le _ _
    _ = |t| *
          ‖saddleMellinInversePower r z *
            plusSaddleMellinData ε ℓ z‖ +
        |t| *
          ‖saddleMellinInversePower r z *
            (∑ n ∈ Finset.range (N + 1),
              plusSaddlePoleResidue ε ℓ n *
                saddleGaussianPoleRepresentative n z)‖ := by
        ring
    _ ≤ D + G := by
      apply add_le_add
      · simpa [z] using! hdata a ha t ht
      · simpa [z] using! hgaussian a ha t ht

theorem minusSaddleFiniteRapidContourIntegrand_horizontalStrip_bound
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| *
            ‖minusSaddleFiniteRapidContourIntegrand ε ℓ N r
              ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨D, hD, hdata⟩ :=
    minusSaddleMellinData_weighted_horizontalStrip_polynomial_bound
      hε hℓ horder hr hAB 1
  obtain ⟨G, hG, hgaussian⟩ :=
    saddleFiniteGaussianPoleWeighted_horizontalStrip_bound
      hr hAB (minusSaddlePoleResidue ε ℓ) N
  refine ⟨D + G, add_nonneg hD hG, ?_⟩
  intro a ha t ht
  have htne : t ≠ 0 := by
    intro hzero
    norm_num [hzero] at ht
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  have hz : z ∈ saddleFinitePoleHalfPlane N := by
    change -(2 * ((N : ℝ) + 1)) < z.re
    try dsimp [z]
    simpa [Complex.mul_re] using! hhalf.trans_le ha.1
  have hpoles : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ)) := by
    intro n
    exact saddleNonzeroFrequency_ne_pole a htne n
  change
    |t| *
      ‖minusSaddleFiniteRapidContourIntegrand ε ℓ N r z‖ ≤
        D + G
  unfold minusSaddleFiniteRapidContourIntegrand
  rw [minusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
    hε horder ℓ N hz hpoles]
  unfold minusSaddleFiniteRapidPoleSubtraction
  rw [mul_sub]
  calc
    |t| *
        ‖saddleMellinInversePower r z *
            minusSaddleMellinData ε ℓ z -
          saddleMellinInversePower r z *
            (∑ n ∈ Finset.range (N + 1),
              minusSaddlePoleResidue ε ℓ n *
                saddleGaussianPoleRepresentative n z)‖ ≤
      |t| *
        (‖saddleMellinInversePower r z *
            minusSaddleMellinData ε ℓ z‖ +
          ‖saddleMellinInversePower r z *
            (∑ n ∈ Finset.range (N + 1),
              minusSaddlePoleResidue ε ℓ n *
                saddleGaussianPoleRepresentative n z)‖) := by
        gcongr
        exact norm_sub_le _ _
    _ = |t| *
          ‖saddleMellinInversePower r z *
            minusSaddleMellinData ε ℓ z‖ +
        |t| *
          ‖saddleMellinInversePower r z *
            (∑ n ∈ Finset.range (N + 1),
              minusSaddlePoleResidue ε ℓ n *
                saddleGaussianPoleRepresentative n z)‖ := by
        ring
    _ ≤ D + G := by
      apply add_le_add
      · simpa [z] using! hdata a ha t ht
      · simpa [z] using! hgaussian a ha t ht

theorem plusSaddleFiniteRapidContourIntegrand_horizontalIntegral_tendsto_zero
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B)
    (s : ℝ) (hs : |s| = 1) :
    Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          plusSaddleFiniteRapidContourIntegrand ε ℓ N r
            ((a : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    plusSaddleFiniteRapidContourIntegrand_horizontalStrip_bound
      hε hℓ horder hr N hhalf hAB
  exact saddleHorizontalIntegral_tendsto_zero
    (F := plusSaddleFiniteRapidContourIntegrand ε ℓ N r)
    hAB hbound s hs

theorem minusSaddleFiniteRapidContourIntegrand_horizontalIntegral_tendsto_zero
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B)
    (s : ℝ) (hs : |s| = 1) :
    Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          minusSaddleFiniteRapidContourIntegrand ε ℓ N r
            ((a : ℂ) + ((s * T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    minusSaddleFiniteRapidContourIntegrand_horizontalStrip_bound
      hε hℓ horder hr N hhalf hAB
  exact saddleHorizontalIntegral_tendsto_zero
    (F := minusSaddleFiniteRapidContourIntegrand ε ℓ N r)
    hAB hbound s hs

def saddleCauchyPolePrimitive (a t : ℝ) : ℂ :=
  (Real.arctan (t / a) : ℂ) -
    ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) *
      Complex.I

theorem saddleCauchyPolePrimitive_hasDerivAt
    {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (saddleCauchyPolePrimitive a)
      (((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) t := by
  have hden : a ^ 2 + t ^ 2 ≠ 0 := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg t]
  have hatan : HasDerivAt
      (fun y : ℝ => Real.arctan (y / a))
      (a / (a ^ 2 + t ^ 2)) t := by
    convert! (Real.hasDerivAt_arctan (t / a)).comp t
      ((hasDerivAt_id t).div_const a) using 1
    field_simp [ha, hden]
  have hquadratic : HasDerivAt
      (fun y : ℝ => a ^ 2 + y ^ 2)
      (2 * t) t := by
    convert! ((hasDerivAt_id t).pow 2).const_add
      (a ^ 2) using 1; simp [id]
  have hlog : HasDerivAt
      (fun y : ℝ => Real.log (a ^ 2 + y ^ 2) / 2)
      (t / (a ^ 2 + t ^ 2)) t := by
    convert! ((Real.hasDerivAt_log hden).comp t
      hquadratic).div_const 2 using 1
    field_simp [hden]
  have hvalue :
      ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) -
        ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
          Complex.I =
      ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
    have hz : (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro hz
      apply ha
      have hre := congrArg Complex.re hz
      simpa [Complex.mul_re] using! hre
    have hcden : ((a ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden
    have hcden' : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
      simpa using! hcden
    apply (mul_eq_one_iff_eq_inv₀ hz).mp
    push_cast
    field_simp [hcden', Complex.I_sq]; ring_nf; simp [Complex.I_sq]
  rw [← hvalue]
  exact hatan.ofReal_comp.sub
    (hlog.ofReal_comp.mul_const Complex.I)

theorem saddleCauchyPole_symmetric_intervalIntegral
    {a : ℝ} (ha : a ≠ 0) (T : ℝ) :
    (∫ t in -T..T,
      ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  have hline : Continuous
      (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) := by
    fun_prop
  have hnonzero : ∀ t : ℝ,
      (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t hzero
    apply ha
    have hre := congrArg Complex.re hzero
    simpa [Complex.mul_re] using! hre
  have hint : IntervalIntegrable
      (fun t : ℝ =>
        ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹)
      volume (-T) T :=
    (hline.inv₀ hnonzero).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => saddleCauchyPolePrimitive_hasDerivAt ha t)
      hint]
  unfold saddleCauchyPolePrimitive
  simp [neg_div, Real.arctan_neg, pow_two]; ring

theorem saddleInfiniteRectangle_vertical_integral_eq
    {F : ℂ → ℂ} {A B : ℝ}
    (hA : Integrable
      (fun t : ℝ => F ((A : ℂ) + (t : ℂ) * Complex.I)))
    (hB : Integrable
      (fun t : ℝ => F ((B : ℂ) + (t : ℂ) * Complex.I)))
    (hlower : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0))
    (hupper : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          F ((a : ℂ) + (T : ℂ) * Complex.I))
      Filter.atTop (𝓝 0))
    (hrectangle : ∀ T : ℝ,
      (∫ a in A..B,
        F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ a in A..B,
        F ((a : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I *
        (∫ t in -T..T,
          F ((B : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I *
        (∫ t in -T..T,
          F ((A : ℂ) + (t : ℂ) * Complex.I)) = 0) :
    (∫ t : ℝ,
      F ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      F ((A : ℂ) + (t : ℂ) * Complex.I)) := by
  have hright : Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          F ((B : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop
      (𝓝 (∫ t : ℝ,
        F ((B : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hB
      tendsto_neg_atTop_atBot tendsto_id
  have hleft : Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          F ((A : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop
      (𝓝 (∫ t : ℝ,
        F ((A : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hA
      tendsto_neg_atTop_atBot tendsto_id
  have hlimit : Tendsto
      (fun T : ℝ =>
        (∫ a in A..B,
          F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ a in A..B,
          F ((a : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I *
          (∫ t in -T..T,
            F ((B : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I *
          (∫ t in -T..T,
            F ((A : ℂ) + (t : ℂ) * Complex.I)))
      Filter.atTop
      (𝓝 (Complex.I *
        (∫ t : ℝ,
          F ((B : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I *
        (∫ t : ℝ,
          F ((A : ℂ) + (t : ℂ) * Complex.I)))) := by
    simpa using!
      (((hlower.sub hupper).add
        (tendsto_const_nhds.mul hright)).sub
          (tendsto_const_nhds.mul hleft))
  have hzero : Tendsto
      (fun T : ℝ =>
        (∫ a in A..B,
          F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ a in A..B,
          F ((a : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I *
          (∫ t in -T..T,
            F ((B : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I *
          (∫ t in -T..T,
            F ((A : ℂ) + (t : ℂ) * Complex.I)))
      Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (0 : ℂ))
        Filter.atTop (𝓝 0)).congr'
          (Filter.Eventually.of_forall
            (fun T : ℝ => (hrectangle T).symm))
  have hidentity :
      Complex.I *
        ((∫ t : ℝ,
          F ((B : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ,
            F ((A : ℂ) + (t : ℂ) * Complex.I))) = 0 := by
    simpa [mul_sub] using!
      (tendsto_nhds_unique hlimit hzero)
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hidentity).resolve_left
      Complex.I_ne_zero)

theorem plusSaddleFiniteRapidContourIntegrand_vertical_integral_eq
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B)
    (hApole : ∀ n : ℕ, A ≠ -((2 * n : ℕ) : ℝ))
    (hBpole : ∀ n : ℕ, B ≠ -((2 * n : ℕ) : ℝ)) :
    (∫ t : ℝ,
      plusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      plusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((A : ℂ) + (t : ℂ) * Complex.I)) := by
  have hhalfB : -(2 * ((N : ℝ) + 1)) < B :=
    hhalf.trans_le hAB
  have hleft :=
    plusSaddleFiniteRapidContourIntegrand_shiftedLine_integrable
      hε hℓ horder N hhalf hApole hr
  have hright :=
    plusSaddleFiniteRapidContourIntegrand_shiftedLine_integrable
      hε hℓ horder N hhalfB hBpole hr
  have hlower : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          plusSaddleFiniteRapidContourIntegrand ε ℓ N r
            ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
    simpa using!
      plusSaddleFiniteRapidContourIntegrand_horizontalIntegral_tendsto_zero
        hε hℓ horder hr N hhalf hAB
          (-1 : ℝ) (by norm_num)
  have hupper : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          plusSaddleFiniteRapidContourIntegrand ε ℓ N r
            ((a : ℂ) + (T : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
    simpa using!
      plusSaddleFiniteRapidContourIntegrand_horizontalIntegral_tendsto_zero
        hε hℓ horder hr N hhalf hAB
          (1 : ℝ) (by norm_num)
  apply saddleInfiniteRectangle_vertical_integral_eq
    hleft hright hlower hupper
  intro T
  let z : ℂ := (A : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (B : ℂ) + (T : ℂ) * Complex.I
  have hz : z ∈ saddleFinitePoleHalfPlane N := by
    change -(2 * ((N : ℝ) + 1)) < z.re
    simpa [z, Complex.mul_re] using! hhalf
  have hw : w ∈ saddleFinitePoleHalfPlane N := by
    change -(2 * ((N : ℝ) + 1)) < w.re
    simpa [w, Complex.mul_re] using! hhalfB
  simpa [z, w, Complex.mul_re, Complex.mul_im,
    smul_eq_mul] using!
      plusSaddleFiniteRapidContourIntegrand_boundary_rectangle
        hε horder ℓ N hr z w hz hw

theorem minusSaddleFiniteRapidContourIntegrand_vertical_integral_eq
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B)
    (hApole : ∀ n : ℕ, A ≠ -((2 * n : ℕ) : ℝ))
    (hBpole : ∀ n : ℕ, B ≠ -((2 * n : ℕ) : ℝ)) :
    (∫ t : ℝ,
      minusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      minusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((A : ℂ) + (t : ℂ) * Complex.I)) := by
  have hhalfB : -(2 * ((N : ℝ) + 1)) < B :=
    hhalf.trans_le hAB
  have hleft :=
    minusSaddleFiniteRapidContourIntegrand_shiftedLine_integrable
      hε hℓ horder N hhalf hApole hr
  have hright :=
    minusSaddleFiniteRapidContourIntegrand_shiftedLine_integrable
      hε hℓ horder N hhalfB hBpole hr
  have hlower : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          minusSaddleFiniteRapidContourIntegrand ε ℓ N r
            ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
    simpa using!
      minusSaddleFiniteRapidContourIntegrand_horizontalIntegral_tendsto_zero
        hε hℓ horder hr N hhalf hAB
          (-1 : ℝ) (by norm_num)
  have hupper : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          minusSaddleFiniteRapidContourIntegrand ε ℓ N r
            ((a : ℂ) + (T : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
    simpa using!
      minusSaddleFiniteRapidContourIntegrand_horizontalIntegral_tendsto_zero
        hε hℓ horder hr N hhalf hAB
          (1 : ℝ) (by norm_num)
  apply saddleInfiniteRectangle_vertical_integral_eq
    hleft hright hlower hupper
  intro T
  let z : ℂ := (A : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (B : ℂ) + (T : ℂ) * Complex.I
  have hz : z ∈ saddleFinitePoleHalfPlane N := by
    change -(2 * ((N : ℝ) + 1)) < z.re
    simpa [z, Complex.mul_re] using! hhalf
  have hw : w ∈ saddleFinitePoleHalfPlane N := by
    change -(2 * ((N : ℝ) + 1)) < w.re
    simpa [w, Complex.mul_re] using! hhalfB
  simpa [z, w, Complex.mul_re, Complex.mul_im,
    smul_eq_mul] using!
      minusSaddleFiniteRapidContourIntegrand_boundary_rectangle
        hε horder ℓ N hr z w hz hw

theorem plusSaddleSpectrum_moment_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (k : ℕ) :
    Integrable (fun t : ℝ =>
      (t : ℂ) ^ k * plusSaddleSpectrum ε ℓ t) := by
  apply integrable_of_continuous_polynomial_decay
    (plusSaddleSpectrum_continuous hε hℓ horder)
  intro j
  refine ⟨((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
    ((2 : ℝ) ^ (j + 3) *
      Real.Gamma (ℓ / 2 + (j + 3)) *
      Real.exp (2 * |ℓ| * saddleShellTotalVariation ε)), ?_, ?_⟩
  · have hgamma : 0 < Real.Gamma (ℓ / 2 + (j + 3)) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  · intro t ht
    exact plusSaddleSpectrum_vertical_polynomial_bound
      hε hℓ horder ht j

theorem minusSaddleSpectrum_moment_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (k : ℕ) :
    Integrable (fun t : ℝ =>
      (t : ℂ) ^ k * minusSaddleSpectrum ε ℓ t) := by
  apply integrable_of_continuous_polynomial_decay
    (minusSaddleSpectrum_continuous hε hℓ horder)
  intro j
  refine ⟨((1 + |beta ε|) * (1 + ℓ⁻¹) ^ 3) *
    ((2 : ℝ) ^ (j + 3) *
      Real.Gamma (ℓ / 2 + (j + 3)) *
      Real.exp (2 * |ℓ| * saddleShellTotalVariation ε)), ?_, ?_⟩
  · have hgamma : 0 < Real.Gamma (ℓ / 2 + (j + 3)) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  · intro t ht
    exact minusSaddleSpectrum_vertical_polynomial_bound
      hε hℓ horder ht j

theorem plusSaddleSpectrum_norm_moment_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (k : ℕ) :
    Integrable (fun t : ℝ =>
      |t| ^ k * ‖plusSaddleSpectrum ε ℓ t‖) := by
  simpa [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs] using!
      (plusSaddleSpectrum_moment_integrable
        hε hℓ horder k).norm

theorem minusSaddleSpectrum_norm_moment_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (k : ℕ) :
    Integrable (fun t : ℝ =>
      |t| ^ k * ‖minusSaddleSpectrum ε ℓ t‖) := by
  simpa [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs] using!
      (minusSaddleSpectrum_moment_integrable
        hε hℓ horder k).norm

def plusSaddleFourierData (ε ℓ y : ℝ) : ℂ :=
  plusSaddleSpectrum ε ℓ (-(2 * Real.pi * y))

def minusSaddleFourierData (ε ℓ y : ℝ) : ℂ :=
  minusSaddleSpectrum ε ℓ (-(2 * Real.pi * y))

theorem integrable_scaled_norm_moment
    {F : ℝ → ℂ} (hF : Continuous F)
    (hmom : ∀ j : ℕ,
      Integrable (fun t : ℝ => |t| ^ j * ‖F t‖))
    {c : ℝ} (hc : c ≠ 0) (hclarge : 1 ≤ |c|) (k : ℕ) :
    Integrable (fun y : ℝ => ‖y‖ ^ k * ‖F (c * y)‖) := by
  have hbase : Integrable (fun y : ℝ =>
      |c * y| ^ k * ‖F (c * y)‖) :=
    (hmom k).comp_mul_left' hc
  have hcomp : Continuous (fun y : ℝ => F (c * y)) :=
    hF.comp (by fun_prop)
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => |y| ^ k * ‖F (c * y)‖) :=
    ((continuous_abs.pow k).mul hcomp.norm).aestronglyMeasurable
  have hresult : Integrable
      (fun y : ℝ => |y| ^ k * ‖F (c * y)‖) := by
    apply hbase.mono' hmeas
    filter_upwards [] with y
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg y) k)
        (norm_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [abs_mul]
    gcongr
    calc
      |y| = 1 * |y| := by ring
      _ ≤ |c| * |y| := by gcongr
  simpa only [Real.norm_eq_abs] using! hresult

theorem plusSaddleFourierData_norm_moment_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (k : ℕ) :
    Integrable (fun y : ℝ =>
      ‖y‖ ^ k * ‖plusSaddleFourierData ε ℓ y‖) := by
  let c : ℝ := -(2 * Real.pi)
  have hc : c ≠ 0 := by
    try dsimp [c]
    exact neg_ne_zero.mpr
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hclarge : 1 ≤ |c| := by
    try dsimp [c]
    rw [abs_neg, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    nlinarith [Real.pi_gt_three]
  have h := integrable_scaled_norm_moment
    (plusSaddleSpectrum_continuous hε hℓ horder)
    (fun j => plusSaddleSpectrum_norm_moment_integrable
      hε hℓ horder j) hc hclarge k
  simpa [plusSaddleFourierData, c, neg_mul, mul_assoc] using! h

theorem minusSaddleFourierData_norm_moment_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (k : ℕ) :
    Integrable (fun y : ℝ =>
      ‖y‖ ^ k * ‖minusSaddleFourierData ε ℓ y‖) := by
  let c : ℝ := -(2 * Real.pi)
  have hc : c ≠ 0 := by
    try dsimp [c]
    exact neg_ne_zero.mpr
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hclarge : 1 ≤ |c| := by
    try dsimp [c]
    rw [abs_neg, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    nlinarith [Real.pi_gt_three]
  have h := integrable_scaled_norm_moment
    (minusSaddleSpectrum_continuous hε hℓ horder)
    (fun j => minusSaddleSpectrum_norm_moment_integrable
      hε hℓ horder j) hc hclarge k
  simpa [minusSaddleFourierData, c, neg_mul, mul_assoc] using! h

theorem plusSaddleFourierData_fourier_contDiff {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiff ℝ ∞ (𝓕 (plusSaddleFourierData ε ℓ)) := by
  exact Real.contDiff_fourier (N := ⊤) (fun n _ =>
    plusSaddleFourierData_norm_moment_integrable
      hε hℓ horder n)

theorem minusSaddleFourierData_fourier_contDiff {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiff ℝ ∞ (𝓕 (minusSaddleFourierData ε ℓ)) := by
  exact Real.contDiff_fourier (N := ⊤) (fun n _ =>
    minusSaddleFourierData_norm_moment_integrable
      hε hℓ horder n)

theorem plusSaddleMellinData_fourier_vertical (ε ℓ y : ℝ) :
    plusSaddleMellinData ε ℓ
      ((ℓ : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I) =
        plusSaddleFourierData ε ℓ y := by
  have harg :
      ((ℓ : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I) =
        ((ℓ : ℂ) - Complex.I *
          ((-(2 * Real.pi * y) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg, plusSaddleMellinData_vertical]
  rfl

theorem minusSaddleMellinData_fourier_vertical (ε ℓ y : ℝ) :
    minusSaddleMellinData ε ℓ
      ((ℓ : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I) =
        minusSaddleFourierData ε ℓ y := by
  have harg :
      ((ℓ : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I) =
        ((ℓ : ℂ) - Complex.I *
          ((-(2 * Real.pi * y) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg, minusSaddleMellinData_vertical]
  rfl

theorem plusSaddleProfile_eq_fourier (ε ℓ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    plusSaddleProfile ε ℓ r =
      (r ^ (-ℓ) : ℝ) *
        (𝓕 (plusSaddleFourierData ε ℓ)) (Real.log r) := by
  have hline : (fun y : ℝ =>
      plusSaddleMellinData ε ℓ
        ((ℓ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I)) =
        plusSaddleFourierData ε ℓ := by
    funext y
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using! plusSaddleMellinData_fourier_vertical ε ℓ y
  unfold plusSaddleProfile
  rw [if_neg hr.ne', mellinInv_eq_fourierInv ℓ
    (plusSaddleMellinData ε ℓ) hr, hline,
    Real.fourierInv_eq_fourier_neg]
  simp only [neg_neg, smul_eq_mul]
  have hpow :
      (r : ℂ) ^ (-(ℓ : ℂ)) = ((r ^ (-ℓ) : ℝ) : ℂ) := by
    simpa using! (Complex.ofReal_cpow hr.le (-ℓ)).symm
  rw [hpow]

theorem minusSaddleProfile_eq_fourier (ε ℓ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    minusSaddleProfile ε ℓ r =
      (r ^ (-ℓ) : ℝ) *
        (𝓕 (minusSaddleFourierData ε ℓ)) (Real.log r) := by
  have hline : (fun y : ℝ =>
      minusSaddleMellinData ε ℓ
        ((ℓ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I)) =
        minusSaddleFourierData ε ℓ := by
    funext y
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using! minusSaddleMellinData_fourier_vertical ε ℓ y
  unfold minusSaddleProfile
  rw [if_neg hr.ne', mellinInv_eq_fourierInv ℓ
    (minusSaddleMellinData ε ℓ) hr, hline,
    Real.fourierInv_eq_fourier_neg]
  simp only [neg_neg, smul_eq_mul]
  have hpow :
      (r : ℂ) ^ (-(ℓ : ℂ)) = ((r ^ (-ℓ) : ℝ) : ℂ) := by
    simpa using! (Complex.ofReal_cpow hr.le (-ℓ)).symm
  rw [hpow]

theorem plusSaddleProfile_contDiffOn {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiffOn ℝ ∞ (plusSaddleProfile ε ℓ) (Set.Ioi 0) := by
  have hpow : ContDiffOn ℝ ∞
      (fun r : ℝ => r ^ (-ℓ)) (Set.Ioi 0) :=
    contDiff_id.contDiffOn.rpow_const_of_ne
      (fun r hr => (show 0 < r from hr).ne')
  have hweight : ContDiffOn ℝ ∞
      (fun r : ℝ => ((r ^ (-ℓ) : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.ofRealCLM.contDiff.fun_comp_contDiffOn hpow
  have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
    contDiff_id.contDiffOn.log
      (fun r hr => (show 0 < r from hr).ne')
  have hfourier : ContDiffOn ℝ ∞
      (fun r : ℝ =>
        (𝓕 (plusSaddleFourierData ε ℓ)) (Real.log r))
      (Set.Ioi 0) :=
    (plusSaddleFourierData_fourier_contDiff hε hℓ horder).fun_comp_contDiffOn hlog
  exact (hweight.mul hfourier).congr
    (fun r hr => (plusSaddleProfile_eq_fourier
      ε ℓ (show 0 < r from hr)))

theorem minusSaddleProfile_contDiffOn {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiffOn ℝ ∞ (minusSaddleProfile ε ℓ) (Set.Ioi 0) := by
  have hpow : ContDiffOn ℝ ∞
      (fun r : ℝ => r ^ (-ℓ)) (Set.Ioi 0) :=
    contDiff_id.contDiffOn.rpow_const_of_ne
      (fun r hr => (show 0 < r from hr).ne')
  have hweight : ContDiffOn ℝ ∞
      (fun r : ℝ => ((r ^ (-ℓ) : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.ofRealCLM.contDiff.fun_comp_contDiffOn hpow
  have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
    contDiff_id.contDiffOn.log
      (fun r hr => (show 0 < r from hr).ne')
  have hfourier : ContDiffOn ℝ ∞
      (fun r : ℝ =>
        (𝓕 (minusSaddleFourierData ε ℓ)) (Real.log r))
      (Set.Ioi 0) :=
    (minusSaddleFourierData_fourier_contDiff hε hℓ horder).fun_comp_contDiffOn hlog
  exact (hweight.mul hfourier).congr
    (fun r hr => (minusSaddleProfile_eq_fourier
      ε ℓ (show 0 < r from hr)))

theorem plusSaddleFunction_contDiffOn {ε : ℝ}
    (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiffOn ℝ ∞ (plusSaddleFunction ε d)
      ({0}ᶜ : Set (Euclidean d)) := by
  have hdimension : 0 < (d : ℝ) / 2 := by
    exact div_pos (by exact_mod_cast hd) (by norm_num)
  have hnorm : ContDiffOn ℝ ∞
      (fun x : Euclidean d => ‖x‖)
      ({0}ᶜ : Set (Euclidean d)) := by
    apply ContDiffOn.norm ℝ
    · exact contDiff_id.contDiffOn
    · intro x hx
      simpa only [Set.mem_compl_iff,
        Set.mem_singleton_iff] using! hx
  have hmaps : Set.MapsTo
      (fun x : Euclidean d => ‖x‖)
      ({0}ᶜ : Set (Euclidean d)) (Set.Ioi 0) := by
    intro x hx
    change 0 < ‖x‖
    apply norm_pos_iff.mpr
    simpa only [Set.mem_compl_iff,
      Set.mem_singleton_iff] using! hx
  simpa only [plusSaddleFunction, Function.comp_apply] using!
    (plusSaddleProfile_contDiffOn
      hε hdimension horder).comp hnorm hmaps

theorem minusSaddleFunction_contDiffOn {ε : ℝ}
    (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiffOn ℝ ∞ (minusSaddleFunction ε d)
      ({0}ᶜ : Set (Euclidean d)) := by
  have hdimension : 0 < (d : ℝ) / 2 := by
    exact div_pos (by exact_mod_cast hd) (by norm_num)
  have hnorm : ContDiffOn ℝ ∞
      (fun x : Euclidean d => ‖x‖)
      ({0}ᶜ : Set (Euclidean d)) := by
    apply ContDiffOn.norm ℝ
    · exact contDiff_id.contDiffOn
    · intro x hx
      simpa only [Set.mem_compl_iff,
        Set.mem_singleton_iff] using! hx
  have hmaps : Set.MapsTo
      (fun x : Euclidean d => ‖x‖)
      ({0}ᶜ : Set (Euclidean d)) (Set.Ioi 0) := by
    intro x hx
    change 0 < ‖x‖
    apply norm_pos_iff.mpr
    simpa only [Set.mem_compl_iff,
      Set.mem_singleton_iff] using! hx
  simpa only [minusSaddleFunction, Function.comp_apply] using!
    (minusSaddleProfile_contDiffOn
      hε hdimension horder).comp hnorm hmaps

theorem plusSaddleSpectrum_conj (ε ℓ t : ℝ) :
    starRingEnd ℂ (plusSaddleSpectrum ε ℓ t) =
      plusSaddleSpectrum ε ℓ (-t) := by
  unfold plusSaddleSpectrum
  rw [map_mul, saddleEnvelope_conj, plusPolynomial_conj]
  congr 1
  simp only [map_div₀, Complex.conj_ofReal]
  have hneg :
      ((-t : ℝ) : ℂ) / (ℓ : ℂ) =
        -((t : ℂ) / (ℓ : ℂ)) := by
    push_cast
    ring
  rw [hneg]
  simpa using!
    (minusPolynomial_neg ε (-((t : ℂ) / (ℓ : ℂ))))

theorem minusSaddleSpectrum_conj (ε ℓ t : ℝ) :
    starRingEnd ℂ (minusSaddleSpectrum ε ℓ t) =
      minusSaddleSpectrum ε ℓ (-t) := by
  unfold minusSaddleSpectrum
  rw [map_mul, saddleEnvelope_conj, minusPolynomial_conj]
  congr 1
  simp only [map_div₀, Complex.conj_ofReal]
  have hneg :
      ((-t : ℝ) : ℂ) / (ℓ : ℂ) =
        -((t : ℂ) / (ℓ : ℂ)) := by
    push_cast
    ring
  rw [hneg]
  exact (minusPolynomial_neg ε ((t : ℂ) / (ℓ : ℂ))).symm

theorem mellinInversePower_conj {r : ℝ} (hr : 0 < r)
    (σ t : ℝ) :
    starRingEnd ℂ
      ((r : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
        (r : ℂ) ^
          (-((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_ne_zero.symm
  have hpower :=
    (Complex.cpow_conj (r : ℂ)
      (-((σ : ℂ) + (t : ℂ) * Complex.I)) harg).symm
  simpa [map_neg, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I] using! hpower

theorem mellinInv_real_of_hermitian (σ : ℝ) (F : ℂ → ℂ)
    (hF : ∀ t : ℝ,
      starRingEnd ℂ (F ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        F ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))
    {r : ℝ} (hr : 0 < r) :
    (mellinInv σ F r).im = 0 := by
  let g : ℝ → ℂ := fun t =>
    (r : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
      F ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hsym (t : ℝ) :
      starRingEnd ℂ (g t) = g (-t) := by
    try dsimp [g]
    rw [map_mul, mellinInversePower_conj hr σ t, hF t]
  have hintegral :
      starRingEnd ℂ (∫ t : ℝ, g t) = ∫ t : ℝ, g t := by
    calc
      starRingEnd ℂ (∫ t : ℝ, g t) =
          ∫ t : ℝ, starRingEnd ℂ (g t) :=
            (integral_conj (f := g)).symm
      _ = ∫ t : ℝ, g (-t) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with t
            exact hsym t
      _ = ∫ t : ℝ, g t := by
            rw [integral_neg_eq_self]
  have hrewrite :
      mellinInv σ F r =
        (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, g t := by
    unfold mellinInv
    simp only [g, smul_eq_mul]
  apply Complex.conj_eq_iff_im.mp
  rw [hrewrite]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal,
    hintegral]

theorem plusSaddleMellinData_conj_vertical (ε ℓ t : ℝ) :
    starRingEnd ℂ
      (plusSaddleMellinData ε ℓ
        ((ℓ : ℂ) + (t : ℂ) * Complex.I)) =
      plusSaddleMellinData ε ℓ
        ((ℓ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
  have hleft :
      ((ℓ : ℂ) + (t : ℂ) * Complex.I) =
        ((ℓ : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) := by
    push_cast
    ring
  have hright :
      ((ℓ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        ((ℓ : ℂ) - Complex.I * (t : ℂ)) := by
    push_cast
    ring
  rw [hleft, plusSaddleMellinData_vertical,
    hright, plusSaddleMellinData_vertical]
  simpa using! plusSaddleSpectrum_conj ε ℓ (-t)

theorem minusSaddleMellinData_conj_vertical (ε ℓ t : ℝ) :
    starRingEnd ℂ
      (minusSaddleMellinData ε ℓ
        ((ℓ : ℂ) + (t : ℂ) * Complex.I)) =
      minusSaddleMellinData ε ℓ
        ((ℓ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
  have hleft :
      ((ℓ : ℂ) + (t : ℂ) * Complex.I) =
        ((ℓ : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) := by
    push_cast
    ring
  have hright :
      ((ℓ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        ((ℓ : ℂ) - Complex.I * (t : ℂ)) := by
    push_cast
    ring
  rw [hleft, minusSaddleMellinData_vertical,
    hright, minusSaddleMellinData_vertical]
  simpa using! minusSaddleSpectrum_conj ε ℓ (-t)

theorem plusSaddleProfile_real (ε ℓ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (plusSaddleProfile ε ℓ r).im = 0 := by
  by_cases hzero : r = 0
  · simp [plusSaddleProfile, hzero]
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
    simp only [plusSaddleProfile, if_neg hzero]
    exact mellinInv_real_of_hermitian ℓ
      (plusSaddleMellinData ε ℓ)
      (plusSaddleMellinData_conj_vertical ε ℓ) hpos

theorem minusSaddleProfile_real (ε ℓ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (minusSaddleProfile ε ℓ r).im = 0 := by
  by_cases hzero : r = 0
  · simp [minusSaddleProfile, hzero]
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
    simp only [minusSaddleProfile, if_neg hzero]
    exact mellinInv_real_of_hermitian ℓ
      (minusSaddleMellinData ε ℓ)
      (minusSaddleMellinData_conj_vertical ε ℓ) hpos

theorem plusSaddleFunction_real (ε : ℝ) (d : ℕ)
    (x : Euclidean d) :
    (plusSaddleFunction ε d x).im = 0 := by
  exact plusSaddleProfile_real ε ((d : ℝ) / 2) (norm_nonneg x)

theorem minusSaddleFunction_real (ε : ℝ) (d : ℕ)
    (x : Euclidean d) :
    (minusSaddleFunction ε d x).im = 0 := by
  exact minusSaddleProfile_real ε ((d : ℝ) / 2) (norm_nonneg x)

theorem mellinMultiplier_mul_saddleEnvelope_neg
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    mellinMultiplier ℓ t * saddleEnvelope ε ℓ (-t) =
      saddleEnvelope ε ℓ t := by
  have hgamma := mellinMultiplier_denominator_ne_zero hℓ t
  have harg : ((-t : ℝ) : ℂ) / (ℓ : ℂ) =
      -((t : ℂ) / (ℓ : ℂ)) := by
    push_cast
    ring
  have hgammaarg :
      (((ℓ : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) / 2) =
        (((ℓ : ℂ) + Complex.I * (t : ℂ)) / 2) := by
    push_cast
    ring
  have hphase :
      Complex.exp
          (Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ)) *
        Complex.exp
          (Complex.I * ((-t : ℝ) : ℂ) *
            (Real.log Real.pi : ℂ) / 2) =
        Complex.exp
          (Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold mellinMultiplier saddleEnvelope
  rw [harg, mellinShellPhase_neg, hgammaarg]
  calc
    _ = (Complex.exp
          (Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ)) *
        Complex.exp
          (Complex.I * ((-t : ℝ) : ℂ) *
            (Real.log Real.pi : ℂ) / 2)) *
        Complex.Gamma (((ℓ : ℂ) - Complex.I * (t : ℂ)) / 2) *
        Complex.exp ((ℓ : ℂ) *
          mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ))) := by
      field_simp [hgamma]
    _ = _ := by rw [hphase]

theorem mellinMultiplier_mul_minusSaddleSpectrum_neg
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    mellinMultiplier ℓ t * minusSaddleSpectrum ε ℓ (-t) =
      plusSaddleSpectrum ε ℓ t := by
  have harg : ((-t : ℝ) : ℂ) / (ℓ : ℂ) =
      -((t : ℂ) / (ℓ : ℂ)) := by
    push_cast
    ring
  unfold minusSaddleSpectrum plusSaddleSpectrum
  rw [harg, minusPolynomial_neg]
  rw [← mul_assoc, mellinMultiplier_mul_saddleEnvelope_neg hℓ t]

#print axioms mellinMultiplier_mul_minusSaddleSpectrum_neg

end

end CohnElkies

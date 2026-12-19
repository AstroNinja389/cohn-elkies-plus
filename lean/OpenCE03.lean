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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 13639–18917.
import OpenCE02C
import Mathlib.Analysis.SumIntegralComparisons

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform Interval RealInnerProductSpace Topology

def profileNegativePart (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  max (-φ v) 0

theorem profileNegativePart_integrable {φ : ℝ → ℝ}
    (hφ : Integrable φ) : Integrable (profileNegativePart φ) := by
  change Integrable ((-φ) ⊔ (0 : ℝ → ℝ))
  exact hφ.neg.sup (integrable_zero ℝ ℝ volume)

theorem abs_sub_eq_two_profileNegativePart (φ : ℝ → ℝ) (v : ℝ) :
    |φ v| - φ v = 2 * profileNegativePart φ v := by
  unfold profileNegativePart
  rcases le_total 0 (φ v) with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]
    ring

theorem integral_profileNegativePart_eq_half {φ : ℝ → ℝ}
    (hφ : Integrable φ)
    (hmean : (∫ v : ℝ, φ v) = 0)
    (hmass : (∫ v : ℝ, |φ v|) = 1) :
    (∫ v : ℝ, profileNegativePart φ v) = (1 / 2 : ℝ) := by
  have hsigned : (∫ v : ℝ, (|φ v| - φ v)) = 1 := by
    rw [integral_sub hφ.abs hφ, hmass, hmean]
    norm_num
  have htwice :
      (∫ v : ℝ, (|φ v| - φ v)) =
        2 * ∫ v : ℝ, profileNegativePart φ v := by
    calc
      (∫ v : ℝ, (|φ v| - φ v)) =
          ∫ v : ℝ, 2 * profileNegativePart φ v := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall
          (abs_sub_eq_two_profileNegativePart φ)
      _ = 2 * ∫ v : ℝ, profileNegativePart φ v := by
        rw [integral_const_mul]
  linarith

theorem profileNegativePart_setIntegral_Iic_eq_integral {φ : ℝ → ℝ}
    (hsign : ∀ v : ℝ, 0 ≤ v → 0 ≤ φ v) :
    (∫ v in Iic (0 : ℝ), profileNegativePart φ v) =
      ∫ v : ℝ, profileNegativePart φ v := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have hvpos : 0 < v := by simpa using! hv
  unfold profileNegativePart
  exact max_eq_right (by linarith [hsign v hvpos.le])

theorem normalizedProfile_negativeHalfline_mass_ge_half {φ : ℝ → ℝ}
    (hφ : Integrable φ)
    (hmean : (∫ v : ℝ, φ v) = 0)
    (hmass : (∫ v : ℝ, |φ v|) = 1)
    (hsign : ∀ v : ℝ, 0 ≤ v → 0 ≤ φ v) :
    (1 / 2 : ℝ) ≤ ∫ v in Iic (0 : ℝ), |φ v| := by
  have hneg := profileNegativePart_integrable hφ
  calc
    (1 / 2 : ℝ) = ∫ v : ℝ, profileNegativePart φ v :=
      (integral_profileNegativePart_eq_half hφ hmean hmass).symm
    _ = ∫ v in Iic (0 : ℝ), profileNegativePart φ v :=
      (profileNegativePart_setIntegral_Iic_eq_integral hsign).symm
    _ ≤ ∫ v in Iic (0 : ℝ), |φ v| := by
      refine setIntegral_mono_on hneg.integrableOn hφ.abs.integrableOn
        measurableSet_Iic ?_
      intro v _
      unfold profileNegativePart
      exact max_le (neg_le_abs _) (abs_nonneg _)

theorem normalizedProfile_negativeHalfline_le_of_exp_majorant
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    {a B : ℝ} (ha : 0 < a)
    (hbound : ∀ v : ℝ, v ≤ 0 → |φ v| ≤ B * Real.exp (a * v)) :
    (∫ v in Iic (0 : ℝ), |φ v|) ≤ B / a := by
  have hexp : IntegrableOn (fun v : ℝ => Real.exp (a * v))
      (Iic (0 : ℝ)) := integrableOn_exp_mul_Iic ha 0
  have hmajorant :
      IntegrableOn (fun v : ℝ => B * Real.exp (a * v))
        (Iic (0 : ℝ)) := hexp.const_mul B
  calc
    (∫ v in Iic (0 : ℝ), |φ v|) ≤
        ∫ v in Iic (0 : ℝ), B * Real.exp (a * v) := by
      exact setIntegral_mono_on hφ.abs.integrableOn hmajorant
        measurableSet_Iic (fun v hv => hbound v hv)
    _ = B / a := by
      rw [integral_const_mul, integral_exp_mul_Iic ha 0]
      simp [div_eq_mul_inv]

theorem norm_fourierInv_le_integral_norm (F : ℝ → ℂ) (v : ℝ) :
    ‖((𝓕⁻ F : ℝ → ℂ) v)‖ ≤ ∫ s : ℝ, ‖F s‖ := by
  exact VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar volume (-innerₗ ℝ) F v

theorem norm_scaled_fourierInv_le_integral_norm (Z : ℝ → ℂ) (v : ℝ) :
    ‖((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖ := by
  calc
    ‖((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v)‖ ≤
        ∫ ξ : ℝ, ‖Z (2 * Real.pi * ξ)‖ :=
      norm_fourierInv_le_integral_norm
        (fun ξ : ℝ => Z (2 * Real.pi * ξ)) v
    _ = (2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖ := by
      rw [Measure.integral_comp_mul_left
        (fun s : ℝ => ‖Z s‖) (2 * Real.pi)]
      change |(2 * Real.pi)⁻¹| * (∫ s : ℝ, ‖Z s‖) =
        (2 * Real.pi)⁻¹ * (∫ s : ℝ, ‖Z s‖)
      rw [abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))]

theorem negativeHalfline_le_of_fourierInversion
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    {a : ℝ} (ha : 0 < a) (Z : ℝ → ℂ)
    (hinversion : ∀ v : ℝ,
      (φ v : ℂ) = (Real.exp (a * v) : ℂ) *
        ((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v)) :
    (∫ v in Iic (0 : ℝ), |φ v|) ≤
      ((2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖) / a := by
  apply normalizedProfile_negativeHalfline_le_of_exp_majorant hφ ha
  intro v _
  calc
    |φ v| = ‖(φ v : ℂ)‖ := by simp
    _ = ‖(Real.exp (a * v) : ℂ) *
        ((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v)‖ := by
      rw [hinversion v]
    _ = Real.exp (a * v) *
        ‖((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v)‖ := by
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (a * v) *
        ((2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖) := by
      exact mul_le_mul_of_nonneg_left
        (norm_scaled_fourierInv_le_integral_norm Z v)
        (Real.exp_pos _).le
    _ = ((2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖) *
        Real.exp (a * v) := by ring

theorem no_normalizedProfile_of_fourierInversion_lt_half
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hmean : (∫ v : ℝ, φ v) = 0)
    (hmass : (∫ v : ℝ, |φ v|) = 1)
    (hsign : ∀ v : ℝ, 0 ≤ v → 0 ≤ φ v)
    {a : ℝ} (ha : 0 < a) (Z : ℝ → ℂ)
    (hinversion : ∀ v : ℝ,
      (φ v : ℂ) = (Real.exp (a * v) : ℂ) *
        ((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v))
    (hsmall : ((2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖) / a <
      (1 / 2 : ℝ)) : False := by
  have hlower := normalizedProfile_negativeHalfline_mass_ge_half
    hφ hmean hmass hsign
  have hupper := negativeHalfline_le_of_fourierInversion
    hφ ha Z hinversion
  linarith

theorem no_antiFourierWitness_of_fourierInversion_lt_half
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (w : AntiFourierWitness d R)
    {a : ℝ} (ha : 0 < a) (Z : ℝ → ℂ)
    (hinversion : ∀ v : ℝ,
      (normalizedRadialLogProfile hd w.function R v : ℂ) =
        (Real.exp (a * v) : ℂ) *
          ((𝓕⁻ (fun ξ : ℝ => Z (2 * Real.pi * ξ)) : ℝ → ℂ) v))
    (hsmall : ((2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖Z s‖) / a <
      (1 / 2 : ℝ)) : False := by
  obtain ⟨hintegrable, hmean, hmass, hsign⟩ :=
    antiFourierWitness_normalizedRadialLogProfile hd hR w
  exact no_normalizedProfile_of_fourierInversion_lt_half
    hintegrable hmean hmass hsign ha Z hinversion hsmall

theorem antiFourierWitness_normalizedMellinStrip_diffContOnCl
    {d : ℕ} (hd : 0 < d) {R : ℝ}
    (w : AntiFourierWitness d R) :
    DiffContOnCl ℂ
      (normalizedRadialMellinStrip hd w.function R)
      (Complex.im ⁻¹'
        Ioo (-((d : ℝ) / 2)) ((d : ℝ) / 2)) :=
  normalizedRadialMellinStrip_diffContOnCl
    hd w.function w.radial w.zero_value R

theorem antiFourierWitness_normalizedMellinStrip_top_norm_le_one
    {d : ℕ} (hd : 0 < d) {R : ℝ}
    (w : AntiFourierWitness d R) (y : ℝ) :
    ‖normalizedRadialMellinStrip hd w.function R
        ((y : ℂ) +
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ ≤ 1 :=
  normalizedRadialMellinStrip_top_norm_le_one
    hd w.function w.radial w.nonzero R y

theorem antiFourierWitness_normalizedMellinStrip_uniform_bound
    {d : ℕ} (hd : 0 < d) {R : ℝ}
    (w : AntiFourierWitness d R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ,
        -((d : ℝ) / 2) ≤ z.im →
        z.im ≤ (d : ℝ) / 2 →
          ‖normalizedRadialMellinStrip hd w.function R z‖ ≤ C :=
  normalizedRadialMellinStrip_uniform_bound
    hd w.function w.radial w.zero_value R

theorem antiFourierWitness_normalizedMellinStrip_shifted_integrable
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (w : AntiFourierWitness d R) {a : ℝ}
    (ha : a < (d : ℝ)) :
    Integrable (fun t : ℝ =>
      normalizedRadialMellinStrip hd w.function R
        ((t : ℂ) + Complex.I *
          ((((d : ℝ) / 2 - a : ℝ) : ℂ)))) :=
  normalizedRadialMellinStrip_shifted_integrable
    hd w.function w.real hR ha

theorem antiFourierWitness_normalizedMellinStrip_shifted_fourier_inversion
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (w : AntiFourierWitness d R) {a : ℝ}
    (ha : a < (d : ℝ)) (v : ℝ) :
    (normalizedRadialLogProfile hd w.function R v : ℂ) =
      (Real.exp (a * v) : ℂ) *
        ((𝓕⁻ (fun ξ : ℝ =>
          normalizedRadialMellinStrip hd w.function R
            (((2 * Real.pi * ξ : ℝ) : ℂ) +
              Complex.I *
                ((((d : ℝ) / 2 - a : ℝ) : ℂ)))) :
            ℝ → ℂ) v) :=
  normalizedRadialMellinStrip_shifted_fourier_inversion
    hd w.function w.radial w.real w.zero_value hR ha v

theorem no_antiFourierWitness_of_shiftedMellinL1_lt_half
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (w : AntiFourierWitness d R)
    {a : ℝ} (hapos : 0 < a) (haless : a < (d : ℝ))
    (hsmall :
      ((2 * Real.pi)⁻¹ *
        ∫ s : ℝ,
          ‖normalizedRadialMellinStrip hd w.function R
            ((s : ℂ) + Complex.I *
              ((((d : ℝ) / 2 - a : ℝ) : ℂ)))‖) / a <
        (1 / 2 : ℝ)) : False := by
  apply no_antiFourierWitness_of_fourierInversion_lt_half
    hd hR w hapos
    (fun s : ℝ => normalizedRadialMellinStrip hd w.function R
      ((s : ℂ) + Complex.I *
        ((((d : ℝ) / 2 - a : ℝ) : ℂ))))
  · intro v
    exact
      antiFourierWitness_normalizedMellinStrip_shifted_fourier_inversion
        hd hR w haless v
  · exact hsmall

theorem no_antiFourierWitness_of_interiorMellinL1_lt_half
    {d : ℕ} (hd : 0 < d) {R σ : ℝ} (hR : 0 < R)
    (hσbelow : -1 < σ) (hσabove : σ < 1)
    (w : AntiFourierWitness d R)
    (hsmall :
      ((2 * Real.pi)⁻¹ *
        ∫ s : ℝ,
          ‖normalizedRadialMellinStrip hd w.function R
            ((s : ℂ) + Complex.I *
              (((σ * ((d : ℝ) / 2) : ℝ) : ℂ)))‖) /
          ((1 - σ) * ((d : ℝ) / 2)) <
        (1 / 2 : ℝ)) : False := by
  have hℓ : 0 < (d : ℝ) / 2 :=
    half_pos (Nat.cast_pos.mpr hd)
  have ha : 0 < (1 - σ) * ((d : ℝ) / 2) :=
    mul_pos (sub_pos.mpr hσabove) hℓ
  have haless :
      (1 - σ) * ((d : ℝ) / 2) < (d : ℝ) := by
    nlinarith [mul_pos (by linarith : 0 < 1 + σ) hℓ]
  have hheight :
      (d : ℝ) / 2 - (1 - σ) * ((d : ℝ) / 2) =
        σ * ((d : ℝ) / 2) := by
    ring
  apply no_antiFourierWitness_of_shiftedMellinL1_lt_half
    hd hR w ha haless
  simpa [hheight] using! hsmall

def lowerGammaBoundaryLog (ℓ R y : ℝ) : ℝ :=
  ℓ * Real.log (Real.pi * R ^ 2) +
    Real.log ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ -
    Real.log ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * (y : ℂ) / 2)‖

theorem lowerGammaBoundaryLog_continuousOn
    {ℓ : ℝ} (hℓ : 0 < ℓ) (R : ℝ) {S : Set ℝ}
    (hS : ∀ y ∈ S, y ≠ 0) :
    ContinuousOn (lowerGammaBoundaryLog ℓ R) S := by
  have hnumPole (y : ℝ) (hy : y ∈ S) :
      ∀ m : ℕ,
        -Complex.I * (y : ℂ) / 2 ≠ -(m : ℂ) := by
    intro m hm
    have him := congrArg Complex.im hm
    norm_num at him
    exact hS y hy (by linarith)
  have hdenPole (y : ℝ) :
      ∀ m : ℕ,
        (ℓ : ℂ) + Complex.I * (y : ℂ) / 2 ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    norm_num at hre
    have hmnonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hnum :
      ContinuousOn
        (fun y : ℝ => Complex.Gamma (-Complex.I * (y : ℂ) / 2)) S := by
    intro y hy
    have harg :
        ContinuousAt (fun u : ℝ => -Complex.I * (u : ℂ) / 2) y := by
      fun_prop
    apply ContinuousAt.continuousWithinAt
    simpa [Function.comp_def] using!
      (Complex.continuousAt_Gamma
        (-Complex.I * (y : ℂ) / 2) (hnumPole y hy)).comp_of_eq
        harg (by rfl)
  have hden :
      ContinuousOn
        (fun y : ℝ =>
          Complex.Gamma ((ℓ : ℂ) + Complex.I * (y : ℂ) / 2)) S := by
    intro y hy
    have harg :
        ContinuousAt
          (fun u : ℝ => (ℓ : ℂ) + Complex.I * (u : ℂ) / 2) y := by
      fun_prop
    apply ContinuousAt.continuousWithinAt
    simpa [Function.comp_def] using!
      (Complex.continuousAt_Gamma
        ((ℓ : ℂ) + Complex.I * (y : ℂ) / 2) (hdenPole y)).comp_of_eq
        harg (by rfl)
  have hnumlog :
      ContinuousOn
        (fun y : ℝ =>
          Real.log ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖) S := by
    apply hnum.norm.log
    intro y hy
    exact norm_ne_zero_iff.mpr
      (Complex.Gamma_ne_zero (hnumPole y hy))
  have hdenlog :
      ContinuousOn
        (fun y : ℝ =>
          Real.log
            ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * (y : ℂ) / 2)‖) S := by
    apply hden.norm.log
    intro y hy
    exact norm_ne_zero_iff.mpr
      (Complex.Gamma_ne_zero (hdenPole y))
  change ContinuousOn
    (fun y : ℝ =>
      ℓ * Real.log (Real.pi * R ^ 2) +
        Real.log ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ -
        Real.log
          ‖Complex.Gamma ((ℓ : ℂ) + Complex.I * (y : ℂ) / 2)‖) S
  exact (continuousOn_const.add hnumlog).sub hdenlog

theorem lowerGammaBoundaryLog_measurable
    {ℓ : ℝ} (hℓ : 0 < ℓ) (R : ℝ) :
    Measurable (lowerGammaBoundaryLog ℓ R) := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
  apply lowerGammaBoundaryLog_continuousOn hℓ R
  intro y hy
  simpa using! hy

theorem antiFourierWitness_normalizedMellinStrip_bottom_norm_le_gamma
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (w : AntiFourierWitness d R) (y : ℝ) (hy : y ≠ 0) :
    ‖normalizedRadialMellinStrip hd w.function R
        ((y : ℂ) -
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ ≤
      Real.exp (lowerGammaBoundaryLog ((d : ℝ) / 2) R y) := by
  simpa [lowerGammaBoundaryLog] using!
    normalizedRadialMellinStrip_bottom_norm_le_gamma
      hd w.function w.radial w.zero_value
      w.anti_fourier w.nonzero R hR y hy

def lowerStripPoissonMajorant (ℓ R σ s : ℝ) : ℝ :=
  ∫ T : ℝ,
    stripPoissonKernel σ T *
      lowerGammaBoundaryLog ℓ R (s - ℓ * T)

theorem stripPoisson_integral_changeVariables
    {ℓ : ℝ} (hℓ : 0 < ℓ) (σ s : ℝ) (h : ℝ → ℝ) :
    (∫ y : ℝ,
      stripPoissonKernel σ ((s - y) / ℓ) / ℓ * h y) =
      ∫ T : ℝ, stripPoissonKernel σ T * h (s - ℓ * T) := by
  let G : ℝ → ℝ :=
    fun y => stripPoissonKernel σ ((s - y) / ℓ) / ℓ * h y
  have hscale :
      (∫ T : ℝ, G (s - ℓ * T)) =
        ℓ⁻¹ * ∫ y : ℝ, G y := by
    have hraw := Measure.integral_comp_mul_left
      (fun u : ℝ => G (s + u)) (-ℓ)
    rw [integral_add_left_eq_self G s] at hraw
    simpa [sub_eq_add_neg, neg_mul, inv_neg, abs_neg,
      abs_of_pos (inv_pos.mpr hℓ), smul_eq_mul] using! hraw
  have hrewrite :
      (∫ T : ℝ, G (s - ℓ * T)) =
        ℓ⁻¹ *
          ∫ T : ℝ, stripPoissonKernel σ T * h (s - ℓ * T) := by
    calc
      (∫ T : ℝ, G (s - ℓ * T)) =
          ∫ T : ℝ,
            ℓ⁻¹ *
              (stripPoissonKernel σ T * h (s - ℓ * T)) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall (fun T => ?_)
        have hargument : (s - (s - ℓ * T)) / ℓ = T := by
          field_simp [hℓ.ne']
          ring
        try dsimp [G]
        rw [hargument]
        ring
      _ = ℓ⁻¹ *
          ∫ T : ℝ, stripPoissonKernel σ T * h (s - ℓ * T) := by
        rw [integral_const_mul]
  change (∫ y : ℝ, G y) =
    ∫ T : ℝ, stripPoissonKernel σ T * h (s - ℓ * T)
  exact mul_left_cancel₀ (inv_ne_zero hℓ.ne')
    (hscale.symm.trans hrewrite)

theorem norm_integerGammaFactor (j : ℕ) (y : ℝ) :
    ‖(j : ℂ) + Complex.I * (y : ℂ) / 2‖ =
      Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp
  ring

theorem integerGammaFactor_ne_zero
    (j : ℕ) {y : ℝ} (hy : y ≠ 0) :
    (j : ℂ) + Complex.I * (y : ℂ) / 2 ≠ 0 := by
  intro hz
  have him := congrArg Complex.im hz
  norm_num at him
  exact hy (by linarith)

theorem gamma_imaginary_ne_zero {y : ℝ} (hy : y ≠ 0) :
    Complex.Gamma (Complex.I * (y : ℂ) / 2) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro j hj
  have him := congrArg Complex.im hj
  norm_num at him
  exact hy (by linarith)

theorem norm_gamma_neg_imaginary (y : ℝ) :
    ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ =
      ‖Complex.Gamma (Complex.I * (y : ℂ) / 2)‖ := by
  have harg :
      -Complex.I * (y : ℂ) / 2 =
        starRingEnd ℂ (Complex.I * (y : ℂ) / 2) := by
    simp only [map_div₀, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofNat]
  rw [harg, Complex.Gamma_conj, RCLike.norm_conj]

theorem lowerGammaBoundaryLog_integer
    (k : ℕ) (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog (k : ℝ) R y =
      (k : ℝ) * Real.log (Real.pi * R ^ 2) -
        ∑ j ∈ Finset.range k,
          Real.log (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2)) := by
  have hbase :
      ‖Complex.Gamma (Complex.I * (y : ℂ) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (gamma_imaginary_ne_zero hy)
  have hproduct :
      (∏ j ∈ Finset.range k,
        ((j : ℂ) + Complex.I * (y : ℂ) / 2)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr
      (fun j _ => integerGammaFactor_ne_zero j hy)
  have hproductnorm :
      ‖∏ j ∈ Finset.range k,
        ((j : ℂ) + Complex.I * (y : ℂ) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hproduct
  have hlogproduct :
      Real.log
        ‖∏ j ∈ Finset.range k,
          ((j : ℂ) + Complex.I * (y : ℂ) / 2)‖ =
        ∑ j ∈ Finset.range k,
          Real.log (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2)) := by
    rw [Complex.norm_prod]
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro j _
      rw [norm_integerGammaFactor]
    · intro j _
      exact norm_ne_zero_iff.mpr (integerGammaFactor_ne_zero j hy)
  have hcast : ((k : ℝ) : ℂ) = (k : ℂ) := by
    norm_cast
  unfold lowerGammaBoundaryLog
  rw [hcast, integer_gamma_product k hy, norm_mul,
    Real.log_mul hbase hproductnorm, norm_gamma_neg_imaginary,
    hlogproduct]
  ring

theorem lower_sqrtFactor_ge_abs_half (c y : ℝ) :
    |y| / 2 ≤ Real.sqrt (c ^ 2 + (y / 2) ^ 2) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  nlinarith [sq_nonneg c, sq_abs y]

theorem lowerGammaBoundaryLog_integer_log_tail
    (k : ℕ) {R y : ℝ} (hR : 0 < R) (hy : y ≠ 0) :
    lowerGammaBoundaryLog (k : ℝ) R y ≤
      (k : ℝ) * Real.log
        (2 * Real.pi * R ^ 2 / |y|) := by
  have hyhalf : 0 < |y| / 2 := by positivity
  have hsum :
      (k : ℝ) * Real.log (|y| / 2) ≤
        ∑ j ∈ Finset.range k,
          Real.log
            (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2)) := by
    calc
      (k : ℝ) * Real.log (|y| / 2) =
          ∑ j ∈ Finset.range k,
            Real.log (|y| / 2) := by simp
      _ ≤ ∑ j ∈ Finset.range k,
          Real.log
            (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.log_le_log hyhalf
          (lower_sqrtFactor_ge_abs_half (j : ℝ) y)
  have hlogratio :
      Real.log (Real.pi * R ^ 2) - Real.log (|y| / 2) =
        Real.log (2 * Real.pi * R ^ 2 / |y|) := by
    rw [← Real.log_div
      (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne'))
      hyhalf.ne']
    congr 1
    field_simp [abs_ne_zero.mpr hy]
  rw [lowerGammaBoundaryLog_integer k R hy]
  calc
    (k : ℝ) * Real.log (Real.pi * R ^ 2) -
        ∑ j ∈ Finset.range k,
          Real.log
            (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2)) ≤
      (k : ℝ) * Real.log (Real.pi * R ^ 2) -
        (k : ℝ) * Real.log (|y| / 2) := by
        linarith
    _ = (k : ℝ) *
        (Real.log (Real.pi * R ^ 2) -
          Real.log (|y| / 2)) := by
      ring
    _ = (k : ℝ) * Real.log
        (2 * Real.pi * R ^ 2 / |y|) := by
      rw [hlogratio]

theorem lower_abs_log_sqrtFactor_le
    {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    |Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2))| ≤
      c + y / 2 + |Real.log (y / 2)| := by
  have ht : 0 < y / 2 := by positivity
  have hinside : 0 < c ^ 2 + (y / 2) ^ 2 := by
    nlinarith [sq_nonneg c, sq_pos_of_pos ht]
  have hsqrt : 0 < Real.sqrt (c ^ 2 + (y / 2) ^ 2) :=
    Real.sqrt_pos.2 hinside
  have hlower :
      y / 2 ≤ Real.sqrt (c ^ 2 + (y / 2) ^ 2) := by
    apply (Real.le_sqrt ht.le hinside.le).2
    nlinarith [sq_nonneg c]
  have hupper :
      Real.sqrt (c ^ 2 + (y / 2) ^ 2) ≤ c + y / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [mul_nonneg hc ht.le]
  by_cases hlarge : 1 ≤ Real.sqrt (c ^ 2 + (y / 2) ^ 2)
  · rw [abs_of_nonneg (Real.log_nonneg hlarge)]
    have hlog := Real.log_le_sub_one_of_pos hsqrt
    have habs := abs_nonneg (Real.log (y / 2))
    linarith
  · rw [abs_of_nonpos
      (Real.log_nonpos hsqrt.le (le_of_not_ge hlarge))]
    have hlog := Real.log_le_log ht hlower
    have habs := neg_le_abs (Real.log (y / 2))
    have hnonneg : 0 ≤ c + y / 2 := by positivity
    linarith

theorem lower_exp_abs_log_div_two_integrableOn_Ioi
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun y : ℝ =>
        Real.exp ((-a) * y) * |Real.log (y / 2)|)
      (Ioi (0 : ℝ)) := by
  have hexponential :
      IntegrableOn (fun y : ℝ => Real.exp ((-a) * y))
        (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hmajorant :
      IntegrableOn
        (fun y : ℝ =>
          Real.exp ((-a) * y) * |Real.log y| +
            |Real.log (2 : ℝ)| * Real.exp ((-a) * y))
        (Ioi (0 : ℝ)) :=
    (strip_exp_abs_log_integrableOn_Ioi ha).add
      (hexponential.const_mul |Real.log (2 : ℝ)|)
  have hcontinuous :
      ContinuousOn
        (fun y : ℝ =>
          Real.exp ((-a) * y) * |Real.log (y / 2)|)
        (Ioi (0 : ℝ)) := by
    apply ContinuousOn.mul
    · fun_prop
    · apply ContinuousOn.abs
      apply ContinuousOn.log
      · fun_prop
      · intro y hy
        exact div_ne_zero (mem_Ioi.mp hy).ne' (by norm_num)
  apply hmajorant.mono'
    (hcontinuous.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hypos := mem_Ioi.mp hy
  have hlog :
      |Real.log (y / 2)| ≤ |Real.log y| + |Real.log (2 : ℝ)| := by
    rw [Real.log_div hypos.ne' (by norm_num)]
    exact abs_sub _ _
  change ‖Real.exp ((-a) * y) * |Real.log (y / 2)|‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_abs]
  calc
    Real.exp ((-a) * y) * |Real.log (y / 2)| ≤
        Real.exp ((-a) * y) *
          (|Real.log y| + |Real.log (2 : ℝ)|) :=
      mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
    _ = Real.exp ((-a) * y) * |Real.log y| +
        |Real.log (2 : ℝ)| * Real.exp ((-a) * y) := by
      ring

theorem lower_exp_log_sqrtFactor_integrableOn_Ioi
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn
      (fun y : ℝ => Real.exp ((-a) * y) *
        Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2)))
      (Ioi (0 : ℝ)) := by
  have hexponential :
      IntegrableOn (fun y : ℝ => Real.exp ((-a) * y))
        (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hlinear :
      IntegrableOn
        (fun y : ℝ => y * Real.exp ((-a) * y))
        (Ioi (0 : ℝ)) := by
    simpa [Real.rpow_one] using!
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := (1 : ℝ)) (s := (1 : ℝ)) (b := a)
        (by norm_num) (by norm_num) ha)
  have hmajorant :
      IntegrableOn
        (fun y : ℝ =>
          c * Real.exp ((-a) * y) +
            (1 / 2 : ℝ) * (y * Real.exp ((-a) * y)) +
            Real.exp ((-a) * y) * |Real.log (y / 2)|)
        (Ioi (0 : ℝ)) :=
    ((hexponential.const_mul c).add (hlinear.const_mul (1 / 2))).add
      (lower_exp_abs_log_div_two_integrableOn_Ioi ha)
  have hcontinuous :
      ContinuousOn
        (fun y : ℝ => Real.exp ((-a) * y) *
          Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2)))
        (Ioi (0 : ℝ)) := by
    apply ContinuousOn.mul
    · fun_prop
    · apply ContinuousOn.log
      · fun_prop
      · intro y hy
        apply (Real.sqrt_pos.2 ?_).ne'
        have ht : 0 < y / 2 := by
          exact half_pos (mem_Ioi.mp hy)
        nlinarith [sq_nonneg c, sq_pos_of_pos ht]
  apply hmajorant.mono'
    (hcontinuous.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hlog := lower_abs_log_sqrtFactor_le hc (mem_Ioi.mp hy)
  change ‖Real.exp ((-a) * y) *
      Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2))‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp ((-a) * y) *
        |Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2))| ≤
      Real.exp ((-a) * y) *
        (c + y / 2 + |Real.log (y / 2)|) :=
      mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
    _ = c * Real.exp ((-a) * y) +
          (1 / 2 : ℝ) * (y * Real.exp ((-a) * y)) +
          Real.exp ((-a) * y) * |Real.log (y / 2)| := by
      ring

theorem lower_exp_log_sqrtFactor_integrable
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    Integrable
      (fun y : ℝ => Real.exp ((-a) * |y|) *
        Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2))) := by
  have hright :
      IntegrableOn
        (fun y : ℝ => Real.exp ((-a) * |y|) *
          Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2)))
        (Ioi (0 : ℝ)) := by
    refine (lower_exp_log_sqrtFactor_integrableOn_Ioi ha hc).congr_fun ?_
      measurableSet_Ioi
    intro y hy
    try dsimp
    rw [abs_of_pos (mem_Ioi.mp hy)]
  have hreflected :
      IntegrableOn
        ((fun y : ℝ => Real.exp ((-a) * |y|) *
          Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2))) ∘
            (fun y : ℝ => -y))
        ((fun y : ℝ => -y) ⁻¹' Iio (0 : ℝ)) := by
    simpa [Function.comp_def, neg_preimage, neg_Iio,
      abs_neg, neg_div] using! hright
  have hleft :
      IntegrableOn
        (fun y : ℝ => Real.exp ((-a) * |y|) *
          Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2)))
        (Iio (0 : ℝ)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hreflected
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hleft, hright⟩

theorem lowerGammaBoundaryLog_integer_exp_integrable
    {a : ℝ} (ha : 0 < a) (k : ℕ) (R : ℝ) :
    Integrable (fun y : ℝ =>
      Real.exp ((-a) * |y|) *
        lowerGammaBoundaryLog (k : ℝ) R y) := by
  have hconstant :
      Integrable
        (fun y : ℝ =>
          ((k : ℝ) * Real.log (Real.pi * R ^ 2)) *
            Real.exp ((-a) * |y|)) :=
    (strip_exp_abs_integrable ha).const_mul
      ((k : ℝ) * Real.log (Real.pi * R ^ 2))
  have hsum :
      Integrable
        (fun y : ℝ =>
          ∑ j ∈ Finset.range k,
            Real.exp ((-a) * |y|) *
              Real.log
                (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2))) := by
    exact integrable_finsetSum (Finset.range k)
      (fun j _ => lower_exp_log_sqrtFactor_integrable ha
        (Nat.cast_nonneg j))
  have hmodel :
      Integrable
        (fun y : ℝ =>
          Real.exp ((-a) * |y|) *
            ((k : ℝ) * Real.log (Real.pi * R ^ 2) -
              ∑ j ∈ Finset.range k,
                Real.log
                  (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2)))) := by
    simpa only [mul_sub, Finset.mul_sum, mul_comm] using!
      hconstant.sub hsum
  refine hmodel.congr ?_
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with y hy
  rw [lowerGammaBoundaryLog_integer k R hy]

theorem lowerStripGammaOuter_integrable_of_exp_integrable
    {ℓ R : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    (hgamma : Integrable
      (fun y : ℝ =>
        Real.exp (-(Real.pi / (2 * ℓ)) * |y|) *
          lowerGammaBoundaryLog ℓ R y)) :
    Integrable
      (fun y : ℝ =>
        stripRegularizedHolomorphicPoissonKernel ℓ z y *
          (lowerGammaBoundaryLog ℓ R y : ℂ)) := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  have hsin :
      0 < Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  let a : ℝ := Real.pi / (2 * ℓ)
  let D : ℝ :=
    2 * ℓ * Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ))
  let Cpos : ℝ := Real.exp (a * z.re) / D
  let Cneg : ℝ := Real.exp (-a * z.re) / D
  have ha : 0 < a := by
    try dsimp [a]
    exact div_pos Real.pi_pos (mul_pos (by norm_num) hℓ)
  change Integrable
    (fun y : ℝ =>
      Real.exp ((-a) * |y|) * lowerGammaBoundaryLog ℓ R y)
    at hgamma
  have hgammaabs :
      Integrable
        (fun y : ℝ =>
          Real.exp ((-a) * |y|) * |lowerGammaBoundaryLog ℓ R y|) := by
    simpa [Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)] using! hgamma.norm
  have hposfactor (y : ℝ) :
      Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) / D =
        Cpos * Real.exp ((-a) * y) := by
    have hsplit :
        Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) =
          Real.exp (a * z.re) * Real.exp ((-a) * y) := by
      rw [← Real.exp_add]
      congr 1
      try dsimp [a]
      ring
    rw [hsplit]
    try dsimp [Cpos]
    ring
  have hnegfactor (y : ℝ) :
      Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) / D =
        Cneg * Real.exp (a * y) := by
    have hsplit :
        Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) =
          Real.exp (-a * z.re) * Real.exp (a * y) := by
      rw [← Real.exp_add]
      congr 1
      try dsimp [a]
      ring
    rw [hsplit]
    try dsimp [Cneg]
    ring
  have hgammaRight :
      ContinuousOn (lowerGammaBoundaryLog ℓ R) (Ioi (0 : ℝ)) :=
    lowerGammaBoundaryLog_continuousOn hℓ R
      (fun y hy => (mem_Ioi.mp hy).ne')
  have hcastRight :
      ContinuousOn
        (fun y : ℝ => (lowerGammaBoundaryLog ℓ R y : ℂ))
        (Ioi (0 : ℝ)) := by
    simpa [Function.comp_def] using!
      Complex.continuous_ofReal.comp_continuousOn hgammaRight
  have hcontinuousRight :
      ContinuousOn
        (fun y : ℝ =>
          stripRegularizedHolomorphicPoissonKernel ℓ z y *
            (lowerGammaBoundaryLog ℓ R y : ℂ))
        (Ioi (0 : ℝ)) :=
    (stripRegularizedHolomorphicPoissonKernel_continuousOn_Ioi
      hℓ hz).mul hcastRight
  have hrightmajorant :
      IntegrableOn
        (fun y : ℝ =>
          Cpos *
            (Real.exp ((-a) * |y|) *
              |lowerGammaBoundaryLog ℓ R y|))
        (Ioi (0 : ℝ)) :=
    hgammaabs.integrableOn.const_mul Cpos
  have hright :
      IntegrableOn
        (fun y : ℝ =>
          stripRegularizedHolomorphicPoissonKernel ℓ z y *
            (lowerGammaBoundaryLog ℓ R y : ℂ))
        (Ioi (0 : ℝ)) := by
    apply hrightmajorant.mono'
      (hcontinuousRight.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change
      ‖stripRegularizedHolomorphicPoissonKernel ℓ z y *
        (lowerGammaBoundaryLog ℓ R y : ℂ)‖ ≤
        Cpos *
          (Real.exp ((-a) * |y|) *
            |lowerGammaBoundaryLog ℓ R y|)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbound :=
      norm_stripRegularizedHolomorphicPoissonKernel_of_nonneg
        hℓ hz (mem_Ioi.mp hy).le
    change
      ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ ≤
        Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) / D
      at hbound
    calc
      ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ *
          |lowerGammaBoundaryLog ℓ R y| ≤
        (Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) / D) *
          |lowerGammaBoundaryLog ℓ R y| :=
        mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
      _ = Cpos *
          (Real.exp ((-a) * |y|) *
            |lowerGammaBoundaryLog ℓ R y|) := by
        rw [abs_of_pos (mem_Ioi.mp hy), hposfactor]
        ring
  have hgammaLeft :
      ContinuousOn (lowerGammaBoundaryLog ℓ R) (Iio (0 : ℝ)) :=
    lowerGammaBoundaryLog_continuousOn hℓ R
      (fun y hy => (mem_Iio.mp hy).ne)
  have hcastLeft :
      ContinuousOn
        (fun y : ℝ => (lowerGammaBoundaryLog ℓ R y : ℂ))
        (Iio (0 : ℝ)) := by
    simpa [Function.comp_def] using!
      Complex.continuous_ofReal.comp_continuousOn hgammaLeft
  have hcontinuousLeft :
      ContinuousOn
        (fun y : ℝ =>
          stripRegularizedHolomorphicPoissonKernel ℓ z y *
            (lowerGammaBoundaryLog ℓ R y : ℂ))
        (Iio (0 : ℝ)) :=
    (stripRegularizedHolomorphicPoissonKernel_continuousOn_Iio
      hℓ hz).mul hcastLeft
  have hleftmajorant :
      IntegrableOn
        (fun y : ℝ =>
          Cneg *
            (Real.exp ((-a) * |y|) *
              |lowerGammaBoundaryLog ℓ R y|))
        (Iio (0 : ℝ)) :=
    hgammaabs.integrableOn.const_mul Cneg
  have hleft :
      IntegrableOn
        (fun y : ℝ =>
          stripRegularizedHolomorphicPoissonKernel ℓ z y *
            (lowerGammaBoundaryLog ℓ R y : ℂ))
        (Iio (0 : ℝ)) := by
    apply hleftmajorant.mono'
      (hcontinuousLeft.aestronglyMeasurable measurableSet_Iio)
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    change
      ‖stripRegularizedHolomorphicPoissonKernel ℓ z y *
        (lowerGammaBoundaryLog ℓ R y : ℂ)‖ ≤
        Cneg *
          (Real.exp ((-a) * |y|) *
            |lowerGammaBoundaryLog ℓ R y|)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbound :=
      norm_stripRegularizedHolomorphicPoissonKernel_of_neg
        hℓ hz (mem_Iio.mp hy)
    change
      ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ ≤
        Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) / D
      at hbound
    calc
      ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ *
          |lowerGammaBoundaryLog ℓ R y| ≤
        (Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) / D) *
          |lowerGammaBoundaryLog ℓ R y| :=
        mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
      _ = Cneg *
          (Real.exp ((-a) * |y|) *
            |lowerGammaBoundaryLog ℓ R y|) := by
        rw [abs_of_neg (mem_Iio.mp hy), hnegfactor]
        simp [mul_neg, neg_mul]
        ring
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hleft, hright⟩

theorem norm_halfIntegerGammaFactor (j : ℕ) (y : ℝ) :
    ‖(j : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2‖ =
      Real.sqrt (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp
  ring

theorem norm_gamma_half_add_imaginary_sq (x : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * x) := by
  let z : ℂ := (1 / 2 : ℂ) + Complex.I * (x : ℂ)
  have harg : 1 - z = starRingEnd ℂ z := by
    try dsimp [z]
    simp only [map_add, map_div₀, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofNat, map_mul, map_one]
    ring
  have hsin :
      Complex.sin ((Real.pi : ℂ) * z) =
        (Real.cosh (Real.pi * x) : ℂ) := by
    have hinput :
        (Real.pi : ℂ) * z =
          (Real.pi / 2 : ℝ) + (Real.pi * x : ℝ) * Complex.I := by
      try dsimp [z]
      push_cast
      ring
    have hsinhalf :
        Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two]
      norm_num
    have hcoshalf :
        Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two]
      norm_num
    rw [hinput, Complex.sin_add_mul_I, hsinhalf, hcoshalf]
    simp only [one_mul, zero_mul, add_zero]
    exact (Complex.ofReal_cosh (Real.pi * x)).symm
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [harg, Complex.Gamma_conj, hsin] at href
  have hnorm :
      Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z) =
        (‖Complex.Gamma z‖ ^ 2 : ℝ) := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  rw [hnorm] at href
  have hre := congrArg Complex.re href
  change
    ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 =
      (((Real.pi : ℝ) : ℂ) /
        (Real.cosh (Real.pi * x) : ℂ)).re at hre
  simpa only [Complex.div_ofReal_re] using! hre

theorem norm_gamma_imaginary_sq {x : ℝ} (hx : x ≠ 0) :
    ‖Complex.Gamma (Complex.I * (x : ℂ))‖ ^ 2 =
      Real.pi / (x * Real.sinh (Real.pi * x)) := by
  let z : ℂ := Complex.I * (x : ℂ)
  have hz : -z ≠ 0 := by
    try dsimp [z]
    exact neg_ne_zero.mpr
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx))
  have hrec :
      Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
    convert! Complex.Gamma_add_one (-z) hz using 1; ring_nf
  have hconjarg : -z = starRingEnd ℂ z := by
    try dsimp [z]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hconj :
      Complex.Gamma (-z) =
        starRingEnd ℂ (Complex.Gamma z) := by
    rw [hconjarg, Complex.Gamma_conj]
  have hsin :
      Complex.sin ((Real.pi : ℂ) * z) =
        (Real.sinh (Real.pi * x) : ℂ) * Complex.I := by
    have hinput :
        (Real.pi : ℂ) * z =
          ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      try dsimp [z]
      push_cast
      ring
    rw [hinput, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsinh : Real.sinh (Real.pi * x) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hx)
  have hden : (Real.sinh (Real.pi * x) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hsinh) Complex.I_ne_zero
  have hprod :
      Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z) =
        (‖Complex.Gamma z‖ ^ 2 : ℝ) := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [hrec, hconj, hsin] at href
  have hidentity :
      ((‖Complex.Gamma z‖ ^ 2 *
        (x * Real.sinh (Real.pi * x)) : ℝ) : ℂ) =
          (Real.pi : ℂ) := by
    calc
      ((‖Complex.Gamma z‖ ^ 2 *
        (x * Real.sinh (Real.pi * x)) : ℝ) : ℂ) =
          (Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z)) *
            ((x * Real.sinh (Real.pi * x) : ℝ) : ℂ) := by
        rw [hprod]
        push_cast
        rfl
      _ =
          (Complex.Gamma z *
            (-z * starRingEnd ℂ (Complex.Gamma z))) *
              ((Real.sinh (Real.pi * x) : ℂ) * Complex.I) := by
        try dsimp [z]
        rw [Complex.ofReal_mul]
        ring_nf
        simp [Complex.I_sq]
      _ = ((Real.pi : ℂ) /
          ((Real.sinh (Real.pi * x) : ℂ) * Complex.I)) *
            ((Real.sinh (Real.pi * x) : ℂ) * Complex.I) := by
        rw [href]
      _ = (Real.pi : ℂ) := div_mul_cancel₀ _ hden
  have hmul :
      ‖Complex.Gamma z‖ ^ 2 *
        (x * Real.sinh (Real.pi * x)) = Real.pi := by
    exact_mod_cast hidentity
  exact (eq_div_iff (mul_ne_zero hx hsinh)).2 hmul

theorem halfIntegerGammaFactor_ne_zero (j : ℕ) (y : ℝ) :
    (j : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2 ≠ 0 := by
  intro hz
  have hre := congrArg Complex.re hz
  norm_num at hre
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

theorem lowerGammaBoundaryLog_halfInteger_factorized
    (k : ℕ) (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R y =
      ((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2) -
        ∑ j ∈ Finset.range k,
          Real.log (Real.sqrt
            (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) +
        (Real.log ‖Complex.Gamma (Complex.I * (y : ℂ) / 2)‖ -
          Real.log
            ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2)‖) := by
  have himaginary :
      ‖Complex.Gamma (Complex.I * (y : ℂ) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (gamma_imaginary_ne_zero hy)
  have hreflection :
      ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ =
        ‖Complex.Gamma (Complex.I * (y : ℂ) / 2)‖ := by
    apply (div_eq_one_iff_eq himaginary).mp
    rw [norm_gamma_neg_imaginary, div_self himaginary]
  have hbase :
      Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    norm_num
  have hbasenorm :
      ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hbase
  have hproduct :
      (∏ j ∈ Finset.range k,
        ((j : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr
      (fun j _ => halfIntegerGammaFactor_ne_zero j y)
  have hproductnorm :
      ‖∏ j ∈ Finset.range k,
        ((j : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hproduct
  have hlogproduct :
      Real.log
        ‖∏ j ∈ Finset.range k,
          ((j : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2)‖ =
        ∑ j ∈ Finset.range k,
          Real.log (Real.sqrt
            (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) := by
    rw [Complex.norm_prod]
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro j _
      rw [norm_halfIntegerGammaFactor]
    · intro j _
      exact norm_ne_zero_iff.mpr (halfIntegerGammaFactor_ne_zero j y)
  have hcast :
      (((k : ℝ) + 1 / 2 : ℝ) : ℂ) =
        (k : ℂ) + (1 / 2 : ℂ) := by
    push_cast
    rfl
  unfold lowerGammaBoundaryLog
  rw [hcast, half_integer_gamma_product k y, norm_mul,
    Real.log_mul hbasenorm hproductnorm,
    hreflection, hlogproduct]
  ring

def lowerCoth (x : ℝ) : ℝ :=
  Real.cosh x / Real.sinh x

theorem lowerCoth_pos {x : ℝ} (hx : 0 < x) :
    0 < lowerCoth x := by
  unfold lowerCoth
  exact div_pos (Real.cosh_pos x) (Real.sinh_pos_iff.mpr hx)

theorem lowerCoth_one_le {x : ℝ} (hx : 0 < x) :
    1 ≤ lowerCoth x := by
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  unfold lowerCoth
  apply (le_div_iff₀ hsinh).2
  rw [one_mul, Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

theorem lowerCoth_log_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.log (lowerCoth x) :=
  Real.log_nonneg (lowerCoth_one_le hx)

theorem lowerCoth_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt lowerCoth
      (-(Real.sinh x)⁻¹ ^ 2) x := by
  have hsinh : Real.sinh x ≠ 0 :=
    (Real.sinh_pos_iff.mpr hx).ne'
  have hderiv :=
    (Real.hasDerivAt_cosh x).div
      (Real.hasDerivAt_sinh x) hsinh
  unfold lowerCoth
  convert! hderiv using 1
  rw [div_eq_mul_inv]
  have hidentity := Real.cosh_sq_sub_sinh_sq x
  field_simp [hsinh]
  nlinarith

theorem lowerCoth_antitoneOn :
    AntitoneOn lowerCoth (Ioi (0 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    exact (lowerCoth_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa using! hx
    exact (lowerCoth_hasDerivAt hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa using! hx
    rw [(lowerCoth_hasDerivAt hx').deriv]
    exact neg_nonpos.mpr (sq_nonneg _)

theorem lowerCoth_log_antitoneOn :
    AntitoneOn (fun x : ℝ => Real.log (lowerCoth x))
      (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  exact Real.log_le_log (lowerCoth_pos hy)
    (lowerCoth_antitoneOn hx hy hxy)

theorem lower_cosh_le_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.exp x := by
  have hnegative : Real.exp (-x) ≤ Real.exp x :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.cosh_eq]
  linarith

theorem lower_sinh_le_exp (x : ℝ) :
    Real.sinh x ≤ Real.exp x := by
  have hpositive := Real.exp_pos (-x)
  have hpositive' := Real.exp_pos x
  rw [Real.sinh_eq]
  linarith

theorem lower_abs_log_cosh_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (Real.cosh x)| ≤ x := by
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x))]
  have hlog := Real.log_le_log
    (Real.cosh_pos x) (lower_cosh_le_exp hx)
  simpa using! hlog

theorem lower_abs_log_sinh_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.sinh x)| ≤ x + |Real.log x| := by
  have hlower : x ≤ Real.sinh x :=
    Real.self_le_sinh_iff.mpr hx.le
  have hsinh : 0 < Real.sinh x := hx.trans_le hlower
  by_cases hlarge : 1 ≤ Real.sinh x
  · rw [abs_of_nonneg (Real.log_nonneg hlarge)]
    have hlog := Real.log_le_log hsinh
      (lower_sinh_le_exp x)
    have habs := abs_nonneg (Real.log x)
    rw [Real.log_exp] at hlog
    linarith
  · rw [abs_of_nonpos
      (Real.log_nonpos hsinh.le (le_of_not_ge hlarge))]
    have hlog := Real.log_le_log hx hlower
    have habs := neg_le_abs (Real.log x)
    linarith

theorem lower_abs_log_coth_div_le {x : ℝ} (hx : 0 < x) :
    |Real.log (lowerCoth (Real.pi * x) / x)| ≤
      2 * (Real.pi * x) +
        |Real.log Real.pi| + 2 * |Real.log x| := by
  have ht : 0 < Real.pi * x := mul_pos Real.pi_pos hx
  have hsinh : Real.sinh (Real.pi * x) ≠ 0 :=
    Real.sinh_ne_zero.mpr ht.ne'
  have hcosh : Real.cosh (Real.pi * x) ≠ 0 :=
    (Real.cosh_pos _).ne'
  have hlogpi :
      |Real.log (Real.pi * x)| ≤
        |Real.log Real.pi| + |Real.log x| := by
    rw [Real.log_mul Real.pi_ne_zero hx.ne']
    simpa [sub_neg_eq_add] using!
      (abs_sub (Real.log Real.pi) (-(Real.log x)))
  have hcoshbound := lower_abs_log_cosh_le ht.le
  have hsinhbound := lower_abs_log_sinh_le ht
  unfold lowerCoth
  rw [Real.log_div (div_ne_zero hcosh hsinh) hx.ne',
    Real.log_div hcosh hsinh]
  calc
    |(Real.log (Real.cosh (Real.pi * x)) -
        Real.log (Real.sinh (Real.pi * x))) - Real.log x| ≤
      (|Real.log (Real.cosh (Real.pi * x))| +
        |Real.log (Real.sinh (Real.pi * x))|) +
          |Real.log x| := by
      have hfirst :=
        abs_sub
          (Real.log (Real.cosh (Real.pi * x)))
          (Real.log (Real.sinh (Real.pi * x)))
      have hsecond :=
        abs_sub
          (Real.log (Real.cosh (Real.pi * x)) -
            Real.log (Real.sinh (Real.pi * x)))
          (Real.log x)
      linarith
    _ ≤ 2 * (Real.pi * x) +
        |Real.log Real.pi| + 2 * |Real.log x| := by
      linarith

theorem lowerCoth_sub_one_eq
    {x : ℝ} (hx : 0 < x) :
    lowerCoth x - 1 = Real.exp (-x) / Real.sinh x := by
  have hsinh : Real.sinh x ≠ 0 :=
    (Real.sinh_pos_iff.mpr hx).ne'
  unfold lowerCoth
  field_simp [hsinh]
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

theorem lower_sinh_ge_exp_quarter
    {x : ℝ} (hx : 1 ≤ x) :
    Real.exp x / 4 ≤ Real.sinh x := by
  have hbig : 2 ≤ Real.exp x := by
    nlinarith [Real.add_one_le_exp x]
  have hsmall : Real.exp (-x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith

theorem lowerCoth_log_le_four_exp_neg_two
    {x : ℝ} (hx : 1 ≤ x) :
    Real.log (lowerCoth x) ≤
      4 * Real.exp (-2 * x) := by
  have hxpos : 0 < x := by linarith
  have hsinh : 0 < Real.sinh x :=
    Real.sinh_pos_iff.mpr hxpos
  calc
    Real.log (lowerCoth x) ≤ lowerCoth x - 1 :=
      Real.log_le_sub_one_of_pos (lowerCoth_pos hxpos)
    _ = Real.exp (-x) / Real.sinh x :=
      lowerCoth_sub_one_eq hxpos
    _ ≤ Real.exp (-x) / (Real.exp x / 4) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (by positivity) (lower_sinh_ge_exp_quarter hx)
    _ = 4 * Real.exp (-2 * x) := by
      rw [show -2 * x = -x - x by ring,
        Real.exp_sub]
      field_simp [Real.exp_ne_zero x]

theorem lowerCoth_log_small_abs_bound
    {y : ℝ} (hy : y ≠ 0) (hsmall : |y| ≤ 1) :
    Real.log (lowerCoth (Real.pi * |y| / 2)) ≤
      Real.pi + |Real.log Real.pi| +
        3 * (|Real.log (|y|)| + |Real.log (2 : ℝ)|) := by
  have hu : 0 < |y| / 2 := by positivity
  have hpiu : 0 < Real.pi * (|y| / 2) :=
    mul_pos Real.pi_pos hu
  have hcoth : 0 < lowerCoth (Real.pi * (|y| / 2)) :=
    lowerCoth_pos hpiu
  have hloghalf :
      |Real.log (|y| / 2)| ≤
        |Real.log (|y|)| + |Real.log (2 : ℝ)| := by
    rw [Real.log_div (abs_ne_zero.mpr hy) (by norm_num)]
    exact abs_sub _ _
  have hbase := lower_abs_log_coth_div_le hu
  have hdecomp :
      Real.log (lowerCoth (Real.pi * (|y| / 2))) =
        Real.log
          (lowerCoth (Real.pi * (|y| / 2)) / (|y| / 2)) +
            Real.log (|y| / 2) := by
    rw [Real.log_div hcoth.ne' hu.ne']
    ring
  rw [show Real.pi * |y| / 2 =
    Real.pi * (|y| / 2) by ring]
  rw [hdecomp]
  have hlogdiv := le_abs_self
    (Real.log (lowerCoth (Real.pi * (|y| / 2)) / (|y| / 2)))
  have hlogu := le_abs_self (Real.log (|y| / 2))
  have hpibound : 2 * (Real.pi * (|y| / 2)) ≤ Real.pi := by
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsmall)]
  linarith

theorem lowerCoth_log_abs_integrable :
    Integrable (fun y : ℝ =>
      Real.log (lowerCoth (Real.pi * |y| / 2))) := by
  let A : ℝ :=
    Real.pi + |Real.log Real.pi| + 3 * |Real.log (2 : ℝ)|
  have hA : 0 ≤ A := by
    try dsimp [A]
    positivity
  have hbase := strip_exp_abs_integrable
    (by norm_num : 0 < (1 : ℝ))
  have hlog := strip_exp_abs_log_abs_integrable
    (by norm_num : 0 < (1 : ℝ))
  have hnear : Integrable (fun y : ℝ =>
      A * Real.exp ((-1 : ℝ) * |y|) +
        3 * (Real.exp ((-1 : ℝ) * |y|) *
          |Real.log (|y|)|)) :=
    (hbase.const_mul A).add (hlog.const_mul 3)
  have hfar : Integrable (fun y : ℝ =>
      4 * Real.exp ((-Real.pi) * |y|)) :=
    (strip_exp_abs_integrable Real.pi_pos).const_mul 4
  have hmajor : Integrable (fun y : ℝ =>
      Real.exp 1 *
        (A * Real.exp ((-1 : ℝ) * |y|) +
          3 * (Real.exp ((-1 : ℝ) * |y|) *
            |Real.log (|y|)|)) +
        4 * Real.exp ((-Real.pi) * |y|)) :=
    (hnear.const_mul (Real.exp 1)).add hfar
  apply hmajor.mono'
  · have harg : Measurable (fun y : ℝ => Real.pi * |y| / 2) := by
      fun_prop
    have hcoth : Measurable (fun y : ℝ =>
        lowerCoth (Real.pi * |y| / 2)) := by
      unfold lowerCoth
      exact
        (Real.continuous_cosh.measurable.comp harg).div
          (Real.continuous_sinh.measurable.comp harg)
    exact hcoth.log.aestronglyMeasurable
  · filter_upwards [] with y
    by_cases hy : y = 0
    · subst y
      simp [lowerCoth, A]
      positivity
    · have hlognonneg :
          0 ≤ Real.log (lowerCoth (Real.pi * |y| / 2)) :=
        lowerCoth_log_nonneg (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg hlognonneg]
      have hfar_nonneg : 0 ≤
          4 * Real.exp ((-Real.pi) * |y|) := by positivity
      have hnear_nonneg : 0 ≤
          Real.exp 1 *
            (A * Real.exp ((-1 : ℝ) * |y|) +
              3 * (Real.exp ((-1 : ℝ) * |y|) *
                |Real.log (|y|)|)) := by positivity
      by_cases hsmall : |y| ≤ 1
      · have hsmallbound :=
          lowerCoth_log_small_abs_bound hy hsmall
        have hfactor :
            1 ≤ Real.exp 1 * Real.exp ((-1 : ℝ) * |y|) := by
          rw [← Real.exp_add]
          exact (Real.one_le_exp_iff).2 (by linarith)
        have hpolynonneg : 0 ≤ A + 3 * |Real.log (|y|)| := by
          positivity
        have hproduct :
            A + 3 * |Real.log (|y|)| ≤
              (Real.exp 1 * Real.exp ((-1 : ℝ) * |y|)) *
                (A + 3 * |Real.log (|y|)|) := by
          nlinarith [mul_nonneg
            (sub_nonneg.mpr hfactor) hpolynonneg]
        have hrewrite :
            (Real.exp 1 * Real.exp ((-1 : ℝ) * |y|)) *
                (A + 3 * |Real.log (|y|)|) =
              Real.exp 1 *
                (A * Real.exp ((-1 : ℝ) * |y|) +
                  3 * (Real.exp ((-1 : ℝ) * |y|) *
                    |Real.log (|y|)|)) := by
          ring
        try dsimp [A] at hsmallbound ⊢
        try dsimp [A] at hproduct hrewrite
        linarith
      · have hylarge : 1 < |y| := lt_of_not_ge hsmall
        have harg : 1 ≤ Real.pi * |y| / 2 := by
          nlinarith [Real.pi_gt_three,
            mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 2)
              (sub_nonneg.mpr hylarge.le)]
        have hbound := lowerCoth_log_le_four_exp_neg_two harg
        have hexp :
            Real.exp (-2 * (Real.pi * |y| / 2)) =
              Real.exp ((-Real.pi) * |y|) := by
          congr 1
          ring
        rw [hexp] at hbound
        linarith

theorem lower_exp_log_coth_div_integrableOn_Ioi
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun y : ℝ =>
        Real.exp ((-a) * y) *
          Real.log (lowerCoth (Real.pi * y / 2) / (y / 2)))
      (Ioi (0 : ℝ)) := by
  have hexponential :
      IntegrableOn (fun y : ℝ => Real.exp ((-a) * y))
        (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hlinear :
      IntegrableOn
        (fun y : ℝ => y * Real.exp ((-a) * y))
        (Ioi (0 : ℝ)) := by
    simpa [Real.rpow_one] using!
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := (1 : ℝ)) (s := (1 : ℝ)) (b := a)
        (by norm_num) (by norm_num) ha)
  have hmajorant :
      IntegrableOn
        (fun y : ℝ =>
          Real.pi * (y * Real.exp ((-a) * y)) +
            |Real.log Real.pi| * Real.exp ((-a) * y) +
            2 * (Real.exp ((-a) * y) * |Real.log (y / 2)|))
        (Ioi (0 : ℝ)) :=
    ((hlinear.const_mul Real.pi).add
      (hexponential.const_mul |Real.log Real.pi|)).add
        ((lower_exp_abs_log_div_two_integrableOn_Ioi ha).const_mul 2)
  have hargument :
      ContinuousOn
        (fun y : ℝ =>
          lowerCoth (Real.pi * y / 2) / (y / 2))
        (Ioi (0 : ℝ)) := by
    unfold lowerCoth
    apply ContinuousOn.div
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro y hy
        apply Real.sinh_ne_zero.mpr
        have hypos := mem_Ioi.mp hy
        positivity
    · change ContinuousOn (fun y : ℝ => y/2) _
      fun_prop
    · intro y hy
      change y/2 ≠ 0
      have hypos := mem_Ioi.mp hy
      positivity
  have hargument_nonzero :
      ∀ y ∈ Ioi (0 : ℝ),
        lowerCoth (Real.pi * y / 2) / (y / 2) ≠ 0 := by
    intro y hy
    have hypos := mem_Ioi.mp hy
    unfold lowerCoth
    apply div_ne_zero
    · apply div_ne_zero
      · exact (Real.cosh_pos _).ne'
      · apply Real.sinh_ne_zero.mpr
        positivity
    · positivity
  have hcontinuous :
      ContinuousOn
        (fun y : ℝ =>
          Real.exp ((-a) * y) *
            Real.log (lowerCoth (Real.pi * y / 2) / (y / 2)))
        (Ioi (0 : ℝ)) := by
    apply ContinuousOn.mul
    · fun_prop
    · exact hargument.log hargument_nonzero
  apply hmajorant.mono'
    (hcontinuous.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hypos := mem_Ioi.mp hy
  have hlog :
      |Real.log (lowerCoth (Real.pi * y / 2) / (y / 2))| ≤
        Real.pi * y + |Real.log Real.pi| +
          2 * |Real.log (y / 2)| := by
    convert! lower_abs_log_coth_div_le (half_pos hypos) using 1 <;>
      ring_nf
  change
    ‖Real.exp ((-a) * y) *
      Real.log (lowerCoth (Real.pi * y / 2) / (y / 2))‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp ((-a) * y) *
        |Real.log (lowerCoth (Real.pi * y / 2) / (y / 2))| ≤
      Real.exp ((-a) * y) *
        (Real.pi * y + |Real.log Real.pi| +
          2 * |Real.log (y / 2)|) :=
      mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
    _ = Real.pi * (y * Real.exp ((-a) * y)) +
          |Real.log Real.pi| * Real.exp ((-a) * y) +
          2 * (Real.exp ((-a) * y) * |Real.log (y / 2)|) := by
      ring

theorem lower_exp_log_coth_div_integrable
    {a : ℝ} (ha : 0 < a) :
    Integrable
      (fun y : ℝ =>
        Real.exp ((-a) * |y|) *
          Real.log
            (lowerCoth (Real.pi * |y| / 2) / (|y| / 2))) := by
  have hright :
      IntegrableOn
        (fun y : ℝ =>
          Real.exp ((-a) * |y|) *
            Real.log
              (lowerCoth (Real.pi * |y| / 2) / (|y| / 2)))
        (Ioi (0 : ℝ)) := by
    refine (lower_exp_log_coth_div_integrableOn_Ioi ha).congr_fun
      ?_ measurableSet_Ioi
    intro y hy
    try dsimp
    rw [abs_of_pos (mem_Ioi.mp hy)]
  have hreflected :
      IntegrableOn
        ((fun y : ℝ =>
          Real.exp ((-a) * |y|) *
            Real.log
              (lowerCoth (Real.pi * |y| / 2) / (|y| / 2))) ∘
          (fun y : ℝ => -y))
        ((fun y : ℝ => -y) ⁻¹' Iio (0 : ℝ)) := by
    simpa [Function.comp_def, neg_preimage, neg_Iio,
      abs_neg] using! hright
  have hleft :
      IntegrableOn
        (fun y : ℝ =>
          Real.exp ((-a) * |y|) *
            Real.log
              (lowerCoth (Real.pi * |y| / 2) / (|y| / 2)))
        (Iio (0 : ℝ)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hreflected
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hleft, hright⟩

theorem gamma_log_coth_ratio {x : ℝ} (hx : x ≠ 0) :
    Real.log ‖Complex.Gamma (Complex.I * (x : ℂ))‖ -
        Real.log
          ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (x : ℂ))‖ =
      (1 / 2 : ℝ) *
        Real.log (lowerCoth (Real.pi * |x|) / |x|) := by
  have hsinh : Real.sinh (Real.pi * x) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hx)
  have hden : x * Real.sinh (Real.pi * x) ≠ 0 :=
    mul_ne_zero hx hsinh
  have hcosh : Real.cosh (Real.pi * x) ≠ 0 :=
    (Real.cosh_pos _).ne'
  have himaginary :
      2 * Real.log ‖Complex.Gamma (Complex.I * (x : ℂ))‖ =
        Real.log Real.pi -
          Real.log (x * Real.sinh (Real.pi * x)) := by
    calc
      2 * Real.log ‖Complex.Gamma (Complex.I * (x : ℂ))‖ =
          Real.log (‖Complex.Gamma (Complex.I * (x : ℂ))‖ ^ 2) := by
        rw [Real.log_pow]
        norm_num
      _ = Real.log (Real.pi / (x * Real.sinh (Real.pi * x))) := by
        rw [norm_gamma_imaginary_sq hx]
      _ = Real.log Real.pi -
          Real.log (x * Real.sinh (Real.pi * x)) :=
        Real.log_div Real.pi_ne_zero hden
  have hhalf :
      2 * Real.log
          ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (x : ℂ))‖ =
        Real.log Real.pi - Real.log (Real.cosh (Real.pi * x)) := by
    calc
      2 * Real.log
          ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (x : ℂ))‖ =
          Real.log
            (‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (x : ℂ))‖ ^ 2) := by
        rw [Real.log_pow]
        norm_num
      _ = Real.log (Real.pi / Real.cosh (Real.pi * x)) := by
        rw [norm_gamma_half_add_imaginary_sq]
      _ = Real.log Real.pi - Real.log (Real.cosh (Real.pi * x)) :=
        Real.log_div Real.pi_ne_zero hcosh
  have hcoth :
      lowerCoth (Real.pi * |x|) / |x| =
        Real.cosh (Real.pi * x) /
          (x * Real.sinh (Real.pi * x)) := by
    rcases lt_or_gt_of_ne hx with hnegative | hpositive
    · rw [abs_of_neg hnegative]
      unfold lowerCoth
      have harg : Real.pi * -x = -(Real.pi * x) := by ring
      rw [harg, Real.cosh_neg, Real.sinh_neg]
      field_simp [hx, hsinh]
    · rw [abs_of_pos hpositive]
      unfold lowerCoth
      field_simp [hx, hsinh]
  have hlogcoth :
      Real.log (Real.cosh (Real.pi * x)) -
          Real.log (x * Real.sinh (Real.pi * x)) =
        Real.log (lowerCoth (Real.pi * |x|) / |x|) := by
    rw [hcoth, Real.log_div hcosh hden]
  calc
    Real.log ‖Complex.Gamma (Complex.I * (x : ℂ))‖ -
        Real.log
          ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (x : ℂ))‖ =
      (1 / 2 : ℝ) *
        ((Real.log Real.pi -
            Real.log (x * Real.sinh (Real.pi * x))) -
          (Real.log Real.pi - Real.log (Real.cosh (Real.pi * x)))) := by
        linarith
    _ = (1 / 2 : ℝ) *
          (Real.log (Real.cosh (Real.pi * x)) -
            Real.log (x * Real.sinh (Real.pi * x))) := by
        ring
    _ = (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |x|) / |x|) := by
        rw [hlogcoth]

theorem lowerGammaBoundaryLog_halfInteger
    (k : ℕ) (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R y =
      ((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2) -
        ∑ j ∈ Finset.range k,
          Real.log (Real.sqrt
            (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) +
        (1 / 2 : ℝ) *
          Real.log
            (lowerCoth (Real.pi * |y| / 2) / (|y| / 2)) := by
  calc
    lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R y =
      ((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2) -
        ∑ j ∈ Finset.range k,
          Real.log (Real.sqrt
            (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) +
        (Real.log ‖Complex.Gamma (Complex.I * (y : ℂ) / 2)‖ -
          Real.log
            ‖Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2)‖) :=
      lowerGammaBoundaryLog_halfInteger_factorized k R hy
    _ = ((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2) -
        ∑ j ∈ Finset.range k,
          Real.log (Real.sqrt
            (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) +
        (1 / 2 : ℝ) *
          Real.log
            (lowerCoth (Real.pi * |y| / 2) / (|y| / 2)) := by
      congr 1
      simpa [abs_div, mul_div_assoc] using!
        (gamma_log_coth_ratio
          (x := y / 2) (div_ne_zero hy (by norm_num)))

theorem lowerGammaBoundaryLog_halfInteger_log_tail
    (k : ℕ) {R y : ℝ} (hR : 0 < R) (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R y ≤
      ((k : ℝ) + 1 / 2) * Real.log
        (2 * Real.pi * R ^ 2 / |y|) +
      (1 / 2 : ℝ) *
        Real.log (lowerCoth (Real.pi * |y| / 2)) := by
  have hyhalf : 0 < |y| / 2 := by positivity
  have hsum :
      (k : ℝ) * Real.log (|y| / 2) ≤
        ∑ j ∈ Finset.range k,
          Real.log
            (Real.sqrt
              (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) := by
    calc
      (k : ℝ) * Real.log (|y| / 2) =
          ∑ j ∈ Finset.range k,
            Real.log (|y| / 2) := by simp
      _ ≤ ∑ j ∈ Finset.range k,
          Real.log
            (Real.sqrt
              (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.log_le_log hyhalf
          (lower_sqrtFactor_ge_abs_half
            ((j : ℝ) + 1 / 2) y)
  have hlogratio :
      Real.log (Real.pi * R ^ 2) - Real.log (|y| / 2) =
        Real.log (2 * Real.pi * R ^ 2 / |y|) := by
    rw [← Real.log_div
      (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne'))
      hyhalf.ne']
    congr 1
    field_simp [abs_ne_zero.mpr hy]
  have hcoth : 0 < lowerCoth (Real.pi * |y| / 2) := by
    apply lowerCoth_pos
    positivity
  have hlogcoth :
      Real.log
        (lowerCoth (Real.pi * |y| / 2) / (|y| / 2)) =
      Real.log (lowerCoth (Real.pi * |y| / 2)) -
        Real.log (|y| / 2) :=
    Real.log_div hcoth.ne' hyhalf.ne'
  rw [lowerGammaBoundaryLog_halfInteger k R hy, hlogcoth]
  calc
    ((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2) -
        ∑ j ∈ Finset.range k,
          Real.log
            (Real.sqrt
              (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) +
        (1 / 2 : ℝ) *
          (Real.log (lowerCoth (Real.pi * |y| / 2)) -
            Real.log (|y| / 2)) ≤
      ((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2) -
        (k : ℝ) * Real.log (|y| / 2) +
        (1 / 2 : ℝ) *
          (Real.log (lowerCoth (Real.pi * |y| / 2)) -
            Real.log (|y| / 2)) := by
      linarith
    _ = ((k : ℝ) + 1 / 2) *
          (Real.log (Real.pi * R ^ 2) -
            Real.log (|y| / 2)) +
          (1 / 2 : ℝ) *
            Real.log (lowerCoth (Real.pi * |y| / 2)) := by
      ring
    _ = ((k : ℝ) + 1 / 2) * Real.log
          (2 * Real.pi * R ^ 2 / |y|) +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |y| / 2)) := by
      rw [hlogratio]

theorem lowerGammaBoundaryLog_dimension_log_tail
    {d : ℕ} (_hd : 0 < d) {R y : ℝ}
    (hR : 0 < R) (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2) R y ≤
      ((d : ℝ) / 2) * Real.log
        (2 * Real.pi * R ^ 2 / |y|) +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |y| / 2)) := by
  have hcoth : 0 ≤ Real.log
      (lowerCoth (Real.pi * |y| / 2)) := by
    apply lowerCoth_log_nonneg
    positivity
  rcases d.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq : ((↑(k + k) : ℝ) / 2) = (k : ℝ) := by
      push_cast
      ring
    rw [hq]
    have htail := lowerGammaBoundaryLog_integer_log_tail k hR hy
    linarith
  · have hq : ((↑(2 * k + 1) : ℝ) / 2) =
        (k : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [hq]
    exact lowerGammaBoundaryLog_halfInteger_log_tail k hR hy

theorem lowerGammaBoundaryLog_dimension_scaled_log_tail
    {d : ℕ} (hd : 0 < d) {c Y : ℝ}
    (hc : 0 < c) (hY : Y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2)
      (c * Real.sqrt d) (((d : ℝ) / 2) * Y) ≤
      ((d : ℝ) / 2) *
        Real.log (4 * Real.pi * c ^ 2 / |Y|) +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth
            (Real.pi * |((d : ℝ) / 2) * Y| / 2)) := by
  have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hℓ : 0 < (d : ℝ) / 2 := half_pos hdreal
  have hR : 0 < c * Real.sqrt d :=
    mul_pos hc (Real.sqrt_pos.2 hdreal)
  have hy : ((d : ℝ) / 2) * Y ≠ 0 :=
    mul_ne_zero hℓ.ne' hY
  have htail := lowerGammaBoundaryLog_dimension_log_tail
    hd hR hy
  have hratio :
      2 * Real.pi * (c * Real.sqrt d) ^ 2 /
        |((d : ℝ) / 2) * Y| =
          4 * Real.pi * c ^ 2 / |Y| := by
    rw [abs_mul, abs_of_pos hℓ, mul_pow,
      Real.sq_sqrt hdreal.le]
    field_simp [hℓ.ne', abs_ne_zero.mpr hY, hdreal.ne']
    ring
  rw [hratio] at htail
  exact htail

theorem lowerGammaBoundaryLog_dimension_scaled_log_tail_uniform
    {d : ℕ} (hd : 2 ≤ d) {c Y : ℝ}
    (hc : 0 < c) (hY : Y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2)
      (c * Real.sqrt d) (((d : ℝ) / 2) * Y) ≤
      ((d : ℝ) / 2) *
        Real.log (4 * Real.pi * c ^ 2 / |Y|) +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |Y| / 2)) := by
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hℓ : 1 ≤ (d : ℝ) / 2 := by
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      (by exact_mod_cast hd)
  have ht : 0 < Real.pi * |Y| / 2 := by positivity
  have ht' : 0 < Real.pi * |((d : ℝ) / 2) * Y| / 2 := by
    positivity
  have hcompare :
      Real.pi * |Y| / 2 ≤
        Real.pi * |((d : ℝ) / 2) * Y| / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) / 2)]
    nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg Y),
      mul_nonneg (sub_nonneg.mpr hℓ)
        (mul_nonneg Real.pi_pos.le (abs_nonneg Y))]
  have hcoth : Real.log (lowerCoth (Real.pi * |((d : ℝ) / 2) * Y| / 2)) ≤
      Real.log (lowerCoth (Real.pi * |Y| / 2)) :=
    lowerCoth_log_antitoneOn ht ht' hcompare
  have htail := lowerGammaBoundaryLog_dimension_scaled_log_tail
    hdpos hc hY
  linarith

theorem lower_positiveLogRatio_integrable
    {A : ℝ} (hA : 0 < A) :
    Integrable (fun y : ℝ =>
      max (Real.log (A / |y|)) 0) := by
  let B : ℝ := max 1 A
  have hB : 0 ≤ B := le_trans (by norm_num) (le_max_left 1 A)
  have hbase := strip_exp_abs_integrable
    (by norm_num : 0 < (1 : ℝ))
  have hlog := strip_exp_abs_log_abs_integrable
    (by norm_num : 0 < (1 : ℝ))
  have hnear : Integrable (fun y : ℝ =>
      |Real.log A| * Real.exp ((-1 : ℝ) * |y|) +
        Real.exp ((-1 : ℝ) * |y|) *
          |Real.log (|y|)|) :=
    (hbase.const_mul |Real.log A|).add hlog
  have hmajor : Integrable (fun y : ℝ =>
      Real.exp B *
        (|Real.log A| * Real.exp ((-1 : ℝ) * |y|) +
          Real.exp ((-1 : ℝ) * |y|) *
            |Real.log (|y|)|)) :=
    hnear.const_mul (Real.exp B)
  apply hmajor.mono'
  · have harg : Measurable (fun y : ℝ => A / |y|) := by
      fun_prop
    exact (harg.log.max measurable_const).aestronglyMeasurable
  · filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    by_cases hy : y = 0
    · subst y
      simp
      positivity
    · by_cases hsmall : |y| ≤ B
      · have habslog :
            Real.log (A / |y|) ≤
              |Real.log A| + |Real.log (|y|)| := by
          rw [Real.log_div hA.ne' (abs_ne_zero.mpr hy)]
          linarith [le_abs_self (Real.log A),
            neg_le_abs (Real.log (|y|))]
        have hpoly : 0 ≤
            |Real.log A| + |Real.log (|y|)| := by positivity
        have hmax :
            max (Real.log (A / |y|)) 0 ≤
              |Real.log A| + |Real.log (|y|)| :=
          max_le habslog hpoly
        have hfactor :
            1 ≤ Real.exp B * Real.exp ((-1 : ℝ) * |y|) := by
          rw [← Real.exp_add]
          exact (Real.one_le_exp_iff).2 (by linarith)
        have hproduct :
            |Real.log A| + |Real.log (|y|)| ≤
              (Real.exp B * Real.exp ((-1 : ℝ) * |y|)) *
                (|Real.log A| + |Real.log (|y|)|) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hfactor) hpoly]
        calc
          max (Real.log (A / |y|)) 0 ≤
              |Real.log A| + |Real.log (|y|)| := hmax
          _ ≤ (Real.exp B * Real.exp ((-1 : ℝ) * |y|)) *
                (|Real.log A| + |Real.log (|y|)|) := hproduct
          _ = Real.exp B *
              (|Real.log A| * Real.exp ((-1 : ℝ) * |y|) +
                Real.exp ((-1 : ℝ) * |y|) *
                  |Real.log (|y|)|) := by ring
      · have hylarge : B < |y| := lt_of_not_ge hsmall
        have hyle : A ≤ |y| :=
          le_trans (le_max_right 1 A) hylarge.le
        have hratio : A / |y| ≤ 1 :=
          (div_le_one (abs_pos.mpr hy)).2 hyle
        have hlognonpos : Real.log (A / |y|) ≤ 0 :=
          Real.log_nonpos
            (div_nonneg hA.le (abs_nonneg y)) hratio
        rw [max_eq_right hlognonpos]
        positivity

def lowerGammaScaledPositivePart
    (d : ℕ) (c Y : ℝ) : ℝ :=
  max
    (lowerGammaBoundaryLog ((d : ℝ) / 2)
      (c * Real.sqrt d) (((d : ℝ) / 2) * Y)) 0

theorem lowerGammaScaledPositivePart_le
    {d : ℕ} (hd : 2 ≤ d) {c Y : ℝ}
    (hc : 0 < c) (hY : Y ≠ 0) :
    lowerGammaScaledPositivePart d c Y ≤
      ((d : ℝ) / 2) *
        max (Real.log (4 * Real.pi * c ^ 2 / |Y|)) 0 +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |Y| / 2)) := by
  have hℓ : 0 ≤ (d : ℝ) / 2 := by positivity
  have hcoth : 0 ≤ Real.log
      (lowerCoth (Real.pi * |Y| / 2)) :=
    lowerCoth_log_nonneg (by positivity)
  have hlog :
      ((d : ℝ) / 2) *
          Real.log (4 * Real.pi * c ^ 2 / |Y|) ≤
        ((d : ℝ) / 2) *
          max (Real.log (4 * Real.pi * c ^ 2 / |Y|)) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hℓ
  have htail := lowerGammaBoundaryLog_dimension_scaled_log_tail_uniform
    hd hc hY
  unfold lowerGammaScaledPositivePart
  apply max_le
  · linarith
  · positivity

theorem lowerGammaScaledPositivePart_integrable
    {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    Integrable (lowerGammaScaledPositivePart d c) := by
  have hA : 0 < 4 * Real.pi * c ^ 2 := by positivity
  have hpositive := lower_positiveLogRatio_integrable hA
  have hmajor : Integrable (fun Y : ℝ =>
      ((d : ℝ) / 2) *
        max (Real.log (4 * Real.pi * c ^ 2 / |Y|)) 0 +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |Y| / 2))) :=
    (hpositive.const_mul ((d : ℝ) / 2)).add
      (lowerCoth_log_abs_integrable.const_mul (1 / 2 : ℝ))
  apply hmajor.mono'
  · have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
    have hℓ : 0 < (d : ℝ) / 2 :=
      half_pos (Nat.cast_pos.mpr hdpos)
    have harg : Measurable (fun Y : ℝ => ((d : ℝ) / 2) * Y) := by
      fun_prop
    have hgamma : Measurable (fun Y : ℝ =>
        lowerGammaBoundaryLog ((d : ℝ) / 2)
          (c * Real.sqrt d) (((d : ℝ) / 2) * Y)) :=
      (lowerGammaBoundaryLog_measurable hℓ
        (c * Real.sqrt d)).comp harg
    exact (hgamma.max measurable_const).aestronglyMeasurable
  · filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0]
      with Y hY
    rw [Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ lowerGammaScaledPositivePart d c Y by
        exact le_max_right _ _)]
    exact lowerGammaScaledPositivePart_le hd hc hY

theorem lowerGammaScaledPositivePart_integral_le
    {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    (∫ Y : ℝ, lowerGammaScaledPositivePart d c Y) ≤
      ((d : ℝ) / 2) *
        (∫ Y : ℝ, max (Real.log
          (4 * Real.pi * c ^ 2 / |Y|)) 0) +
        (1 / 2 : ℝ) *
          (∫ Y : ℝ,
            Real.log (lowerCoth (Real.pi * |Y| / 2))) := by
  have hA : 0 < 4 * Real.pi * c ^ 2 := by positivity
  have hpositive := lower_positiveLogRatio_integrable hA
  have hcoth := lowerCoth_log_abs_integrable
  have hmajor : Integrable (fun Y : ℝ =>
      ((d : ℝ) / 2) *
        max (Real.log (4 * Real.pi * c ^ 2 / |Y|)) 0 +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |Y| / 2))) :=
    (hpositive.const_mul ((d : ℝ) / 2)).add
      (hcoth.const_mul (1 / 2 : ℝ))
  calc
    (∫ Y : ℝ, lowerGammaScaledPositivePart d c Y) ≤
        ∫ Y : ℝ,
          (((d : ℝ) / 2) *
            max (Real.log (4 * Real.pi * c ^ 2 / |Y|)) 0 +
            (1 / 2 : ℝ) *
              Real.log (lowerCoth (Real.pi * |Y| / 2))) := by
      apply integral_mono_ae
        (lowerGammaScaledPositivePart_integrable hd hc) hmajor
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0]
        with Y hY
      exact lowerGammaScaledPositivePart_le hd hc hY
    _ = ((d : ℝ) / 2) *
        (∫ Y : ℝ, max (Real.log
          (4 * Real.pi * c ^ 2 / |Y|)) 0) +
        (1 / 2 : ℝ) *
          (∫ Y : ℝ,
            Real.log (lowerCoth (Real.pi * |Y| / 2))) := by
      rw [integral_add
        (hpositive.const_mul ((d : ℝ) / 2))
        (hcoth.const_mul (1 / 2 : ℝ)),
        integral_const_mul, integral_const_mul]

theorem lowerGammaBoundaryLog_dimension_scaled_nonpos_of_large
    {d : ℕ} (hd : 2 ≤ d) {c Y : ℝ}
    (hc : 0 < c)
    (hlarge : max 1 (8 * Real.pi * c ^ 2) ≤ |Y|) :
    lowerGammaBoundaryLog ((d : ℝ) / 2)
      (c * Real.sqrt d) (((d : ℝ) / 2) * Y) ≤ 0 := by
  have hyone : 1 ≤ |Y| :=
    le_trans (le_max_left 1 _) hlarge
  have hY : Y ≠ 0 := by
    intro h
    norm_num [h] at hyone
  have hA : 0 < 4 * Real.pi * c ^ 2 := by positivity
  have hden : 0 < |Y| := abs_pos.mpr hY
  have hradius : 8 * Real.pi * c ^ 2 ≤ |Y| :=
    le_trans (le_max_right 1 _) hlarge
  have hratio :
      4 * Real.pi * c ^ 2 / |Y| ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hratio_pos : 0 < 4 * Real.pi * c ^ 2 / |Y| :=
    div_pos hA hden
  have hlogratio :
      Real.log (4 * Real.pi * c ^ 2 / |Y|) ≤
        -(Real.log (2 : ℝ)) := by
    calc
      Real.log (4 * Real.pi * c ^ 2 / |Y|) ≤
          Real.log (1 / 2 : ℝ) :=
        Real.log_le_log hratio_pos hratio
      _ = -(Real.log (2 : ℝ)) := by
        rw [one_div, Real.log_inv]
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos
      (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hpiabs : 3 ≤ Real.pi * |Y| := by
    nlinarith [Real.pi_gt_three,
      mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3)
        (sub_nonneg.mpr hyone)]
  have harg : 1 ≤ Real.pi * |Y| / 2 := by
    linarith
  have hexpthree : 4 ≤ Real.exp (3 : ℝ) := by
    nlinarith [Real.add_one_le_exp (3 : ℝ)]
  have hexpsmall :
      Real.exp ((-Real.pi) * |Y|) ≤ (1 / 4 : ℝ) := by
    calc
      Real.exp ((-Real.pi) * |Y|) ≤ Real.exp (-3 : ℝ) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = (Real.exp (3 : ℝ))⁻¹ := Real.exp_neg 3
      _ ≤ (1 / 4 : ℝ) := by
        simpa [one_div] using!
          (one_div_le_one_div_of_le
            (by norm_num : (0 : ℝ) < 4) hexpthree)
  have hcoth := lowerCoth_log_le_four_exp_neg_two harg
  have hexp :
      Real.exp (-2 * (Real.pi * |Y| / 2)) =
        Real.exp ((-Real.pi) * |Y|) := by
    congr 1
    ring
  rw [hexp] at hcoth
  have hcorrection :
      (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |Y| / 2)) ≤
        (1 / 2 : ℝ) := by
    nlinarith
  have hℓ : 1 ≤ (d : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact_mod_cast hd
  have hmain :
      ((d : ℝ) / 2) *
        Real.log (4 * Real.pi * c ^ 2 / |Y|) ≤
          -(Real.log (2 : ℝ)) := by
    calc
      ((d : ℝ) / 2) *
          Real.log (4 * Real.pi * c ^ 2 / |Y|) ≤
        ((d : ℝ) / 2) * (-(Real.log (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogratio (by positivity)
      _ ≤ -(Real.log (2 : ℝ)) := by
        nlinarith [mul_nonneg
          (sub_nonneg.mpr hℓ)
          (show 0 ≤ Real.log (2 : ℝ) by linarith)]
  have htail := lowerGammaBoundaryLog_dimension_scaled_log_tail_uniform
    hd hc hY
  linarith

theorem lowerGammaScaledPositivePart_support
    {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    Function.support (lowerGammaScaledPositivePart d c) ⊆
      Icc (-(max 1 (8 * Real.pi * c ^ 2)))
        (max 1 (8 * Real.pi * c ^ 2)) := by
  intro Y hY
  change lowerGammaScaledPositivePart d c Y ≠ 0 at hY
  have hsmall : |Y| < max 1 (8 * Real.pi * c ^ 2) := by
    by_contra hnot
    have hlarge : max 1 (8 * Real.pi * c ^ 2) ≤ |Y| :=
      le_of_not_gt hnot
    have hnonpos :=
      lowerGammaBoundaryLog_dimension_scaled_nonpos_of_large
        hd hc hlarge
    apply hY
    unfold lowerGammaScaledPositivePart
    exact max_eq_right hnonpos
  exact ⟨(neg_lt_of_abs_lt hsmall).le,
    (lt_of_abs_lt hsmall).le⟩

theorem exists_lowerGammaScaledPositivePart_uniform_bound
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 2 ≤ d →
        Function.support (lowerGammaScaledPositivePart d c) ⊆
            Icc (-C) C ∧
          (∫ Y : ℝ, lowerGammaScaledPositivePart d c Y) ≤
            C * ((d : ℝ) / 2) := by
  let J : ℝ :=
    ∫ Y : ℝ, max (Real.log
      (4 * Real.pi * c ^ 2 / |Y|)) 0
  let K : ℝ :=
    ∫ Y : ℝ, Real.log (lowerCoth (Real.pi * |Y| / 2))
  let B : ℝ := max 1 (8 * Real.pi * c ^ 2)
  let C : ℝ := max B (J + (1 / 2 : ℝ) * K)
  have hB : 1 ≤ B := le_max_left 1 _
  have hC : B ≤ C := le_max_left _ _
  have hK : 0 ≤ K := by
    try dsimp [K]
    apply integral_nonneg
    intro Y
    by_cases hY : Y = 0
    · simp [hY, lowerCoth]
    · exact lowerCoth_log_nonneg (by positivity)
  refine ⟨C, by linarith, ?_⟩
  intro d hd
  constructor
  · intro Y hY
    have hsupport :=
      lowerGammaScaledPositivePart_support hd hc hY
    exact ⟨le_trans (neg_le_neg hC) hsupport.1,
      le_trans hsupport.2 hC⟩
  · have hℓ : 1 ≤ (d : ℝ) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      exact_mod_cast hd
    have hmain := lowerGammaScaledPositivePart_integral_le hd hc
    change
      (∫ Y : ℝ, lowerGammaScaledPositivePart d c Y) ≤
        ((d : ℝ) / 2) * J + (1 / 2 : ℝ) * K at hmain
    have hphase :
        ((d : ℝ) / 2) * J + (1 / 2 : ℝ) * K ≤
          ((d : ℝ) / 2) *
            (J + (1 / 2 : ℝ) * K) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hℓ) hK]
    have hconstant : J + (1 / 2 : ℝ) * K ≤ C :=
      le_max_right B _
    calc
      (∫ Y : ℝ, lowerGammaScaledPositivePart d c Y) ≤
        ((d : ℝ) / 2) * J + (1 / 2 : ℝ) * K := hmain
      _ ≤ ((d : ℝ) / 2) *
            (J + (1 / 2 : ℝ) * K) := hphase
      _ ≤ ((d : ℝ) / 2) * C :=
        mul_le_mul_of_nonneg_left hconstant (by positivity)
      _ = C * ((d : ℝ) / 2) := by ring

theorem lowerGammaBoundaryLog_integer_neg
    (k : ℕ) (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog (k : ℝ) R (-y) =
      lowerGammaBoundaryLog (k : ℝ) R y := by
  rw [lowerGammaBoundaryLog_integer k R (neg_ne_zero.mpr hy),
    lowerGammaBoundaryLog_integer k R hy]
  simp [div_pow]

theorem lowerGammaBoundaryLog_halfInteger_neg
    (k : ℕ) (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R (-y) =
      lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R y := by
  rw [lowerGammaBoundaryLog_halfInteger k R (neg_ne_zero.mpr hy),
    lowerGammaBoundaryLog_halfInteger k R hy]
  simp [div_pow]

theorem lowerGammaBoundaryLog_dimension_neg
    {d : ℕ} (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2) R (-y) =
      lowerGammaBoundaryLog ((d : ℝ) / 2) R y := by
  rcases d.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq : ((↑(k + k) : ℝ) / 2) = (k : ℝ) := by
      push_cast
      ring
    rw [hq]
    exact lowerGammaBoundaryLog_integer_neg k R hy
  · have hq : ((↑(2 * k + 1) : ℝ) / 2) =
        (k : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [hq]
    exact lowerGammaBoundaryLog_halfInteger_neg k R hy

theorem lowerGammaBoundaryLog_integer_antitoneOn
    (k : ℕ) (R : ℝ) :
    AntitoneOn (lowerGammaBoundaryLog (k : ℝ) R)
      (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rw [lowerGammaBoundaryLog_integer k R hy.ne',
    lowerGammaBoundaryLog_integer k R hx.ne']
  have hsum :
      (∑ j ∈ Finset.range k,
        Real.log
          (Real.sqrt ((j : ℝ) ^ 2 + (x / 2) ^ 2))) ≤
      ∑ j ∈ Finset.range k,
        Real.log
          (Real.sqrt ((j : ℝ) ^ 2 + (y / 2) ^ 2)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hradx : 0 < (j : ℝ) ^ 2 + (x / 2) ^ 2 := by
      nlinarith [sq_nonneg (j : ℝ), sq_pos_of_pos (half_pos hx)]
    apply Real.log_le_log (Real.sqrt_pos.mpr hradx)
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (y / 2 - x / 2),
      mul_nonneg (half_pos hx).le
        (show 0 ≤ y / 2 - x / 2 by linarith)]
  linarith

theorem lowerGammaBoundaryLog_halfInteger_antitoneOn
    (k : ℕ) (R : ℝ) :
    AntitoneOn (lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R)
      (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rw [lowerGammaBoundaryLog_halfInteger k R hy.ne',
    lowerGammaBoundaryLog_halfInteger k R hx.ne']
  simp only [abs_of_pos hx, abs_of_pos hy]
  have hsum :
      (∑ j ∈ Finset.range k,
        Real.log
          (Real.sqrt
            (((j : ℝ) + 1 / 2) ^ 2 + (x / 2) ^ 2))) ≤
      ∑ j ∈ Finset.range k,
        Real.log
          (Real.sqrt
            (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hradx :
        0 < ((j : ℝ) + 1 / 2) ^ 2 + (x / 2) ^ 2 := by
      nlinarith [sq_nonneg ((j : ℝ) + 1 / 2),
        sq_pos_of_pos (half_pos hx)]
    apply Real.log_le_log (Real.sqrt_pos.mpr hradx)
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (y / 2 - x / 2),
      mul_nonneg (half_pos hx).le
        (show 0 ≤ y / 2 - x / 2 by linarith)]
  have hxarg : 0 < Real.pi * x / 2 := by positivity
  have hyarg : 0 < Real.pi * y / 2 := by positivity
  have harg : Real.pi * x / 2 ≤ Real.pi * y / 2 := by
    gcongr
  have hcoth :
      lowerCoth (Real.pi * y / 2) ≤
        lowerCoth (Real.pi * x / 2) :=
    lowerCoth_antitoneOn hxarg hyarg harg
  have hratio :
      lowerCoth (Real.pi * y / 2) / (y / 2) ≤
        lowerCoth (Real.pi * x / 2) / (x / 2) := by
    calc
      lowerCoth (Real.pi * y / 2) / (y / 2) ≤
        lowerCoth (Real.pi * x / 2) / (y / 2) :=
        div_le_div_of_nonneg_right hcoth (half_pos hy).le
      _ ≤ lowerCoth (Real.pi * x / 2) / (x / 2) :=
        div_le_div_of_nonneg_left
          (lowerCoth_pos hxarg).le (half_pos hx)
          (by linarith)
  have hcorr :
      Real.log (lowerCoth (Real.pi * y / 2) / (y / 2)) ≤
        Real.log (lowerCoth (Real.pi * x / 2) / (x / 2)) :=
    Real.log_le_log
      (div_pos (lowerCoth_pos hyarg) (half_pos hy)) hratio
  linarith

theorem lowerGammaBoundaryLog_dimension_antitoneOn
    {d : ℕ} (R : ℝ) :
    AntitoneOn (lowerGammaBoundaryLog ((d : ℝ) / 2) R)
      (Ioi (0 : ℝ)) := by
  rcases d.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq : ((↑(k + k) : ℝ) / 2) = (k : ℝ) := by
      push_cast
      ring
    rw [hq]
    exact lowerGammaBoundaryLog_integer_antitoneOn k R
  · have hq : ((↑(2 * k + 1) : ℝ) / 2) =
        (k : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [hq]
    exact lowerGammaBoundaryLog_halfInteger_antitoneOn k R

theorem even_antitone_superlevel_interval
    {f : ℝ → ℝ} {B t : ℝ}
    (heven : ∀ x : ℝ, f (-x) = f x)
    (hanti : AntitoneOn f (Ici (0 : ℝ)))
    (hsupport : Function.support f ⊆ Icc (-B) B)
    (ht : 0 < t) :
    ∃ r : ℝ, 0 ≤ r ∧
      Ioo (-r) r ⊆ {x : ℝ | t < f x} ∧
        {x : ℝ | t < f x} ⊆ Icc (-r) r := by
  have habs (x : ℝ) : f |x| = f x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven]
  let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ t < f u}
  by_cases hS : S.Nonempty
  · have hbdd : BddAbove S := by
      refine ⟨B, ?_⟩
      intro u hu
      change 0 ≤ u ∧ t < f u at hu
      have hunonzero : f u ≠ 0 := by
        intro hzero
        rw [hzero] at hu
        linarith [hu.2]
      exact (hsupport hunonzero).2
    let r : ℝ := sSup S
    have hr : 0 ≤ r := by
      obtain ⟨u, hu⟩ := hS
      have hu' : 0 ≤ u ∧ t < f u := hu
      exact le_trans hu'.1 (le_csSup hbdd hu)
    refine ⟨r, hr, ?_, ?_⟩
    · intro x hx
      have hxabs : |x| < r := abs_lt.mpr hx
      obtain ⟨u, hu, hxu⟩ :=
        exists_lt_of_lt_csSup hS hxabs
      have hu' : 0 ≤ u ∧ t < f u := hu
      have horder : f u ≤ f |x| :=
        hanti (show |x| ∈ Ici 0 from abs_nonneg x)
          (show u ∈ Ici 0 from hu'.1) hxu.le
      change t < f x
      rw [← habs]
      exact lt_of_lt_of_le hu'.2 horder
    · intro x hx
      have hxS : |x| ∈ S := by
        change 0 ≤ |x| ∧ t < f |x|
        refine ⟨abs_nonneg x, ?_⟩
        rw [habs]
        exact hx
      have hxle : |x| ≤ r := le_csSup hbdd hxS
      exact (abs_le.mp hxle)
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · simp
    · intro x hx
      exfalso
      apply hS
      refine ⟨|x|, ?_⟩
      change 0 ≤ |x| ∧ t < f |x|
      refine ⟨abs_nonneg x, ?_⟩
      rw [habs]
      exact hx

theorem lowerGammaBoundaryLog_halfInteger_exp_integrable
    {a : ℝ} (ha : 0 < a) (k : ℕ) (R : ℝ) :
    Integrable (fun y : ℝ =>
      Real.exp ((-a) * |y|) *
        lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R y) := by
  have hconstant :
      Integrable
        (fun y : ℝ =>
          (((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2)) *
            Real.exp ((-a) * |y|)) :=
    (strip_exp_abs_integrable ha).const_mul
      (((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2))
  have hsum :
      Integrable
        (fun y : ℝ =>
          ∑ j ∈ Finset.range k,
            Real.exp ((-a) * |y|) *
              Real.log
                (Real.sqrt
                  (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2))) := by
    exact integrable_finsetSum (Finset.range k)
      (fun j _ => lower_exp_log_sqrtFactor_integrable ha
        (by have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; linarith))
  have hcorrection :
      Integrable
        (fun y : ℝ =>
          (1 / 2 : ℝ) *
            (Real.exp ((-a) * |y|) *
              Real.log
                (lowerCoth (Real.pi * |y| / 2) / (|y| / 2)))) :=
    (lower_exp_log_coth_div_integrable ha).const_mul (1 / 2)
  have hbase := (hconstant.sub hsum).add hcorrection
  refine hbase.congr ?_
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with y hy
  change
    ((((k : ℝ) + 1 / 2) * Real.log (Real.pi * R ^ 2)) *
      Real.exp ((-a) * |y|) -
        ∑ j ∈ Finset.range k,
          Real.exp ((-a) * |y|) *
            Real.log
              (Real.sqrt
                (((j : ℝ) + 1 / 2) ^ 2 + (y / 2) ^ 2))) +
      (1 / 2 : ℝ) *
        (Real.exp ((-a) * |y|) *
          Real.log
            (lowerCoth (Real.pi * |y| / 2) / (|y| / 2))) =
      Real.exp ((-a) * |y|) *
        lowerGammaBoundaryLog ((k : ℝ) + 1 / 2) R y
  rw [lowerGammaBoundaryLog_halfInteger k R hy]
  simp only [mul_add, mul_sub, Finset.mul_sum]
  ring

theorem lowerGammaBoundaryLog_dimension_exp_integrable
    {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    Integrable (fun y : ℝ =>
      Real.exp ((-a) * |y|) *
        lowerGammaBoundaryLog ((d : ℝ) / 2) R y) := by
  rcases d.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq : ((↑(k + k) : ℝ) / 2) = (k : ℝ) := by
      push_cast
      ring
    rw [hq]
    exact lowerGammaBoundaryLog_integer_exp_integrable ha k R
  · have hq : ((↑(2 * k + 1) : ℝ) / 2) =
        (k : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [hq]
    exact lowerGammaBoundaryLog_halfInteger_exp_integrable ha k R

theorem lowerStripGammaOuter_integrable_dimension
    {d : ℕ} (hd : 0 < d) {R : ℝ} {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹'
      Ioo (-((d : ℝ) / 2)) ((d : ℝ) / 2)) :
    Integrable
      (fun y : ℝ =>
        stripRegularizedHolomorphicPoissonKernel
          ((d : ℝ) / 2) z y *
          (lowerGammaBoundaryLog ((d : ℝ) / 2) R y : ℂ)) := by
  have hℓ : 0 < (d : ℝ) / 2 :=
    half_pos (Nat.cast_pos.mpr hd)
  apply lowerStripGammaOuter_integrable_of_exp_integrable hℓ hz
  exact lowerGammaBoundaryLog_dimension_exp_integrable hd
    (div_pos Real.pi_pos (mul_pos (by norm_num) hℓ)) R

def lowerRiemannLog (T x : ℝ) : ℝ :=
  Real.log (Real.sqrt (x ^ 2 + T ^ 2 / 4))

theorem lowerRiemannLog_monotoneOn {T : ℝ} (hT : T ≠ 0) :
    MonotoneOn (lowerRiemannLog T) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hrad : 0 < x ^ 2 + T ^ 2 / 4 := by
    nlinarith [sq_nonneg x, sq_pos_of_ne_zero hT]
  have hsquares : x ^ 2 ≤ y ^ 2 :=
    (sq_le_sq₀ hx hy).2 hxy
  unfold lowerRiemannLog
  exact Real.log_le_log (Real.sqrt_pos.2 hrad)
    (Real.sqrt_le_sqrt (by linarith))

theorem monotone_leftRiemann_error
    (f : ℝ → ℝ) {k : ℕ} (hk : 0 < k)
    (hf : MonotoneOn f (Icc (0 : ℝ) 1)) :
    0 ≤
        (k : ℝ) * (∫ x in (0 : ℝ)..1, f x) -
          ∑ j ∈ Finset.range k, f ((j : ℝ) / (k : ℝ)) ∧
      (k : ℝ) * (∫ x in (0 : ℝ)..1, f x) -
          ∑ j ∈ Finset.range k, f ((j : ℝ) / (k : ℝ)) ≤
        f 1 - f 0 := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  have hscaled :
      MonotoneOn (fun x : ℝ => f (x / (k : ℝ)))
        (Icc (0 : ℝ) (k : ℝ)) := by
    intro x hx y hy hxy
    apply hf
    · exact ⟨div_nonneg hx.1 hkpos.le,
        (div_le_one hkpos).2 hx.2⟩
    · exact ⟨div_nonneg hy.1 hkpos.le,
        (div_le_one hkpos).2 hy.2⟩
    · exact div_le_div_of_nonneg_right hxy hkpos.le
  have hscaled' :
      MonotoneOn (fun x : ℝ => f (x / (k : ℝ)))
        (Icc (0 : ℝ) (0 + (k : ℝ))) := by
    simpa using! hscaled
  have hleft :
      (∑ j ∈ Finset.range k, f ((j : ℝ) / (k : ℝ))) ≤
        ∫ x in (0 : ℝ)..(k : ℝ), f (x / (k : ℝ)) := by
    simpa using! (MonotoneOn.sum_le_integral
      (x₀ := (0 : ℝ)) (a := k) hscaled')
  have hright :
      (∫ x in (0 : ℝ)..(k : ℝ), f (x / (k : ℝ))) ≤
        ∑ j ∈ Finset.range k,
          f (((j : ℝ) + 1) / (k : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using!
      (MonotoneOn.integral_le_sum
        (x₀ := (0 : ℝ)) (a := k) hscaled')
  have hintegral :
      (∫ x in (0 : ℝ)..(k : ℝ), f (x / (k : ℝ))) =
        (k : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
    simp [hkne]
  have hshift :
      (∑ j ∈ Finset.range k,
        f (((j : ℝ) + 1) / (k : ℝ))) -
        (∑ j ∈ Finset.range k, f ((j : ℝ) / (k : ℝ))) =
          f 1 - f 0 := by
    rw [← Finset.sum_sub_distrib]
    convert! Finset.sum_range_sub
      (fun j : ℕ => f ((j : ℝ) / (k : ℝ))) k using 1
    · apply Finset.sum_congr rfl
      intro j _
      simp [Nat.cast_add, Nat.cast_one]
    · simp [hkne]
  constructor
  · rw [← hintegral]
    linarith
  · rw [← hintegral]
    linarith

theorem lower_integer_leftRiemann_error
    {T : ℝ} (hT : T ≠ 0) {k : ℕ} (hk : 0 < k) :
    0 ≤
        (k : ℝ) * (∫ x in (0 : ℝ)..1, lowerRiemannLog T x) -
          ∑ j ∈ Finset.range k,
            lowerRiemannLog T ((j : ℝ) / (k : ℝ)) ∧
      (k : ℝ) * (∫ x in (0 : ℝ)..1, lowerRiemannLog T x) -
          ∑ j ∈ Finset.range k,
            lowerRiemannLog T ((j : ℝ) / (k : ℝ)) ≤
        lowerRiemannLog T 1 - lowerRiemannLog T 0 := by
  exact monotone_leftRiemann_error (lowerRiemannLog T) hk
    ((lowerRiemannLog_monotoneOn hT).mono (by intro x hx; exact hx.1))

theorem monotone_midpointIntegral_error
    (f : ℝ → ℝ) (k : ℕ)
    (hf : MonotoneOn f (Icc (0 : ℝ) (k : ℝ))) :
    |(∫ x in (0 : ℝ)..(k : ℝ), f x) -
        ∑ j ∈ Finset.range k, f ((j : ℝ) + 1 / 2)| ≤
      f (k : ℝ) - f 0 := by
  have hf' : MonotoneOn f (Icc (0 : ℝ) (0 + (k : ℝ))) := by
    simpa using! hf
  have hleft :
      (∑ j ∈ Finset.range k, f (j : ℝ)) ≤
        ∫ x in (0 : ℝ)..(k : ℝ), f x := by
    simpa using!
      (MonotoneOn.sum_le_integral (x₀ := (0 : ℝ)) (a := k) hf')
  have hright :
      (∫ x in (0 : ℝ)..(k : ℝ), f x) ≤
        ∑ j ∈ Finset.range k, f ((j : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using!
      (MonotoneOn.integral_le_sum (x₀ := (0 : ℝ)) (a := k) hf')
  have hmidleft :
      (∑ j ∈ Finset.range k, f (j : ℝ)) ≤
        ∑ j ∈ Finset.range k, f ((j : ℝ) + 1 / 2) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hjnonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hjlast : (j : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hjk)
    exact hf ⟨hjnonneg, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hmidright :
      (∑ j ∈ Finset.range k, f ((j : ℝ) + 1 / 2)) ≤
        ∑ j ∈ Finset.range k, f ((j : ℝ) + 1) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hjnonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hjlast : (j : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hjk)
    exact hf ⟨by linarith, by linarith⟩
      ⟨by linarith, hjlast⟩ (by linarith)
  have hshift :
      (∑ j ∈ Finset.range k, f ((j : ℝ) + 1)) -
        (∑ j ∈ Finset.range k, f (j : ℝ)) =
          f (k : ℝ) - f 0 := by
    rw [← Finset.sum_sub_distrib]
    convert! Finset.sum_range_sub (fun j : ℕ => f (j : ℝ)) k using 1
    · apply Finset.sum_congr rfl
      intro j _
      simp [Nat.cast_add, Nat.cast_one]
  apply (abs_le).2
  constructor <;> linarith

theorem lower_halfInteger_midpointRiemann_error
    {T : ℝ} (hT : T ≠ 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    |ℓ * (∫ x in (0 : ℝ)..((k : ℝ) / ℓ), lowerRiemannLog T x) -
        ∑ j ∈ Finset.range k,
          lowerRiemannLog T (((j : ℝ) + 1 / 2) / ℓ)| ≤
      lowerRiemannLog T ((k : ℝ) / ℓ) - lowerRiemannLog T 0 := by
  have hscaled :
      MonotoneOn (fun x : ℝ => lowerRiemannLog T (x / ℓ))
        (Icc (0 : ℝ) (k : ℝ)) := by
    intro x hx y hy hxy
    apply lowerRiemannLog_monotoneOn hT
    · exact div_nonneg hx.1 hℓ.le
    · exact div_nonneg hy.1 hℓ.le
    · exact div_le_div_of_nonneg_right hxy hℓ.le
  have hmid := monotone_midpointIntegral_error
    (fun x : ℝ => lowerRiemannLog T (x / ℓ)) k hscaled
  have hscale :
      (∫ x in (0 : ℝ)..(k : ℝ), lowerRiemannLog T (x / ℓ)) =
        ℓ * ∫ x in (0 : ℝ)..((k : ℝ) / ℓ),
          lowerRiemannLog T x := by
    simpa using!
      (intervalIntegral.integral_comp_div
        (a := (0 : ℝ)) (b := (k : ℝ))
        (lowerRiemannLog T) hℓ.ne')
  rw [hscale] at hmid
  simpa using! hmid

def lowerEndpointPhase (T : ℝ) : ℝ :=
  -Real.pi * |T| / 4 - (1 / 2 : ℝ) * Real.log (1 + T ^ 2 / 4) +
    |T| / 2 * Real.arctan (|T| / 2)

def lowerRiemannLogPrimitive (T x : ℝ) : ℝ :=
  x / 2 * Real.log (x ^ 2 + T ^ 2 / 4) - x +
    (|T| / 2) * Real.arctan (x / (|T| / 2))

theorem lowerRiemannLogPrimitive_hasDerivAt
    {T : ℝ} (hT : T ≠ 0) (x : ℝ) :
    HasDerivAt (lowerRiemannLogPrimitive T)
      (lowerRiemannLog T x) x := by
  have hrad : 0 < x ^ 2 + T ^ 2 / 4 := by
    nlinarith [sq_nonneg x, sq_pos_of_ne_zero hT]
  have ha : 0 < |T| / 2 := half_pos (abs_pos.mpr hT)
  have hquad :
      HasDerivAt (fun u : ℝ => u ^ 2 + T ^ 2 / 4) (2 * x) x := by
    convert! ((hasDerivAt_id x).pow 2).add_const (T ^ 2 / 4)
      using 1; simp [id_eq]
  have hlog := hquad.log hrad.ne'
  have hfirst := ((hasDerivAt_id x).div_const 2).mul hlog
  have hatan := (Real.hasDerivAt_arctan (x / (|T| / 2))).comp x
    ((hasDerivAt_id x).div_const (|T| / 2))
  convert!
    (hfirst.sub (hasDerivAt_id x)).add
      (hatan.const_mul (|T| / 2)) using 1
  unfold lowerRiemannLog
  simp only [id_eq]
  rw [Real.log_sqrt hrad.le]
  have habs : |T| ^ 2 = T ^ 2 := sq_abs T
  field_simp [hrad.ne', ha.ne']
  nlinarith

theorem integral_lowerRiemannLog
    {T : ℝ} (hT : T ≠ 0) :
    -(∫ x in (0 : ℝ)..1, lowerRiemannLog T x) =
      1 + lowerEndpointPhase T := by
  have hmono : MonotoneOn (lowerRiemannLog T)
      (Icc (0 : ℝ) 1) :=
    (lowerRiemannLog_monotoneOn hT).mono
      (by intro x hx; exact hx.1)
  have hmono' : MonotoneOn (lowerRiemannLog T)
      ([[0, 1]] : Set ℝ) := by
    simpa using! hmono
  have hint :
      IntervalIntegrable (lowerRiemannLog T) volume (0 : ℝ) 1 :=
    hmono'.intervalIntegrable
  have hFTC :
      (∫ x in (0 : ℝ)..1, lowerRiemannLog T x) =
        lowerRiemannLogPrimitive T 1 -
          lowerRiemannLogPrimitive T 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => lowerRiemannLogPrimitive_hasDerivAt hT x) hint
  have ha : 0 < |T| / 2 := half_pos (abs_pos.mpr hT)
  have hatan :
      Real.arctan (1 / (|T| / 2)) =
        Real.pi / 2 - Real.arctan (|T| / 2) := by
    simpa [one_div] using! Real.arctan_inv_of_pos ha
  rw [hFTC]
  unfold lowerRiemannLogPrimitive lowerEndpointPhase
  simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    zero_div, zero_mul, sub_zero, Real.arctan_zero]
  rw [hatan]
  ring

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

theorem complexLaplaceKernel_integrable {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => Complex.exp (-z * (x : ℂ))) (Ioi 0) := by
  have hneg : (-z).re < 0 := by
    simpa using! hz
  simpa only [neg_mul] using!
    (integrableOn_exp_mul_complex_Ioi (a := -z) hneg 0)

theorem integral_complexLaplaceKernel {z : ℂ} (hz : 0 < z.re) :
    (∫ x : ℝ in Ioi 0, Complex.exp (-z * (x : ℂ))) = z⁻¹ := by
  have hneg : (-z).re < 0 := by
    simpa using! hz
  simpa [div_eq_mul_inv] using!
    (integral_exp_mul_complex_Ioi (a := -z) hneg 0)

def complexFrullaniSegment (z w : ℂ) (s : ℝ) : ℂ :=
  z + (s : ℂ) * (w - z)

theorem complexFrullaniSegment_re_pos {z w : ℂ}
    (hz : 0 < z.re) (hw : 0 < w.re)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (complexFrullaniSegment z w s).re := by
  simp only [complexFrullaniSegment, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, zero_mul, sub_zero]
  by_cases hzero : s = 0
  · simpa [hzero] using! hz
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hzero)
    have hfirst : 0 ≤ (1 - s) * z.re :=
      mul_nonneg (sub_nonneg.mpr hs.2) hz.le
    have hsecond : 0 < s * w.re := mul_pos hspos hw
    nlinarith

def complexFrullaniKernel (z w : ℂ) (x : ℝ) : ℂ :=
  (Complex.exp (-z * (x : ℂ)) -
    Complex.exp (-w * (x : ℂ))) / (x : ℂ)

theorem complexFrullaniSegment_hasDerivAt
    (z w : ℂ) (s : ℝ) :
    HasDerivAt (complexFrullaniSegment z w) (w - z) s := by
  have hcomplex :
      HasDerivAt (fun q : ℂ => z + q * (w - z))
        (w - z) (s : ℂ) := by
    convert! (hasDerivAt_const (s : ℂ) z).add
      ((hasDerivAt_id (s : ℂ)).mul_const (w - z)) using 1
    all_goals simp
  change HasDerivAt
    (fun r : ℝ => z + (r : ℂ) * (w - z)) (w - z) s
  exact hcomplex.comp_ofReal

theorem intervalIntegral_complexLaplaceSegment
    (z w : ℂ) {x : ℝ} (hx : x ≠ 0) :
    (∫ s in (0 : ℝ)..1,
      (w - z) *
        Complex.exp
          (-complexFrullaniSegment z w s * (x : ℂ))) =
      complexFrullaniKernel z w x := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hderiv (s : ℝ) :
      HasDerivAt
        (fun r : ℝ =>
          -Complex.exp
            (-complexFrullaniSegment z w r * (x : ℂ)) /
              (x : ℂ))
        ((w - z) *
          Complex.exp
            (-complexFrullaniSegment z w s * (x : ℂ))) s := by
    have hinner :=
      (complexFrullaniSegment_hasDerivAt z w s).neg.mul_const
        (x : ℂ)
    convert! hinner.cexp.neg.div_const (x : ℂ) using 1
    · simp only [Pi.neg_apply]
      field_simp [hxc]
  have hcontinuous :
      Continuous (fun s : ℝ =>
        (w - z) *
          Complex.exp
            (-complexFrullaniSegment z w s * (x : ℂ))) := by
    unfold complexFrullaniSegment
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s)
    (hcontinuous.intervalIntegrable 0 1)]
  unfold complexFrullaniSegment complexFrullaniKernel
  push_cast
  simp only [zero_mul, one_mul, add_zero]
  ring_nf

theorem norm_complexLaplaceKernel (z : ℂ) (x : ℝ) :
    ‖Complex.exp (-z * (x : ℂ))‖ =
      Real.exp (-z.re * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem complexFrullaniSegment_min_re_le
    (z w : ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    min z.re w.re ≤ (complexFrullaniSegment z w s).re := by
  simp only [complexFrullaniSegment, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, zero_mul, sub_zero]
  have hzmin := min_le_left z.re w.re
  have hwmin := min_le_right z.re w.re
  have hfirst :
      0 ≤ (1 - s) * (z.re - min z.re w.re) :=
    mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hzmin)
  have hsecond :
      0 ≤ s * (w.re - min z.re w.re) :=
    mul_nonneg hs.1 (sub_nonneg.mpr hwmin)
  nlinarith

theorem complexFrullaniKernel_norm_le_exp
    (z w : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖complexFrullaniKernel z w x‖ ≤
      ‖w - z‖ *
        Real.exp (-(min z.re w.re) * x) := by
  rw [← intervalIntegral_complexLaplaceSegment z w hx.ne']
  have hbound :
      ‖∫ s in (0 : ℝ)..1,
          (w - z) *
            Complex.exp
              (-complexFrullaniSegment z w s * (x : ℂ))‖ ≤
        (‖w - z‖ *
          Real.exp (-(min z.re w.re) * x)) *
            |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    have hclosed : s ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.1.le, hs.2⟩
    rw [norm_mul, norm_complexLaplaceKernel]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hminimum :=
      complexFrullaniSegment_min_re_le z w hclosed
    nlinarith
  simpa using! hbound

theorem integral_norm_complexFrullaniSegment
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ x : ℝ in Ioi 0,
      ‖(w - z) *
        Complex.exp
          (-complexFrullaniSegment z w s * (x : ℂ))‖) =
      ‖w - z‖ * (complexFrullaniSegment z w s).re⁻¹ := by
  have hpositive := complexFrullaniSegment_re_pos hz hw hs
  calc
    (∫ x : ℝ in Ioi 0,
      ‖(w - z) *
        Complex.exp
          (-complexFrullaniSegment z w s * (x : ℂ))‖) =
      ∫ x : ℝ in Ioi 0,
        ‖w - z‖ *
          Real.exp (-(complexFrullaniSegment z w s).re * x) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x _
            change
              ‖(w - z) *
                  Complex.exp
                    (-complexFrullaniSegment z w s * (x : ℂ))‖ =
                ‖w - z‖ *
                  Real.exp
                    (-(complexFrullaniSegment z w s).re * x)
            rw [norm_mul, norm_complexLaplaceKernel]
    _ = ‖w - z‖ *
        (∫ x : ℝ in Ioi 0,
          Real.exp (-(complexFrullaniSegment z w s).re * x)) := by
            rw [integral_const_mul]
    _ = ‖w - z‖ * (complexFrullaniSegment z w s).re⁻¹ := by
      rw [integral_laplaceKernel hpositive]

theorem complexFrullaniParameter_integrable
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Integrable
      (Function.uncurry (fun s x : ℝ =>
        (w - z) *
          Complex.exp
            (-complexFrullaniSegment z w s * (x : ℂ))))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
        (volume.restrict (Ioi 0))) := by
  have hmeas :
      AEStronglyMeasurable
        (Function.uncurry (fun s x : ℝ =>
          (w - z) *
            Complex.exp
              (-complexFrullaniSegment z w s * (x : ℂ))))
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
          (volume.restrict (Ioi 0))) := by
    unfold complexFrullaniSegment
    fun_prop
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_uIoc]
      with s hs
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    have hclosed : s ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.1.le, hs.2⟩
    exact
      (complexLaplaceKernel_integrable
        (complexFrullaniSegment_re_pos hz hw hclosed)).const_mul
          (w - z)
  · have hsegment :
        Continuous (fun s : ℝ =>
          (complexFrullaniSegment z w s).re) := by
        unfold complexFrullaniSegment
        fun_prop
    have hnonzero :
        ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          (complexFrullaniSegment z w s).re ≠ 0 := by
      intro s hs
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
      exact (complexFrullaniSegment_re_pos hz hw hs).ne'
    have hcontinuous :
        ContinuousOn
          (fun s : ℝ =>
            ‖w - z‖ *
              (complexFrullaniSegment z w s).re⁻¹)
          (Set.uIcc (0 : ℝ) 1) :=
      continuousOn_const.mul
        (hsegment.continuousOn.inv₀ hnonzero)
    have hintegrable :
        Integrable
          (fun s : ℝ =>
            ‖w - z‖ *
              (complexFrullaniSegment z w s).re⁻¹)
          (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      intervalIntegrable_iff.mp
        (hcontinuous.intervalIntegrable)
    apply hintegrable.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc]
      with s hs
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    have hclosed : s ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.1.le, hs.2⟩
    exact (integral_norm_complexFrullaniSegment hz hw hclosed).symm

theorem complexFrullaniKernel_integrable
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    IntegrableOn (complexFrullaniKernel z w) (Ioi 0) := by
  have hproduct :=
    (complexFrullaniParameter_integrable hz hw).integral_prod_right
  apply hproduct.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change
    (∫ s in Set.uIoc (0 : ℝ) 1,
      (w - z) *
        Complex.exp
          (-complexFrullaniSegment z w s * (x : ℂ))) =
      complexFrullaniKernel z w x
  rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    ← intervalIntegral.integral_of_le
      (show (0 : ℝ) ≤ 1 by norm_num)]
  exact intervalIntegral_complexLaplaceSegment z w (ne_of_gt hx)

theorem intervalIntegral_complexFrullaniLogDerivative
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    (∫ s in (0 : ℝ)..1,
      (w - z) * (complexFrullaniSegment z w s)⁻¹) =
      Complex.log w - Complex.log z := by
  have hsegment :
      Continuous (fun s : ℝ => complexFrullaniSegment z w s) := by
    unfold complexFrullaniSegment
    fun_prop
  have hnonzero :
      ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        complexFrullaniSegment z w s ≠ 0 := by
    intro s hs
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    exact ne_of_apply_ne Complex.re
      (complexFrullaniSegment_re_pos hz hw hs).ne'
  have hcontinuous :
      ContinuousOn
        (fun s : ℝ =>
          (w - z) * (complexFrullaniSegment z w s)⁻¹)
        (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.mul
      (hsegment.continuousOn.inv₀ hnonzero)
  have hderiv (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt
        (fun r : ℝ => Complex.log (complexFrullaniSegment z w r))
        ((w - z) * (complexFrullaniSegment z w s)⁻¹) s := by
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    have hslit :
        complexFrullaniSegment z w s ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr
        (Or.inl (complexFrullaniSegment_re_pos hz hw hs))
    simpa [div_eq_mul_inv] using!
      (complexFrullaniSegment_hasDerivAt z w s).clog_real hslit
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcontinuous.intervalIntegrable]
  simp [complexFrullaniSegment]

theorem integral_complexFrullaniKernel
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    (∫ x : ℝ in Ioi 0, complexFrullaniKernel z w x) =
      Complex.log w - Complex.log z := by
  calc
    (∫ x : ℝ in Ioi 0, complexFrullaniKernel z w x) =
      ∫ x : ℝ in Ioi 0,
        ∫ s in (0 : ℝ)..1,
          (w - z) *
            Complex.exp
              (-complexFrullaniSegment z w s * (x : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact
        (intervalIntegral_complexLaplaceSegment z w
          (ne_of_gt hx)).symm
    _ = ∫ s in (0 : ℝ)..1,
          ∫ x : ℝ in Ioi 0,
            (w - z) *
              Complex.exp
                (-complexFrullaniSegment z w s * (x : ℂ)) :=
      (intervalIntegral_integral_swap
        (complexFrullaniParameter_integrable hz hw)).symm
    _ = ∫ s in (0 : ℝ)..1,
          (w - z) * (complexFrullaniSegment z w s)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
      change
        (∫ x : ℝ in Ioi 0,
          (w - z) *
            Complex.exp
              (-complexFrullaniSegment z w s * (x : ℂ))) =
          (w - z) * (complexFrullaniSegment z w s)⁻¹
      rw [integral_const_mul,
        integral_complexLaplaceKernel
          (complexFrullaniSegment_re_pos hz hw hs)]
    _ = Complex.log w - Complex.log z :=
      intervalIntegral_complexFrullaniLogDerivative hz hw

theorem complexFrullaniShiftKernel_norm_le_exp
    (z : ℂ) {s x : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : 0 < x) :
    ‖complexFrullaniKernel (z + (s : ℂ)) 1 x‖ ≤
      (‖(1 : ℂ) - z‖ + 1) *
        Real.exp (-(min z.re 1) * x) := by
  have hnorm :
      ‖(1 : ℂ) - (z + (s : ℂ))‖ ≤
        ‖(1 : ℂ) - z‖ + 1 := by
    calc
      ‖(1 : ℂ) - (z + (s : ℂ))‖ =
          ‖((1 : ℂ) - z) - (s : ℂ)‖ := by
            congr 1
            ring
      _ ≤ ‖(1 : ℂ) - z‖ + ‖(s : ℂ)‖ :=
        norm_sub_le _ _
      _ ≤ ‖(1 : ℂ) - z‖ + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
        linarith [hs.2]
  have hmin :
      min z.re 1 ≤
        min (z + (s : ℂ)).re (1 : ℂ).re := by
    apply le_min
    · simp only [Complex.add_re, Complex.ofReal_re]
      linarith [min_le_left z.re (1 : ℝ), hs.1]
    · exact min_le_right z.re (1 : ℝ)
  calc
    ‖complexFrullaniKernel (z + (s : ℂ)) 1 x‖ ≤
      ‖(1 : ℂ) - (z + (s : ℂ))‖ *
        Real.exp
          (-(min (z + (s : ℂ)).re (1 : ℂ).re) * x) :=
      complexFrullaniKernel_norm_le_exp (z + (s : ℂ)) 1 hx
    _ ≤ (‖(1 : ℂ) - z‖ + 1) *
        Real.exp
          (-(min (z + (s : ℂ)).re (1 : ℂ).re) * x) :=
      mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
    _ ≤ (‖(1 : ℂ) - z‖ + 1) *
        Real.exp (-(min z.re 1) * x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith

theorem complexFrullaniShiftParameter_integrable
    {z : ℂ} (hz : 0 < z.re) :
    Integrable
      (Function.uncurry (fun s x : ℝ =>
        complexFrullaniKernel (z + (s : ℂ)) 1 x))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
        (volume.restrict (Ioi 0))) := by
  have hm : 0 < min z.re 1 :=
    lt_min hz (by norm_num)
  let C : ℝ := ‖(1 : ℂ) - z‖ + 1
  have hC : 0 ≤ C := by
    try dsimp [C]
    positivity
  have hmeas :
      AEStronglyMeasurable
        (Function.uncurry (fun s x : ℝ =>
          complexFrullaniKernel (z + (s : ℂ)) 1 x))
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
          (volume.restrict (Ioi 0))) := by
    change
      AEStronglyMeasurable
        (fun p : ℝ × ℝ =>
          (Complex.exp (-(z + (p.1 : ℂ)) * (p.2 : ℂ)) -
            Complex.exp (-(1 : ℂ) * (p.2 : ℂ))) /
              (p.2 : ℂ))
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
          (volume.restrict (Ioi 0)))
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_uIoc]
      with s hs
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    have hspositive : 0 < (z + (s : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [hs.1]
    change
      IntegrableOn
        (complexFrullaniKernel (z + (s : ℂ)) 1)
        (Ioi 0)
    exact complexFrullaniKernel_integrable
      hspositive (by norm_num : 0 < (1 : ℂ).re)
  · have hconstant :
        Integrable (fun _ : ℝ => C * (min z.re 1)⁻¹)
          (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      intervalIntegrable_iff.mp
        (continuous_const.intervalIntegrable (a := (0 : ℝ))
          (b := 1))
    apply hconstant.mono'
    · simpa only [Function.uncurry_apply_pair] using!
        hmeas.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_uIoc]
      with s hs
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    have hclosed : s ∈ Icc (0 : ℝ) 1 :=
      ⟨hs.1.le, hs.2⟩
    have hspositive : 0 < (z + (s : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [hs.1]
    have hkernel :=
      complexFrullaniKernel_integrable
        hspositive (by norm_num : 0 < (1 : ℂ).re)
    have hmajor :
        IntegrableOn
          (fun x : ℝ =>
            C * Real.exp (-(min z.re 1) * x))
          (Ioi 0) :=
      (laplaceKernel_integrable hm).const_mul C
    change
      ‖∫ x : ℝ in Ioi 0,
        ‖complexFrullaniKernel (z + (s : ℂ)) 1 x‖‖ ≤
          C * (min z.re 1)⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg
      (integral_nonneg fun x => norm_nonneg
        (complexFrullaniKernel (z + (s : ℂ)) 1 x))]
    calc
      (∫ x : ℝ in Ioi 0,
        ‖complexFrullaniKernel (z + (s : ℂ)) 1 x‖) ≤
          ∫ x : ℝ in Ioi 0,
            C * Real.exp (-(min z.re 1) * x) := by
        apply integral_mono_ae hkernel.norm hmajor
        filter_upwards [ae_restrict_mem measurableSet_Ioi]
          with x hx
        change
          ‖complexFrullaniKernel (z + (s : ℂ)) 1 x‖ ≤
            C * Real.exp (-(min z.re 1) * x)
        exact complexFrullaniShiftKernel_norm_le_exp z
          hclosed hx
      _ = C * (min z.re 1)⁻¹ := by
        rw [integral_const_mul, integral_laplaceKernel hm]

def complexWallisPhaseKernel (z : ℂ) (x : ℝ) : ℂ :=
  ((1 - Complex.exp (-(x : ℂ))) *
      Complex.exp (-z * (x : ℂ)) -
    (x : ℂ) * Complex.exp (-(x : ℂ))) /
      (x : ℂ) ^ 2

theorem intervalIntegral_complexFrullaniShift
    (z : ℂ) {x : ℝ} (hx : x ≠ 0) :
    (∫ s in (0 : ℝ)..1,
      complexFrullaniKernel (z + (s : ℂ)) 1 x) =
      complexWallisPhaseKernel z x := by
  have hxc : (x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hx
  have hfirst :
      (∫ s in (0 : ℝ)..1,
        Complex.exp (-(z + (s : ℂ)) * (x : ℂ))) =
        complexFrullaniKernel z (z + 1) x := by
    convert!
      intervalIntegral_complexLaplaceSegment z (z + 1) hx
      using 1
    apply intervalIntegral.integral_congr
    intro s _
    unfold complexFrullaniSegment
    push_cast
    ring_nf
  have hfirstContinuous :
      Continuous
        (fun s : ℝ =>
          Complex.exp (-(z + (s : ℂ)) * (x : ℂ))) := by
    fun_prop
  have hconstantContinuous :
      Continuous
        (fun _ : ℝ => Complex.exp (-(x : ℂ))) :=
    continuous_const
  have hexponential :
      Complex.exp (-(z + 1) * (x : ℂ)) =
        Complex.exp (-z * (x : ℂ)) *
          Complex.exp (-(x : ℂ)) := by
    rw [show -(z + 1) * (x : ℂ) =
      -z * (x : ℂ) + -(x : ℂ) by ring,
      Complex.exp_add]
  unfold complexFrullaniKernel
  simp only [neg_one_mul]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (hfirstContinuous.intervalIntegrable 0 1)
      (hconstantContinuous.intervalIntegrable 0 1),
    hfirst, intervalIntegral.integral_const]
  unfold complexFrullaniKernel complexWallisPhaseKernel
  simp only [sub_zero, one_smul]
  rw [hexponential]
  field_simp [hxc]

theorem complexWallisPhaseKernel_integrable
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (complexWallisPhaseKernel z) (Ioi 0) := by
  have hproduct :=
    (complexFrullaniShiftParameter_integrable hz).integral_prod_right
  apply hproduct.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change
    (∫ s in Set.uIoc (0 : ℝ) 1,
      complexFrullaniKernel (z + (s : ℂ)) 1 x) =
      complexWallisPhaseKernel z x
  rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    ← intervalIntegral.integral_of_le
      (show (0 : ℝ) ≤ 1 by norm_num)]
  exact intervalIntegral_complexFrullaniShift z hx.ne'

theorem complexWallisTranslatedSegment_hasDerivAt
    (z : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => z + (r : ℂ)) (1 : ℂ) s := by
  have hreal :
      HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := by
    simpa using! Complex.ofRealCLM.hasDerivAt
  simpa using! hreal.const_add z

theorem complexWallisLogPrimitive_hasDerivAt
    {z : ℂ} (hz : 0 < z.re)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ =>
        (z + (r : ℂ)) * Complex.log (z + (r : ℂ)) -
          (z + (r : ℂ)))
      (Complex.log (z + (s : ℂ))) s := by
  have hline := complexWallisTranslatedSegment_hasDerivAt z s
  have hpositive : 0 < (z + (s : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [hs.1]
  have hslit : z + (s : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hpositive)
  have hnonzero : z + (s : ℂ) ≠ 0 :=
    Complex.slitPlane_ne_zero hslit
  have hlog := hline.clog_real hslit
  convert! (hline.mul hlog).sub hline using 1
  simp [div_eq_mul_inv, hnonzero]

theorem intervalIntegral_complexWallisLog
    {z : ℂ} (hz : 0 < z.re) :
    (∫ s in (0 : ℝ)..1,
      Complex.log (z + (s : ℂ))) =
      (z + 1) * Complex.log (z + 1) -
        z * Complex.log z - 1 := by
  have hline : Continuous (fun s : ℝ => z + (s : ℂ)) := by
    fun_prop
  have hlog :
      ContinuousOn
        (fun s : ℝ => Complex.log (z + (s : ℂ)))
        (Set.uIcc (0 : ℝ) 1) := by
    apply hline.continuousOn.clog
    intro s hs
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [hs.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => by
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
      exact complexWallisLogPrimitive_hasDerivAt hz s hs)
    hlog.intervalIntegrable]
  push_cast
  simp only [add_zero]
  ring

theorem integral_complexWallisPhaseKernel
    {z : ℂ} (hz : 0 < z.re) :
    (∫ x : ℝ in Ioi 0, complexWallisPhaseKernel z x) =
      1 + z * Complex.log z -
        (z + 1) * Complex.log (z + 1) := by
  calc
    (∫ x : ℝ in Ioi 0, complexWallisPhaseKernel z x) =
      ∫ x : ℝ in Ioi 0,
        ∫ s in (0 : ℝ)..1,
          complexFrullaniKernel (z + (s : ℂ)) 1 x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact
        (intervalIntegral_complexFrullaniShift z hx.ne').symm
    _ = ∫ s in (0 : ℝ)..1,
          ∫ x : ℝ in Ioi 0,
            complexFrullaniKernel (z + (s : ℂ)) 1 x :=
      (intervalIntegral_integral_swap
        (complexFrullaniShiftParameter_integrable hz)).symm
    _ = ∫ s in (0 : ℝ)..1,
          -Complex.log (z + (s : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hs
      have hspositive : 0 < (z + (s : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith [hs.1]
      change
        (∫ x : ℝ in Ioi 0,
          complexFrullaniKernel (z + (s : ℂ)) 1 x) =
          -Complex.log (z + (s : ℂ))
      rw [integral_complexFrullaniKernel
        hspositive (by norm_num : 0 < (1 : ℂ).re)]
      simp
    _ = -(∫ s in (0 : ℝ)..1,
          Complex.log (z + (s : ℂ))) := by
      rw [intervalIntegral.integral_neg]
    _ = 1 + z * Complex.log z -
        (z + 1) * Complex.log (z + 1) := by
      rw [intervalIntegral_complexWallisLog hz]
      ring

end

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

def stripNormalizedPoissonKernel (σ T : ℝ) : ℝ :=
  stripPoissonKernel σ T / stripBottomMass σ

def stripNormalizedPoissonExtension (σ T : ℝ) : ℝ :=
  (Real.pi / 4) *
    Real.sinc (Real.pi * (1 - σ) / 2) /
      (Real.cosh (Real.pi * T / 2) +
        Real.cos (Real.pi * (1 - σ) / 2))

def limitingStripPoissonDensity (T : ℝ) : ℝ :=
  Real.pi /
    (4 * (Real.cosh (Real.pi * T / 2) + 1))

theorem stripAngle_eq_pi_sub (σ : ℝ) :
    stripAngle σ =
      Real.pi - Real.pi * (1 - σ) / 2 := by
  unfold stripAngle
  ring

theorem stripNormalizedPoissonKernel_eq_extension
    {σ : ℝ} (_hbelow : -1 < σ) (habove : σ < 1) (T : ℝ) :
    stripNormalizedPoissonKernel σ T =
      stripNormalizedPoissonExtension σ T := by
  have hsmall : Real.pi * (1 - σ) / 2 ≠ 0 := by
    exact ne_of_gt (div_pos (mul_pos Real.pi_pos (sub_pos.mpr habove))
      (by norm_num))
  have hmass : 1 - σ ≠ 0 := (sub_pos.mpr habove).ne'
  have hden :
      Real.cosh (Real.pi * T / 2) +
        Real.cos (Real.pi * (1 - σ) / 2) ≠ 0 := by
    have hangle := stripAngle_mem_Ioo _hbelow habove
    have horiginal :
        0 < Real.cosh (Real.pi * T / 2) -
          Real.cos (stripAngle σ) := by
      have hcos : Real.cos (stripAngle σ) < 1 := by
        have h := Real.cos_lt_cos_of_nonneg_of_le_pi
          (x := 0) (y := stripAngle σ)
          (by norm_num) hangle.2.le hangle.1
        simpa using! h
      linarith [Real.one_le_cosh (Real.pi * T / 2)]
    rw [stripAngle_eq_pi_sub, Real.cos_pi_sub] at horiginal
    have hpositive :
        0 < Real.cosh (Real.pi * T / 2) +
          Real.cos (Real.pi * (1 - σ) / 2) := by
      simpa only [sub_neg_eq_add] using! horiginal
    exact hpositive.ne'
  unfold stripNormalizedPoissonKernel stripPoissonKernel
    stripBottomMass stripNormalizedPoissonExtension
  rw [stripAngle_eq_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.sinc_of_ne_zero hsmall]
  field_simp [hmass, hsmall, hden, Real.pi_ne_zero]; ring

theorem stripNormalizedPoissonExtension_one (T : ℝ) :
    stripNormalizedPoissonExtension 1 T =
      limitingStripPoissonDensity T := by
  have hden : Real.cosh (Real.pi * T / 2) + 1 ≠ 0 := by
    linarith [Real.one_le_cosh (Real.pi * T / 2)]
  unfold stripNormalizedPoissonExtension limitingStripPoissonDensity
  simp only [sub_self, mul_zero, zero_div, Real.sinc_zero,
    Real.cos_zero, mul_one]
  field_simp [hden]

theorem stripNormalizedPoissonExtension_continuousAt_one (T : ℝ) :
    ContinuousAt (fun σ : ℝ => stripNormalizedPoissonExtension σ T)
      1 := by
  unfold stripNormalizedPoissonExtension
  have hangle : Continuous
      (fun σ : ℝ => Real.pi * (1 - σ) / 2) := by
    fun_prop
  have hden :
      Real.cosh (Real.pi * T / 2) +
        Real.cos (Real.pi * (1 - (1 : ℝ)) / 2) ≠ 0 := by
    simp only [sub_self, mul_zero, zero_div, Real.cos_zero]
    have hcosh := Real.one_le_cosh (Real.pi * T / 2)
    linarith
  exact
    ((continuous_const.mul
      (Real.continuous_sinc.comp hangle)).continuousAt.div
        ((continuous_const.add
          (Real.continuous_cos.comp hangle)).continuousAt) hden)

theorem tendsto_stripNormalizedPoissonKernel (T : ℝ) :
    Tendsto (fun σ : ℝ => stripNormalizedPoissonKernel σ T)
      (𝓝[<] 1) (𝓝 (limitingStripPoissonDensity T)) := by
  have hpos : ∀ᶠ σ : ℝ in 𝓝[<] (1 : ℝ), 0 < σ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))
  have hlt : ∀ᶠ σ : ℝ in 𝓝[<] (1 : ℝ), σ < 1 :=
    self_mem_nhdsWithin
  have heq :
      (fun σ : ℝ => stripNormalizedPoissonKernel σ T) =ᶠ[𝓝[<] 1]
        (fun σ : ℝ => stripNormalizedPoissonExtension σ T) := by
    filter_upwards [hpos, hlt] with σ hσpos hσlt
    exact stripNormalizedPoissonKernel_eq_extension
      (by linarith) hσlt T
  have hext :
      Tendsto (fun σ : ℝ => stripNormalizedPoissonExtension σ T)
        (𝓝[<] 1) (𝓝 (limitingStripPoissonDensity T)) := by
    rw [← stripNormalizedPoissonExtension_one T]
    exact (stripNormalizedPoissonExtension_continuousAt_one T).tendsto.mono_left
      nhdsWithin_le_nhds
  exact hext.congr' heq.symm

theorem stripNormalizedPoissonKernel_integrable
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1) :
    Integrable (stripNormalizedPoissonKernel σ) := by
  unfold stripNormalizedPoissonKernel
  exact (stripPoissonKernel_integrable hbelow habove).div_const _

def stripPoissonExponentialMajorant (T : ℝ) : ℝ :=
  (Real.pi / 2) *
    Real.exp (-(Real.pi / 2) * |T|)

theorem inv_cosh_le_two_exp_neg_abs (u : ℝ) :
    (Real.cosh u)⁻¹ ≤ 2 * Real.exp (-|u|) := by
  have hhalf : Real.exp |u| / 2 ≤ Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have hpositive := (Real.exp_pos (-|u|)).le
    linarith
  rw [← one_div, div_le_iff₀ (Real.cosh_pos u)]
  calc
    (1 : ℝ) =
        (2 * Real.exp (-|u|)) * (Real.exp |u| / 2) := by
      calc
        (1 : ℝ) = Real.exp (-|u|) * Real.exp |u| := by
          rw [← Real.exp_add]
          simp
        _ = (2 * Real.exp (-|u|)) * (Real.exp |u| / 2) := by
          ring
    _ ≤ (2 * Real.exp (-|u|)) * Real.cosh u :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)

theorem stripNormalizedPoissonExtension_le_majorant
    {σ : ℝ} (hzero : 0 ≤ σ) (hone : σ ≤ 1) (T : ℝ) :
    0 ≤ stripNormalizedPoissonExtension σ T ∧
      stripNormalizedPoissonExtension σ T ≤
        stripPoissonExponentialMajorant T := by
  let u : ℝ := Real.pi * T / 2
  let q : ℝ := Real.pi * (1 - σ) / 2
  have hqzero : 0 ≤ q := by
    try dsimp [q]
    exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hone))
      (by norm_num)
  have hqlarge : q ≤ Real.pi / 2 := by
    try dsimp [q]
    nlinarith [mul_nonneg Real.pi_pos.le hzero]
  have hqpi : q ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hcos : 0 ≤ Real.cos q :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hqlarge⟩
  have hsinc : 0 ≤ Real.sinc q := by
    by_cases hq : q = 0
    · simp [hq]
    · rw [Real.sinc_of_ne_zero hq]
      exact div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hqzero hqpi) hqzero
  have hden : 0 < Real.cosh u + Real.cos q :=
    add_pos_of_pos_of_nonneg (Real.cosh_pos u) hcos
  have hcoefficient : 0 < Real.pi / 4 :=
    div_pos Real.pi_pos (by norm_num)
  have habsu : |u| = (Real.pi / 2) * |T| := by
    try dsimp [u]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
    ring
  constructor
  · unfold stripNormalizedPoissonExtension
    change 0 ≤ (Real.pi / 4) * Real.sinc q /
      (Real.cosh u + Real.cos q)
    exact div_nonneg (mul_nonneg hcoefficient.le hsinc) hden.le
  · unfold stripNormalizedPoissonExtension
      stripPoissonExponentialMajorant
    change
      (Real.pi / 4) * Real.sinc q /
        (Real.cosh u + Real.cos q) ≤
          (Real.pi / 2) *
            Real.exp (-(Real.pi / 2) * |T|)
    calc
      (Real.pi / 4) * Real.sinc q /
          (Real.cosh u + Real.cos q) ≤
        (Real.pi / 4) * 1 / Real.cosh u := by
          gcongr
          · exact Real.sinc_le_one q
          · exact le_add_of_nonneg_right hcos
      _ = (Real.pi / 4) * (Real.cosh u)⁻¹ := by
        simp [div_eq_mul_inv]
      _ ≤ (Real.pi / 4) * (2 * Real.exp (-|u|)) :=
        mul_le_mul_of_nonneg_left
          (inv_cosh_le_two_exp_neg_abs u) hcoefficient.le
      _ = (Real.pi / 2) *
          Real.exp (-(Real.pi / 2) * |T|) := by
        rw [habsu]
        ring_nf

theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun T : ℝ => Real.exp (-a * |T|)) := by
  have hright :
      IntegrableOn (fun T : ℝ => Real.exp (-a * |T|))
        (Ioi (0 : ℝ)) := by
    have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
    apply h.congr_fun _ measurableSet_Ioi
    intro T hT
    change Real.exp (-a * T) = Real.exp (-a * |T|)
    rw [abs_of_pos hT]
  have hleft :
      IntegrableOn (fun T : ℝ => Real.exp (-a * |T|))
        (Iio (0 : ℝ)) := by
    have h := (integrableOn_exp_mul_Iic ha 0).mono_set
      (show Iio (0 : ℝ) ⊆ Iic (0 : ℝ) from
        fun _ hT => (mem_Iio.mp hT).le)
    apply h.congr_fun _ measurableSet_Iio
    intro T hT
    change Real.exp (a * T) = Real.exp (-a * |T|)
    rw [abs_of_neg hT]
    congr 1
    ring
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hleft, hright⟩

theorem stripPoissonExponentialMajorant_integrable :
    Integrable stripPoissonExponentialMajorant := by
  exact
    (integrable_exp_neg_mul_abs
      (half_pos Real.pi_pos)).const_mul (Real.pi / 2)

theorem integrable_abs_pow_mul_exp_neg_mul_abs
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable
      (fun T : ℝ => |T| ^ n * Real.exp (-a * |T|)) := by
  have hbase :
      IntegrableOn
        (fun T : ℝ => T ^ n * Real.exp (-a * T))
        (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (n : ℝ)) (b := a)
      (by exact_mod_cast (show (-(1 : ℤ) < (n : ℤ)) by omega))
      (by norm_num) ha
    simpa [Real.rpow_natCast, Real.rpow_one] using! h
  have hright :
      IntegrableOn
        (fun T : ℝ => |T| ^ n * Real.exp (-a * |T|))
        (Ioi (0 : ℝ)) := by
    apply hbase.congr_fun _ measurableSet_Ioi
    intro T hT
    change T ^ n * Real.exp (-a * T) =
      |T| ^ n * Real.exp (-a * |T|)
    rw [abs_of_pos hT]
  have hreflected :
      IntegrableOn
        ((fun T : ℝ => |T| ^ n * Real.exp (-a * |T|)) ∘
          (fun T : ℝ => -T))
        ((fun T : ℝ => -T) ⁻¹' Iio (0 : ℝ)) := by
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero,
      abs_neg] using! hright
  have hleft :
      IntegrableOn
        (fun T : ℝ => |T| ^ n * Real.exp (-a * |T|))
        (Iio (0 : ℝ)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hreflected
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hleft, hright⟩

theorem limitingStripPoissonDensity_integrable :
    Integrable limitingStripPoissonDensity := by
  have hcontinuous : Continuous limitingStripPoissonDensity := by
    unfold limitingStripPoissonDensity
    refine Continuous.div continuous_const (g := fun T : ℝ =>
      4 * (Real.cosh (Real.pi * T / 2) + 1)) (by fun_prop) ?_
    intro T
    have hcosh := Real.one_le_cosh (Real.pi * T / 2)
    positivity
  apply stripPoissonExponentialMajorant_integrable.mono'
    hcontinuous.aestronglyMeasurable
  filter_upwards [] with T
  have h := stripNormalizedPoissonExtension_le_majorant
    (σ := (1 : ℝ)) (by norm_num) (by norm_num) T
  rw [stripNormalizedPoissonExtension_one] at h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

def poissonLogistic (u : ℝ) : ℝ :=
  Real.exp (Real.pi * u) /
    (1 + Real.exp (Real.pi * u))

def poissonLogisticDensity (u : ℝ) : ℝ :=
  Real.pi * Real.exp (Real.pi * u) /
    (1 + Real.exp (Real.pi * u)) ^ 2

theorem poissonLogisticDensity_eq_limitingStripPoissonDensity
    (u : ℝ) :
    poissonLogisticDensity u =
      2 * limitingStripPoissonDensity (2 * u) := by
  have he : Real.exp (Real.pi * u) ≠ 0 :=
    (Real.exp_pos _).ne'
  unfold poissonLogisticDensity limitingStripPoissonDensity
  have harg : Real.pi * (2 * u) / 2 = Real.pi * u := by
    ring
  rw [harg, Real.cosh_eq, Real.exp_neg]
  field_simp [he]; ring

theorem poissonLogistic_image_univ :
    poissonLogistic '' (Set.univ : Set ℝ) = Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨u, _, rfl⟩
    have he : 0 < Real.exp (Real.pi * u) := Real.exp_pos _
    unfold poissonLogistic
    constructor
    · positivity
    · apply (div_lt_one (by positivity)).2
      linarith
  · intro hx
    have hratio : 0 < x / (1 - x) :=
      div_pos hx.1 (sub_pos.mpr hx.2)
    refine ⟨Real.log (x / (1 - x)) / Real.pi,
      Set.mem_univ _, ?_⟩
    unfold poissonLogistic
    rw [mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.exp_log hratio]
    field_simp [(sub_pos.mpr hx.2).ne']
    ring

theorem poissonLogistic_hasDerivAt (u : ℝ) :
    HasDerivAt poissonLogistic (poissonLogisticDensity u) u := by
  have he :=
    (Real.hasDerivAt_exp (Real.pi * u)).comp u
      ((hasDerivAt_id u).const_mul Real.pi)
  have hden : 1 + Real.exp (Real.pi * u) ≠ 0 := by
    positivity
  have hquot := he.div ((hasDerivAt_const u 1).add he) hden
  convert! hquot using 1
  unfold poissonLogisticDensity
  simp only [Function.comp_apply, Pi.add_apply, mul_one, zero_add]
  field_simp [hden]
  ring

theorem poissonLogistic_injective :
    Function.Injective poissonLogistic := by
  intro u v huv
  have heu : 1 + Real.exp (Real.pi * u) ≠ 0 := by positivity
  have hev : 1 + Real.exp (Real.pi * v) ≠ 0 := by positivity
  unfold poissonLogistic at huv
  have hexp :
      Real.exp (Real.pi * u) = Real.exp (Real.pi * v) := by
    apply (div_eq_div_iff heu hev).mp at huv
    nlinarith
  have harg : Real.pi * u = Real.pi * v :=
    Real.exp_injective hexp
  exact mul_left_cancel₀ Real.pi_ne_zero harg

theorem poissonLogistic_mem_Ioo (u : ℝ) :
    poissonLogistic u ∈ Ioo (0 : ℝ) 1 := by
  rw [← poissonLogistic_image_univ]
  exact ⟨u, Set.mem_univ _, rfl⟩

theorem poissonLogistic_odds (u : ℝ) :
    poissonLogistic u / (1 - poissonLogistic u) =
      Real.exp (Real.pi * u) := by
  have hden : 1 + Real.exp (Real.pi * u) ≠ 0 := by
    positivity
  unfold poissonLogistic
  field_simp [hden]
  ring

theorem poissonLogistic_cpow_ratio (u : ℝ) (w : ℂ) :
    ((poissonLogistic u : ℝ) : ℂ) ^ w *
        (((1 - poissonLogistic u : ℝ) : ℂ) ^ (-w)) =
      Complex.exp (((Real.pi * u : ℝ) : ℂ) * w) := by
  have hx := poissonLogistic_mem_Ioo u
  have hfirst : (poissonLogistic u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hx.1)
  have hsecond : ((1 - poissonLogistic u : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (sub_pos.mpr hx.2))
  have hlog :
      Real.log (poissonLogistic u) -
        Real.log (1 - poissonLogistic u) =
          Real.pi * u := by
    rw [← Real.log_div (ne_of_gt hx.1)
      (ne_of_gt (sub_pos.mpr hx.2)),
      poissonLogistic_odds, Real.log_exp]
  rw [Complex.cpow_def_of_ne_zero hfirst,
    Complex.cpow_def_of_ne_zero hsecond, ← Complex.exp_add,
    ← Complex.ofReal_log hx.1.le,
    ← Complex.ofReal_log (sub_pos.mpr hx.2).le]
  congr 1
  calc
    ((Real.log (poissonLogistic u) : ℝ) : ℂ) * w +
        ((Real.log (1 - poissonLogistic u) : ℝ) : ℂ) * (-w) =
      ((Real.log (poissonLogistic u) -
        Real.log (1 - poissonLogistic u) : ℝ) : ℂ) * w := by
          push_cast
          ring
    _ = ((Real.pi * u : ℝ) : ℂ) * w := by
      rw [hlog]

theorem integral_poissonLogistic_change_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ x : ℝ in Ioo 0 1, f x) =
      ∫ u : ℝ, poissonLogisticDensity u •
        f (poissonLogistic u) := by
  have hderiv :
      ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt poissonLogistic
          (poissonLogisticDensity x) Set.univ x := by
    intro x _
    exact (poissonLogistic_hasDerivAt x).hasDerivWithinAt
  have hpositive (u : ℝ) : 0 < poissonLogisticDensity u := by
    unfold poissonLogisticDensity
    positivity
  have hrange :
      Set.range poissonLogistic = Ioo (0 : ℝ) 1 := by
    simpa only [Set.image_univ] using! poissonLogistic_image_univ
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := poissonLogistic) (f' := poissonLogisticDensity)
    MeasurableSet.univ hderiv
    poissonLogistic_injective.injOn f
  simpa [hrange,
    abs_of_pos (hpositive _)] using! h

theorem poissonLogisticDensity_integrable :
    Integrable poissonLogisticDensity := by
  have hscaled :=
    limitingStripPoissonDensity_integrable.comp_mul_left'
      (by norm_num : (2 : ℝ) ≠ 0)
  apply (hscaled.const_mul (2 : ℝ)).congr
  filter_upwards [] with u
  exact (poissonLogisticDensity_eq_limitingStripPoissonDensity u).symm

theorem integral_poissonLogisticDensity :
    (∫ u : ℝ, poissonLogisticDensity u) = 1 := by
  have h := integral_poissonLogistic_change_Ioo
    (fun _ : ℝ => (1 : ℝ))
  simpa [smul_eq_mul] using! h.symm

theorem poissonLogistic_betaIntegral (w : ℂ) :
    Complex.betaIntegral (1 + w) (1 - w) =
      ∫ u : ℝ,
        (poissonLogisticDensity u : ℂ) *
          Complex.exp (((Real.pi * u : ℝ) : ℂ) * w) := by
  calc
    Complex.betaIntegral (1 + w) (1 - w) =
        ∫ x : ℝ in Ioo 0 1,
          (x : ℂ) ^ w *
            (((1 - x : ℝ) : ℂ) ^ (-w)) := by
      unfold Complex.betaIntegral
      rw [intervalIntegral.integral_of_le
        (show (0 : ℝ) ≤ 1 by norm_num),
        integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x _
      push_cast
      congr 1 <;> ring_nf
    _ = ∫ u : ℝ,
        poissonLogisticDensity u •
          (((poissonLogistic u : ℝ) : ℂ) ^ w *
            (((1 - poissonLogistic u : ℝ) : ℂ) ^ (-w))) :=
      integral_poissonLogistic_change_Ioo
        (fun x : ℝ =>
          (x : ℂ) ^ w * (((1 - x : ℝ) : ℂ) ^ (-w)))
    _ = ∫ u : ℝ,
        (poissonLogisticDensity u : ℂ) *
          Complex.exp (((Real.pi * u : ℝ) : ℂ) * w) := by
      apply integral_congr_ae
      filter_upwards [] with u
      change
        (poissonLogisticDensity u : ℂ) *
            (((poissonLogistic u : ℝ) : ℂ) ^ w *
              (((1 - poissonLogistic u : ℝ) : ℂ) ^ (-w))) =
          (poissonLogisticDensity u : ℂ) *
            Complex.exp (((Real.pi * u : ℝ) : ℂ) * w)
      rw [poissonLogistic_cpow_ratio]

theorem gamma_one_add_imaginary_mul_gamma_one_sub
    {x : ℝ} (hx : x ≠ 0) :
    Complex.Gamma (1 + Complex.I * (x : ℂ)) *
        Complex.Gamma (1 - Complex.I * (x : ℂ)) =
      ((Real.pi * x / Real.sinh (Real.pi * x) : ℝ) : ℂ) := by
  let z : ℂ := Complex.I * (x : ℂ)
  have hz : z ≠ 0 := by
    try dsimp [z]
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hx)
  have hnegz : -z ≠ 0 := neg_ne_zero.mpr hz
  have hplus :
      Complex.Gamma (1 + z) = z * Complex.Gamma z := by
    convert! Complex.Gamma_add_one z hz using 1; ring_nf
  have hminus :
      Complex.Gamma (1 - z) =
        (-z) * Complex.Gamma (-z) := by
    convert! Complex.Gamma_add_one (-z) hnegz using 1; ring_nf
  have hconjarg : -z = starRingEnd ℂ z := by
    try dsimp [z]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hgammaprod :
      Complex.Gamma z * Complex.Gamma (-z) =
        (‖Complex.Gamma z‖ ^ 2 : ℝ) := by
    rw [hconjarg, Complex.Gamma_conj, mul_comm,
      ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  have hsinh : Real.sinh (Real.pi * x) ≠ 0 :=
    Real.sinh_ne_zero.mpr
      (mul_ne_zero Real.pi_ne_zero hx)
  change Complex.Gamma (1 + z) *
    Complex.Gamma (1 - z) = _
  rw [hplus, hminus]
  calc
    (z * Complex.Gamma z) *
        ((-z) * Complex.Gamma (-z)) =
      ((x ^ 2 : ℝ) : ℂ) *
        (Complex.Gamma z * Complex.Gamma (-z)) := by
          try dsimp [z]
          ring_nf
          simp [Complex.I_sq]
          ring
    _ = ((x ^ 2 * ‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hgammaprod]
      push_cast
      ring
    _ = ((Real.pi * x / Real.sinh (Real.pi * x) : ℝ) : ℂ) := by
      try dsimp [z]
      rw [norm_gamma_imaginary_sq hx]
      congr 1
      field_simp [hx, hsinh]

theorem poissonLogistic_characteristic_of_ne_zero
    {t : ℝ} (ht : t ≠ 0) :
    (∫ u : ℝ,
      (poissonLogisticDensity u : ℂ) *
        Complex.exp
          (Complex.I * (t : ℂ) * (u : ℂ))) =
      ((t / Real.sinh t : ℝ) : ℂ) := by
  let x : ℝ := t / Real.pi
  have hx : x ≠ 0 := by
    try dsimp [x]
    exact div_ne_zero ht Real.pi_ne_zero
  let w : ℂ := Complex.I * (x : ℂ)
  have hwplus : 0 < (1 + w).re := by
    try dsimp [w]
    norm_num
  have hwminus : 0 < (1 - w).re := by
    try dsimp [w]
    norm_num
  have hphase (u : ℝ) :
      ((Real.pi * u : ℝ) : ℂ) * w =
        Complex.I * (t : ℂ) * (u : ℂ) := by
    try dsimp [w, x]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hbeta :
      Complex.betaIntegral (1 + w) (1 - w) =
        Complex.Gamma (1 + w) *
          Complex.Gamma (1 - w) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div
      (1 + w) (1 - w) hwplus hwminus]
    have hsum : (1 + w) + (1 - w) = (2 : ℂ) := by
      ring
    rw [hsum]
    norm_num
  have hscale : Real.pi * x = t := by
    try dsimp [x]
    field_simp [Real.pi_ne_zero]
  calc
    (∫ u : ℝ,
      (poissonLogisticDensity u : ℂ) *
        Complex.exp
          (Complex.I * (t : ℂ) * (u : ℂ))) =
        Complex.betaIntegral (1 + w) (1 - w) := by
      rw [poissonLogistic_betaIntegral w]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [hphase]
    _ = Complex.Gamma (1 + w) *
          Complex.Gamma (1 - w) := hbeta
    _ = ((Real.pi * x / Real.sinh (Real.pi * x) : ℝ) : ℂ) := by
      exact gamma_one_add_imaginary_mul_gamma_one_sub hx
    _ = ((t / Real.sinh t : ℝ) : ℂ) := by
      rw [hscale]

theorem poissonLogistic_characteristic (t : ℝ) :
    (∫ u : ℝ,
      (poissonLogisticDensity u : ℂ) *
        Complex.exp
          (Complex.I * (t : ℂ) * (u : ℂ))) =
      if t = 0 then 1 else
        ((t / Real.sinh t : ℝ) : ℂ) := by
  by_cases ht : t = 0
  · subst t
    simp only [Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, ↓reduceIte]
    let m : ℝ := ∫ u : ℝ, poissonLogisticDensity u
    have hm : m = 1 := integral_poissonLogisticDensity
    calc
      (∫ u : ℝ, (poissonLogisticDensity u : ℂ)) =
          (m : ℂ) := by
        try dsimp [m]
        exact integral_ofReal
      _ = 1 := by
        rw [hm]
        norm_num
  · simpa [ht] using!
      poissonLogistic_characteristic_of_ne_zero ht

theorem poissonLogistic_characteristic_integrable (t : ℝ) :
    Integrable
      (fun u : ℝ =>
        (poissonLogisticDensity u : ℂ) *
          Complex.exp
            (Complex.I * (t : ℂ) * (u : ℂ))) := by
  have hcontinuous :
      Continuous (fun u : ℝ =>
        Complex.exp
          (Complex.I * (t : ℂ) * (u : ℂ))) := by
    fun_prop
  apply poissonLogisticDensity_integrable.mono'
    (poissonLogisticDensity_integrable.ofReal.aestronglyMeasurable.mul
      hcontinuous.aestronglyMeasurable)
  filter_upwards [] with u
  have hdensity : 0 < poissonLogisticDensity u := by
    unfold poissonLogisticDensity
    positivity
  change
    ‖(poissonLogisticDensity u : ℂ) *
      Complex.exp
        (Complex.I * (t : ℂ) * (u : ℂ))‖ ≤
      poissonLogisticDensity u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hdensity]
  have hphase :
      Complex.I * (t : ℂ) * (u : ℂ) =
        Complex.I * ((t * u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hphase, Complex.norm_exp_I_mul_ofReal]
  simp

theorem poissonLogistic_cosine_transform (t : ℝ) :
    (∫ u : ℝ,
      poissonLogisticDensity u * Real.cos (t * u)) =
      if t = 0 then 1 else t / Real.sinh t := by
  calc
    (∫ u : ℝ,
      poissonLogisticDensity u * Real.cos (t * u)) =
        ∫ u : ℝ,
          ((poissonLogisticDensity u : ℂ) *
            Complex.exp
              (Complex.I * (t : ℂ) * (u : ℂ))).re := by
      apply integral_congr_ae
      filter_upwards [] with u
      have hphase :
          Complex.I * (t : ℂ) * (u : ℂ) =
            ((t * u : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hphase, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re]
      ring
    _ =
      (∫ u : ℝ,
        (poissonLogisticDensity u : ℂ) *
          Complex.exp
            (Complex.I * (t : ℂ) * (u : ℂ))).re :=
      integral_re (poissonLogistic_characteristic_integrable t)
    _ = if t = 0 then 1 else t / Real.sinh t := by
      rw [poissonLogistic_characteristic t]
      split
      · simp
      · exact Complex.ofReal_re (t / Real.sinh t)

theorem lowerEndpointPhase_continuous :
    Continuous lowerEndpointPhase := by
  have hargument : Continuous
      (fun T : ℝ => 1 + T ^ 2 / 4) := by
    fun_prop
  have hlog : Continuous
      (fun T : ℝ => Real.log (1 + T ^ 2 / 4)) :=
    hargument.log (fun T => by
      have hsq : 0 ≤ T ^ 2 := sq_nonneg T
      positivity)
  have hfirst : Continuous
      (fun T : ℝ => -Real.pi * |T| / 4) := by
    fun_prop
  have hsecond : Continuous
      (fun T : ℝ =>
        (1 / 2 : ℝ) * Real.log (1 + T ^ 2 / 4)) :=
    continuous_const.mul hlog
  have hthird : Continuous
      (fun T : ℝ =>
        |T| / 2 * Real.arctan (|T| / 2)) :=
    (continuous_abs.div_const 2).mul
      (Real.continuous_arctan.comp
        (continuous_abs.div_const 2))
  exact (hfirst.sub hsecond).add hthird

theorem abs_lowerEndpointPhase_le (T : ℝ) :
    |lowerEndpointPhase T| ≤ Real.pi * |T| + T ^ 2 := by
  have hnonneg : 0 ≤ T ^ 2 / 4 := by positivity
  have hlogzero : 0 ≤ Real.log (1 + T ^ 2 / 4) :=
    Real.log_nonneg (by linarith)
  have hlogupper :
      Real.log (1 + T ^ 2 / 4) ≤ T ^ 2 / 4 := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < 1 + T ^ 2 / 4 by positivity)
    linarith
  have hatanzero : 0 ≤ Real.arctan (|T| / 2) :=
    Real.arctan_nonneg.mpr (by positivity)
  have hatanupper : Real.arctan (|T| / 2) ≤ Real.pi / 2 :=
    (Real.arctan_lt_pi_div_two _).le
  have hmulzero :
      0 ≤ |T| / 2 * Real.arctan (|T| / 2) :=
    mul_nonneg (by positivity) hatanzero
  have hmulupper :
      |T| / 2 * Real.arctan (|T| / 2) ≤
        |T| / 2 * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left hatanupper (by positivity)
  have hpimagnitude : 0 ≤ Real.pi * |T| :=
    mul_nonneg Real.pi_pos.le (abs_nonneg T)
  unfold lowerEndpointPhase
  apply (abs_le).2
  constructor
  · nlinarith [sq_nonneg T]
  · nlinarith [sq_nonneg T]

theorem stripPoissonExponentialMajorant_mul_lowerEndpointPhase_integrable :
    Integrable
      (fun T : ℝ =>
        stripPoissonExponentialMajorant T *
          ‖lowerEndpointPhase T‖) := by
  have ha : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hfirst :
      Integrable
        (fun T : ℝ =>
          ((Real.pi / 2) * Real.pi) *
            (|T| ^ (1 : ℕ) *
              Real.exp (-(Real.pi / 2) * |T|))) :=
    (integrable_abs_pow_mul_exp_neg_mul_abs 1 ha).const_mul
      ((Real.pi / 2) * Real.pi)
  have hsecond :
      Integrable
        (fun T : ℝ =>
          (Real.pi / 2) *
            (|T| ^ (2 : ℕ) *
              Real.exp (-(Real.pi / 2) * |T|))) :=
    (integrable_abs_pow_mul_exp_neg_mul_abs 2 ha).const_mul
      (Real.pi / 2)
  apply (hfirst.add hsecond).mono'
    (by
      unfold stripPoissonExponentialMajorant
      exact
        ((continuous_const.mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_abs))).mul
          lowerEndpointPhase_continuous.norm).aestronglyMeasurable)
  filter_upwards [] with T
  have hphase := abs_lowerEndpointPhase_le T
  have hfactor :
      0 ≤ (Real.pi / 2) *
        Real.exp (-(Real.pi / 2) * |T|) := by positivity
  change
    |((Real.pi / 2) * Real.exp (-(Real.pi / 2) * |T|)) *
        ‖lowerEndpointPhase T‖| ≤
      ((Real.pi / 2) * Real.pi) *
          (|T| ^ (1 : ℕ) *
            Real.exp (-(Real.pi / 2) * |T|)) +
        (Real.pi / 2) *
          (|T| ^ (2 : ℕ) *
            Real.exp (-(Real.pi / 2) * |T|))
  rw [abs_of_nonneg (mul_nonneg hfactor (norm_nonneg _))]
  calc
    (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |T|) *
        ‖lowerEndpointPhase T‖ ≤
      ((Real.pi / 2) * Real.exp (-(Real.pi / 2) * |T|)) *
        (Real.pi * |T| + T ^ 2) := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hphase hfactor
    _ = ((Real.pi / 2) * Real.pi) *
          (|T| ^ (1 : ℕ) *
            Real.exp (-(Real.pi / 2) * |T|)) +
        (Real.pi / 2) *
          (|T| ^ (2 : ℕ) *
            Real.exp (-(Real.pi / 2) * |T|)) := by
          rw [pow_one, sq_abs]
          ring

theorem tendsto_integral_stripNormalizedPoissonKernel_mul
    (f : ℝ → ℝ) (hf : AEStronglyMeasurable f volume)
    (hmajor : Integrable
      (fun T : ℝ => stripPoissonExponentialMajorant T * ‖f T‖)) :
    Tendsto
      (fun σ : ℝ =>
        ∫ T : ℝ, stripNormalizedPoissonKernel σ T * f T)
      (𝓝[<] 1)
      (𝓝 (∫ T : ℝ, limitingStripPoissonDensity T * f T)) := by
  have hpos : ∀ᶠ σ : ℝ in 𝓝[<] (1 : ℝ), 0 < σ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))
  have hlt : ∀ᶠ σ : ℝ in 𝓝[<] (1 : ℝ), σ < 1 :=
    self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence
    (fun T : ℝ => stripPoissonExponentialMajorant T * ‖f T‖)
  · filter_upwards [hpos, hlt] with σ hσpos hσlt
    exact
      (stripNormalizedPoissonKernel_integrable
        (by linarith) hσlt).aestronglyMeasurable.mul hf
  · filter_upwards [hpos, hlt] with σ hσpos hσlt
    filter_upwards [] with T
    have hext := stripNormalizedPoissonKernel_eq_extension
      (by linarith : -1 < σ) hσlt T
    have hbound := stripNormalizedPoissonExtension_le_majorant
      hσpos.le hσlt.le T
    rw [norm_mul, Real.norm_eq_abs, hext,
      abs_of_nonneg hbound.1]
    exact mul_le_mul_of_nonneg_right hbound.2 (norm_nonneg _)
  · exact hmajor
  · filter_upwards [] with T
    exact (tendsto_stripNormalizedPoissonKernel T).mul
      tendsto_const_nhds

def lowerPoissonEndpointExpectation (σ : ℝ) : ℝ :=
  ∫ T : ℝ,
    stripNormalizedPoissonKernel σ T * lowerEndpointPhase T

def limitingPoissonEndpointExpectation : ℝ :=
  ∫ T : ℝ,
    limitingStripPoissonDensity T * lowerEndpointPhase T

theorem tendsto_lowerPoissonEndpointExpectation :
    Tendsto lowerPoissonEndpointExpectation (𝓝[<] 1)
      (𝓝 limitingPoissonEndpointExpectation) := by
  exact tendsto_integral_stripNormalizedPoissonKernel_mul
    lowerEndpointPhase
    lowerEndpointPhase_continuous.aestronglyMeasurable
    stripPoissonExponentialMajorant_mul_lowerEndpointPhase_integrable

theorem poissonLogistic_cosine_integrable (t : ℝ) :
    Integrable
      (fun u : ℝ =>
        poissonLogisticDensity u * Real.cos (t * u)) := by
  have hcontinuous :
      Continuous (fun u : ℝ => Real.cos (t * u)) := by
    fun_prop
  apply poissonLogisticDensity_integrable.mono'
    (poissonLogisticDensity_integrable.aestronglyMeasurable.mul
      hcontinuous.aestronglyMeasurable)
  filter_upwards [] with u
  have hpositive : 0 < poissonLogisticDensity u := by
    unfold poissonLogisticDensity
    positivity
  change
    |poissonLogisticDensity u * Real.cos (t * u)| ≤
      poissonLogisticDensity u
  rw [abs_mul, abs_of_pos hpositive]
  exact mul_le_of_le_one_right hpositive.le
    (Real.abs_cos_le_one _)

theorem poissonLogisticDensity_le_pi_exp (u : ℝ) :
    poissonLogisticDensity u ≤
      Real.pi * Real.exp (-Real.pi * |u|) := by
  have hbound :=
    stripNormalizedPoissonExtension_le_majorant
      (σ := (1 : ℝ)) (by norm_num) (by norm_num) (2 * u)
  rw [stripNormalizedPoissonExtension_one] at hbound
  calc
    poissonLogisticDensity u =
      2 * limitingStripPoissonDensity (2 * u) :=
      poissonLogisticDensity_eq_limitingStripPoissonDensity u
    _ ≤ 2 * stripPoissonExponentialMajorant (2 * u) :=
      mul_le_mul_of_nonneg_left hbound.2 (by norm_num)
    _ = Real.pi * Real.exp (-Real.pi * |u|) := by
      unfold stripPoissonExponentialMajorant
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf

theorem poissonLogisticDensity_abs_moment_integrable (n : ℕ) :
    Integrable
      (fun u : ℝ => poissonLogisticDensity u * |u| ^ n) := by
  have hmajor :=
    (integrable_abs_pow_mul_exp_neg_mul_abs n Real.pi_pos).const_mul
      Real.pi
  apply hmajor.mono'
    (poissonLogisticDensity_integrable.aestronglyMeasurable.mul
      ((continuous_abs.pow n).aestronglyMeasurable))
  filter_upwards [] with u
  have hdensity : 0 < poissonLogisticDensity u := by
    unfold poissonLogisticDensity
    positivity
  have hmoment : 0 ≤ |u| ^ n := pow_nonneg (abs_nonneg _) _
  change
    |poissonLogisticDensity u * |u| ^ n| ≤
      Real.pi * (|u| ^ n * Real.exp (-Real.pi * |u|))
  rw [abs_of_nonneg (mul_nonneg hdensity.le hmoment)]
  calc
    poissonLogisticDensity u * |u| ^ n ≤
      (Real.pi * Real.exp (-Real.pi * |u|)) * |u| ^ n :=
      mul_le_mul_of_nonneg_right
        (poissonLogisticDensity_le_pi_exp u) hmoment
    _ = Real.pi * (|u| ^ n * Real.exp (-Real.pi * |u|)) := by
      ring

def lowerWallisPhaseKernel (u t : ℝ) : ℝ :=
  ((1 - Real.exp (-t)) * Real.cos (u * t) -
    t * Real.exp (-t)) / t ^ 2

theorem lowerWallisPhaseKernel_abs_le_moment
    (u : ℝ) {t : ℝ} (ht : 0 < t) :
    |lowerWallisPhaseKernel u t| ≤ |u| + 1 := by
  let q : ℝ := Real.exp (-t)
  have hqpos : 0 < q := by
    try dsimp [q]
    positivity
  have hqone : q ≤ 1 := by
    try dsimp [q]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hone : 0 ≤ 1 - q := by
    linarith
  have hone_le : 1 - q ≤ t := by
    try dsimp [q]
    linarith [Real.add_one_le_exp (-t)]
  have hcos :
      |Real.cos (u * t) - 1| ≤ |u| * t := by
    have h := Real.abs_cos_sub_cos_le (u * t) 0
    simpa [abs_mul, abs_of_pos ht] using! h
  have hqproduct : (1 + t) * q ≤ 1 := by
    calc
      (1 + t) * q ≤ Real.exp t * q := by
        apply mul_le_mul_of_nonneg_right _ hqpos.le
        simpa [add_comm] using! Real.add_one_le_exp t
      _ = 1 := by
        try dsimp [q]
        rw [← Real.exp_add]
        simp
  have hcancel_nonneg : 0 ≤ 1 - q - t * q := by
    nlinarith
  have hcancel_upper : 1 - q - t * q ≤ t ^ 2 := by
    calc
      1 - q - t * q ≤ t * (1 - q) := by
        nlinarith [hone_le]
      _ ≤ t * t :=
        mul_le_mul_of_nonneg_left hone_le ht.le
      _ = t ^ 2 := by
        ring
  have hdecomp :
      (1 - q) * Real.cos (u * t) - t * q =
        (1 - q) * (Real.cos (u * t) - 1) +
          (1 - q - t * q) := by
    ring
  have hsq : 0 < t ^ 2 := sq_pos_of_pos ht
  unfold lowerWallisPhaseKernel
  change
    |((1 - q) * Real.cos (u * t) - t * q) / t ^ 2| ≤
      |u| + 1
  rw [hdecomp, abs_div, abs_of_pos hsq]
  apply (div_le_iff₀ hsq).2
  calc
    |(1 - q) * (Real.cos (u * t) - 1) +
        (1 - q - t * q)| ≤
      |(1 - q) * (Real.cos (u * t) - 1)| +
        |1 - q - t * q| :=
      abs_add_le _ _
    _ = (1 - q) * |Real.cos (u * t) - 1| +
        (1 - q - t * q) := by
      rw [abs_mul, abs_of_nonneg hone,
        abs_of_nonneg hcancel_nonneg]
    _ ≤ (1 - q) * (|u| * t) + t ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_left hcos hone)
        hcancel_upper
    _ ≤ t * (|u| * t) + t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hone_le
        (mul_nonneg (abs_nonneg u) ht.le)]
    _ = (|u| + 1) * t ^ 2 := by
      ring

theorem lowerWallisPhaseKernel_abs_le_tail
    (u : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |lowerWallisPhaseKernel u t| ≤
      1 / t ^ 2 + Real.exp (-t) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let q : ℝ := Real.exp (-t)
  have hqpos : 0 < q := by
    try dsimp [q]
    positivity
  have hqone : q ≤ 1 := by
    try dsimp [q]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hone : 0 ≤ 1 - q := by
    linarith
  have hone_upper : 1 - q ≤ 1 := by
    linarith
  have ht_sq : t ≤ t ^ 2 := by
    nlinarith
  have hsq : 0 < t ^ 2 := sq_pos_of_pos htpos
  unfold lowerWallisPhaseKernel
  change
    |((1 - q) * Real.cos (u * t) - t * q) / t ^ 2| ≤
      1 / t ^ 2 + q
  rw [abs_div, abs_of_pos hsq]
  apply (div_le_iff₀ hsq).2
  calc
    |(1 - q) * Real.cos (u * t) - t * q| ≤
      |(1 - q) * Real.cos (u * t)| + |t * q| :=
      abs_sub _ _
    _ = (1 - q) * |Real.cos (u * t)| + t * q := by
      rw [abs_mul, abs_of_nonneg hone,
        abs_mul, abs_of_pos htpos, abs_of_pos hqpos]
    _ ≤ 1 + t * q := by
      have hcos : |Real.cos (u * t)| ≤ 1 :=
        Real.abs_cos_le_one _
      have hfactor :
          (1 - q) * |Real.cos (u * t)| ≤ 1 := by
        calc
          (1 - q) * |Real.cos (u * t)| ≤
            (1 - q) * 1 :=
            mul_le_mul_of_nonneg_left hcos hone
          _ ≤ 1 := by
            simpa using! hone_upper
      linarith
    _ ≤ 1 + q * t ^ 2 := by
      nlinarith [mul_nonneg hqpos.le
        (sub_nonneg.mpr ht_sq)]
    _ = (1 / t ^ 2 + q) * t ^ 2 := by
      field_simp [htpos.ne']

theorem lowerWallisPhaseTail_integrable :
    IntegrableOn
      (fun t : ℝ => 1 / t ^ 2 + Real.exp (-t))
      (Ioi 1) := by
  have hpower :
      IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt
      (by norm_num : (-(2 : ℝ)) < -1)
      (by norm_num : (0 : ℝ) < 1)
  have hinverse :
      IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi 1) := by
    apply hpower.congr_fun _ measurableSet_Ioi
    intro t ht
    have htpos : 0 < t :=
      lt_trans zero_lt_one (show 1 < t from ht)
    change t ^ (-(2 : ℝ)) = 1 / t ^ 2
    rw [Real.rpow_neg htpos.le, Real.rpow_ofNat]
    simp [one_div]
  have hexponential :
      IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 1) := by
    have h := laplaceKernel_integrable
      (a := (1 : ℝ)) zero_lt_one
    have hrestrict := h.mono_set
      (show Ioi (1 : ℝ) ⊆ Ioi 0 from
        fun t ht => by
          change 0 < t
          exact lt_trans zero_lt_one (show 1 < t from ht))
    simpa using! hrestrict
  exact hinverse.add hexponential

theorem poissonLogistic_lowerWallisPhase_product_integrable :
    Integrable
      (fun p : ℝ × ℝ =>
        poissonLogisticDensity p.1 *
          lowerWallisPhaseKernel p.1 p.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  let F : ℝ × ℝ → ℝ := fun p =>
    poissonLogisticDensity p.1 *
      lowerWallisPhaseKernel p.1 p.2
  have hmeas : Measurable F := by
    try dsimp [F]
    unfold poissonLogisticDensity lowerWallisPhaseKernel
    fun_prop
  have hfrequency :
      Integrable
        (fun u : ℝ =>
          poissonLogisticDensity u * (|u| + 1)) := by
    have h :=
      (poissonLogisticDensity_abs_moment_integrable 1).add
        poissonLogisticDensity_integrable
    simpa [Pi.add_apply, pow_one, mul_add] using! h
  have hnearConstant :
      Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hnearMajor := hfrequency.mul_prod hnearConstant
  have hnearMembership :
      ∀ᵐ p : ℝ × ℝ ∂volume.prod
          (volume.restrict (Ioc (0 : ℝ) 1)),
        p.2 ∈ Ioc (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_Ioc.preimage measurable_snd)).2
    exact Filter.Eventually.of_forall
      (fun _ => ae_restrict_mem measurableSet_Ioc)
  have hnear :
      Integrable F
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    apply hnearMajor.mono' hmeas.aestronglyMeasurable
    filter_upwards [hnearMembership] with p hp
    have hdensity : 0 < poissonLogisticDensity p.1 := by
      unfold poissonLogisticDensity
      positivity
    change
      |poissonLogisticDensity p.1 *
          lowerWallisPhaseKernel p.1 p.2| ≤
        (poissonLogisticDensity p.1 * (|p.1| + 1)) * 1
    rw [abs_mul, abs_of_pos hdensity, mul_one]
    exact mul_le_mul_of_nonneg_left
      (lowerWallisPhaseKernel_abs_le_moment p.1 hp.1)
      hdensity.le
  have hfarMajor :=
    poissonLogisticDensity_integrable.mul_prod
      lowerWallisPhaseTail_integrable
  have hfarMembership :
      ∀ᵐ p : ℝ × ℝ ∂volume.prod
          (volume.restrict (Ioi (1 : ℝ))),
        p.2 ∈ Ioi (1 : ℝ) := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_Ioi.preimage measurable_snd)).2
    exact Filter.Eventually.of_forall
      (fun _ => ae_restrict_mem measurableSet_Ioi)
  have hfar :
      Integrable F
        (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
    apply hfarMajor.mono' hmeas.aestronglyMeasurable
    filter_upwards [hfarMembership] with p hp
    have hdensity : 0 < poissonLogisticDensity p.1 := by
      unfold poissonLogisticDensity
      positivity
    change
      |poissonLogisticDensity p.1 *
          lowerWallisPhaseKernel p.1 p.2| ≤
        poissonLogisticDensity p.1 *
          (1 / p.2 ^ 2 + Real.exp (-p.2))
    rw [abs_mul, abs_of_pos hdensity]
    exact mul_le_mul_of_nonneg_left
      (lowerWallisPhaseKernel_abs_le_tail p.1 hp.le)
      hdensity.le
  have hnearOn :
      IntegrableOn F
        ((Set.univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1)
        (volume.prod volume) := by
    change
      Integrable F
        ((volume.prod volume).restrict
          ((Set.univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1))
    rw [← Measure.prod_restrict]
    simpa only [Measure.restrict_univ] using! hnear
  have hfarOn :
      IntegrableOn F
        ((Set.univ : Set ℝ) ×ˢ Ioi (1 : ℝ))
        (volume.prod volume) := by
    change
      Integrable F
        ((volume.prod volume).restrict
          ((Set.univ : Set ℝ) ×ˢ Ioi (1 : ℝ)))
    rw [← Measure.prod_restrict]
    simpa only [Measure.restrict_univ] using! hfar
  have hsets :
      (((Set.univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1) ∪
        ((Set.univ : Set ℝ) ×ˢ Ioi (1 : ℝ))) =
          (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [← Set.prod_union,
      Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  have hfull :
      IntegrableOn F
        ((Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ))
        (volume.prod volume) := by
    rw [← hsets]
    exact hnearOn.union hfarOn
  change
    Integrable F
      (volume.prod (volume.restrict (Ioi 0)))
  have hproduct := hfull
  change
    Integrable F
      ((volume.prod volume).restrict
        ((Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ))) at hproduct
  rw [← Measure.prod_restrict] at hproduct
  simpa only [Measure.restrict_univ] using! hproduct

theorem integral_poissonLogistic_mul_lowerWallisPhaseKernel
    {t : ℝ} (ht : 0 < t) :
    (∫ u : ℝ,
      poissonLogisticDensity u * lowerWallisPhaseKernel u t) =
      wallisLaplaceKernel t := by
  have htne : t ≠ 0 := ht.ne'
  have hcos := poissonLogistic_cosine_integrable t
  have hfirst :
      Integrable
        (fun u : ℝ =>
          (1 - Real.exp (-t)) *
            (poissonLogisticDensity u * Real.cos (t * u))) :=
    hcos.const_mul (1 - Real.exp (-t))
  have hsecond :
      Integrable
        (fun u : ℝ =>
          (t * Real.exp (-t)) * poissonLogisticDensity u) :=
    poissonLogisticDensity_integrable.const_mul
      (t * Real.exp (-t))
  calc
    (∫ u : ℝ,
      poissonLogisticDensity u * lowerWallisPhaseKernel u t) =
      ∫ u : ℝ,
        ((1 - Real.exp (-t)) *
            (poissonLogisticDensity u * Real.cos (t * u)) -
          (t * Real.exp (-t)) * poissonLogisticDensity u) /
            t ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with u
      unfold lowerWallisPhaseKernel
      rw [mul_comm u t]
      ring
    _ =
      ((1 - Real.exp (-t)) *
          (∫ u : ℝ,
            poissonLogisticDensity u * Real.cos (t * u)) -
        (t * Real.exp (-t)) *
          (∫ u : ℝ, poissonLogisticDensity u)) /
            t ^ 2 := by
      rw [integral_div,
        integral_sub hfirst hsecond,
        integral_const_mul, integral_const_mul]
    _ =
      ((1 - Real.exp (-t)) * (t / Real.sinh t) -
        t * Real.exp (-t)) / t ^ 2 := by
      rw [poissonLogistic_cosine_transform t,
        if_neg htne, integral_poissonLogisticDensity]
      ring
    _ = wallisLaplaceKernel t := by
      have hsinh : Real.sinh t ≠ 0 :=
        Real.sinh_ne_zero.mpr htne
      have hpositive : Real.exp (-t) ≠ 0 :=
        (Real.exp_pos _).ne'
      have hdiff :
          Real.exp t - Real.exp (-t) ≠ 0 := by
        intro hzero
        apply hsinh
        rw [Real.sinh_eq, hzero]
        norm_num
      have hden : 1 + Real.exp (-t) ≠ 0 := by
        positivity
      rw [Real.sinh_eq]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add]
        simp
      unfold wallisLaplaceKernel
      field_simp [htne, hpositive, hdiff, hden]; nlinarith [hexp]

def lowerWallisRegularizedPhaseKernel (a u t : ℝ) : ℝ :=
  ((1 - Real.exp (-t)) * Real.exp (-a * t) *
      Real.cos (u * t) - t * Real.exp (-t)) / t ^ 2

theorem complexWallisPhaseKernel_re (a u t : ℝ) :
    (complexWallisPhaseKernel
      ((a : ℂ) - Complex.I * (u : ℂ)) t).re =
        lowerWallisRegularizedPhaseKernel a u t := by
  unfold complexWallisPhaseKernel lowerWallisRegularizedPhaseKernel
  rw [← Complex.ofReal_pow]
  rw [Complex.div_ofReal_re]
  simp [Complex.mul_re, Complex.exp_re, Complex.exp_im]
  ring

theorem lowerWallisRegularizedPhaseKernel_eq_add
    (a u t : ℝ) :
    lowerWallisRegularizedPhaseKernel a u t =
      lowerWallisPhaseKernel u t +
        ((1 - Real.exp (-t)) *
          (Real.exp (-a * t) - 1) * Real.cos (u * t)) /
            t ^ 2 := by
  unfold lowerWallisRegularizedPhaseKernel lowerWallisPhaseKernel
  ring

theorem lowerWallisRegularizedPhaseKernel_abs_le_moment
    {a : ℝ} (hazero : 0 ≤ a) (haone : a ≤ 1)
    (u : ℝ) {t : ℝ} (ht : 0 < t) :
    |lowerWallisRegularizedPhaseKernel a u t| ≤ |u| + 2 := by
  let q : ℝ := Real.exp (-t)
  let r : ℝ := Real.exp (-a * t)
  have hqpos : 0 < q := by
    try dsimp [q]
    positivity
  have hqone : q ≤ 1 := by
    try dsimp [q]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hrpos : 0 < r := by
    try dsimp [r]
    positivity
  have hrone : r ≤ 1 := by
    try dsimp [r]
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hazero ht.le]
  have hqnonneg : 0 ≤ 1 - q := by linarith
  have hrnonneg : 0 ≤ 1 - r := by linarith
  have hqbound : 1 - q ≤ t := by
    try dsimp [q]
    linarith [Real.add_one_le_exp (-t)]
  have hrbound : 1 - r ≤ t := by
    have hfirst : 1 - r ≤ a * t := by
      try dsimp [r]
      linarith [Real.add_one_le_exp (-a * t)]
    have hsecond : a * t ≤ t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haone) ht.le]
    exact hfirst.trans hsecond
  have hsq : 0 < t ^ 2 := sq_pos_of_pos ht
  have hcorrection :
      |((1 - q) * (r - 1) * Real.cos (u * t)) /
          t ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos hsq, abs_mul, abs_mul,
      abs_of_nonneg hqnonneg,
      abs_of_nonpos (show r - 1 ≤ 0 by linarith)]
    apply (div_le_iff₀ hsq).2
    have hcos := Real.abs_cos_le_one (u * t)
    calc
      (1 - q) * (-(r - 1)) * |Real.cos (u * t)| ≤
          (1 - q) * (1 - r) := by
        have hfactor : 0 ≤ (1 - q) * (1 - r) :=
          mul_nonneg hqnonneg hrnonneg
        nlinarith [mul_le_mul_of_nonneg_left hcos hfactor]
      _ ≤ t * t :=
        mul_le_mul hqbound hrbound hrnonneg ht.le
      _ = 1 * t ^ 2 := by ring
  rw [lowerWallisRegularizedPhaseKernel_eq_add]
  change
    |lowerWallisPhaseKernel u t +
      ((1 - q) * (r - 1) * Real.cos (u * t)) / t ^ 2| ≤
        |u| + 2
  calc
    |lowerWallisPhaseKernel u t +
        ((1 - q) * (r - 1) * Real.cos (u * t)) / t ^ 2| ≤
      |lowerWallisPhaseKernel u t| +
        |((1 - q) * (r - 1) * Real.cos (u * t)) /
          t ^ 2| := abs_add_le _ _
    _ ≤ (|u| + 1) + 1 :=
      add_le_add (lowerWallisPhaseKernel_abs_le_moment u ht)
        hcorrection
    _ = |u| + 2 := by ring

theorem lowerWallisRegularizedPhaseKernel_abs_le_tail
    {a : ℝ} (hazero : 0 ≤ a)
    (u : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |lowerWallisRegularizedPhaseKernel a u t| ≤
      1 / t ^ 2 + Real.exp (-t) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let q : ℝ := Real.exp (-t)
  let r : ℝ := Real.exp (-a * t)
  have hqpos : 0 < q := by
    try dsimp [q]
    positivity
  have hqone : q ≤ 1 := by
    try dsimp [q]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hrpos : 0 < r := by
    try dsimp [r]
    positivity
  have hrone : r ≤ 1 := by
    try dsimp [r]
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hazero htpos.le]
  have hqnonneg : 0 ≤ 1 - q := by linarith
  have hsq : 0 < t ^ 2 := sq_pos_of_pos htpos
  have htsq : t ≤ t ^ 2 := by nlinarith
  unfold lowerWallisRegularizedPhaseKernel
  change
    |((1 - q) * r * Real.cos (u * t) - t * q) /
      t ^ 2| ≤ 1 / t ^ 2 + q
  rw [abs_div, abs_of_pos hsq]
  apply (div_le_iff₀ hsq).2
  calc
    |(1 - q) * r * Real.cos (u * t) - t * q| ≤
        |(1 - q) * r * Real.cos (u * t)| + |t * q| :=
      abs_sub _ _
    _ = (1 - q) * r * |Real.cos (u * t)| + t * q := by
      rw [abs_mul, abs_mul, abs_of_nonneg hqnonneg,
        abs_of_pos hrpos, abs_mul, abs_of_pos htpos,
        abs_of_pos hqpos]
    _ ≤ 1 + t * q := by
      have hcos := Real.abs_cos_le_one (u * t)
      have hfirst : (1 - q) * r ≤ 1 := by
        calc
          (1 - q) * r ≤ (1 - q) * 1 :=
            mul_le_mul_of_nonneg_left hrone hqnonneg
          _ ≤ 1 := by linarith
      have hfactor : 0 ≤ (1 - q) * r :=
        mul_nonneg hqnonneg hrpos.le
      nlinarith [mul_le_mul_of_nonneg_left hcos hfactor]
    _ ≤ 1 + q * t ^ 2 := by
      nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr htsq)]
    _ = (1 / t ^ 2 + q) * t ^ 2 := by
      field_simp [htpos.ne']

def lowerWallisRegularizedPhaseMajorant (u t : ℝ) : ℝ :=
  if t ≤ 1 then |u| + 2 else 1 / t ^ 2 + Real.exp (-t)

theorem lowerWallisRegularizedPhaseMajorant_integrable (u : ℝ) :
    IntegrableOn (lowerWallisRegularizedPhaseMajorant u) (Ioi 0) := by
  have hnear :
      IntegrableOn (lowerWallisRegularizedPhaseMajorant u)
        (Ioc (0 : ℝ) 1) := by
    have hconstant :
        IntegrableOn (fun _ : ℝ => |u| + 2)
          (Ioc (0 : ℝ) 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    apply hconstant.congr_fun _ measurableSet_Ioc
    intro t ht
    simp [lowerWallisRegularizedPhaseMajorant, ht.2]
  have hfar :
      IntegrableOn (lowerWallisRegularizedPhaseMajorant u)
        (Ioi (1 : ℝ)) := by
    apply lowerWallisPhaseTail_integrable.congr_fun _
      measurableSet_Ioi
    intro t ht
    simp [lowerWallisRegularizedPhaseMajorant,
      not_le.mpr (show 1 < t from ht)]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hnear.union hfar

theorem tendsto_integral_lowerWallisRegularizedPhaseKernel
    (u : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ∫ t : ℝ in Ioi 0,
          lowerWallisRegularizedPhaseKernel
            (1 / ((n : ℝ) + 1)) u t)
      atTop
      (𝓝 (∫ t : ℝ in Ioi 0, lowerWallisPhaseKernel u t)) := by
  apply tendsto_integral_of_dominated_convergence
    (lowerWallisRegularizedPhaseMajorant u)
  · intro n
    exact
      (show Measurable
        (fun t : ℝ =>
          lowerWallisRegularizedPhaseKernel
            (1 / ((n : ℝ) + 1)) u t) by
        unfold lowerWallisRegularizedPhaseKernel
        fun_prop).aestronglyMeasurable
  · exact lowerWallisRegularizedPhaseMajorant_integrable u
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with t ht
    have hapos : 0 < 1 / ((n : ℝ) + 1) := by
      positivity
    have haone : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).2
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    rw [Real.norm_eq_abs]
    by_cases htone : t ≤ 1
    · simp only [lowerWallisRegularizedPhaseMajorant,
        if_pos htone]
      exact lowerWallisRegularizedPhaseKernel_abs_le_moment
        hapos.le haone u ht
    · simp only [lowerWallisRegularizedPhaseMajorant,
        if_neg htone]
      exact lowerWallisRegularizedPhaseKernel_abs_le_tail
        hapos.le u (le_of_not_ge htone)
  · filter_upwards [] with t
    have hcontinuous :
        Continuous
          (fun a : ℝ => lowerWallisRegularizedPhaseKernel a u t) := by
      unfold lowerWallisRegularizedPhaseKernel
      fun_prop
    have hzero :
        lowerWallisRegularizedPhaseKernel 0 u t =
          lowerWallisPhaseKernel u t := by
      unfold lowerWallisRegularizedPhaseKernel
        lowerWallisPhaseKernel
      simp
    rw [← hzero]
    exact hcontinuous.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat

theorem integral_lowerWallisRegularizedPhaseKernel
    {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ t : ℝ in Ioi 0,
      lowerWallisRegularizedPhaseKernel a u t) =
      (1 + ((a : ℂ) - Complex.I * (u : ℂ)) *
        Complex.log ((a : ℂ) - Complex.I * (u : ℂ)) -
        (((a : ℂ) - Complex.I * (u : ℂ)) + 1) *
          Complex.log (((a : ℂ) - Complex.I * (u : ℂ)) + 1)).re := by
  let z : ℂ := (a : ℂ) - Complex.I * (u : ℂ)
  have hz : 0 < z.re := by
    try dsimp [z]
    simpa using! ha
  calc
    (∫ t : ℝ in Ioi 0,
      lowerWallisRegularizedPhaseKernel a u t) =
        ∫ t : ℝ in Ioi 0,
          (complexWallisPhaseKernel z t).re := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      exact (complexWallisPhaseKernel_re a u t).symm
    _ = (∫ t : ℝ in Ioi 0,
          complexWallisPhaseKernel z t).re := by
      exact integral_re (complexWallisPhaseKernel_integrable hz)
    _ = (1 + z * Complex.log z -
          (z + 1) * Complex.log (z + 1)).re := by
      rw [integral_complexWallisPhaseKernel hz]

theorem lowerWallis_arg_one_sub_I_mul (u : ℝ) :
    Complex.arg (1 - Complex.I * (u : ℂ)) =
      -Real.arctan u := by
  let z : ℂ := 1 - Complex.I * (u : ℂ)
  have hre : 0 < z.re := by
    try dsimp [z]
    simp
  have hrange : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan (Complex.arg z) = -u := by
    simp [z]
  calc
    Complex.arg (1 - Complex.I * (u : ℂ)) =
        Real.arctan (Real.tan (Complex.arg z)) := by
      change Complex.arg z =
        Real.arctan (Real.tan (Complex.arg z))
      exact (Real.arctan_tan
        (abs_lt.mp hrange).1 (abs_lt.mp hrange).2).symm
    _ = Real.arctan (-u) := by rw [htan]
    _ = -Real.arctan u := Real.arctan_neg u

theorem lowerWallis_imaginary_log_mul_re (u : ℝ) :
    ((-Complex.I * (u : ℂ)) *
      Complex.log (-Complex.I * (u : ℂ))).re =
        -Real.pi * |u| / 2 := by
  by_cases hzero : u = 0
  · subst u
    simp
  rcases lt_or_gt_of_ne hzero with hnegative | hpositive
  · have harg :
        Complex.arg (-Complex.I * (u : ℂ)) =
          Real.pi / 2 := by
      apply Complex.arg_eq_pi_div_two_iff.mpr
      constructor
      · simp
      · simpa using! (neg_pos.mpr hnegative)
    rw [Complex.mul_re, Complex.log_im, harg,
      abs_of_neg hnegative]
    simp
    ring
  · have harg :
        Complex.arg (-Complex.I * (u : ℂ)) =
          -(Real.pi / 2) := by
      apply Complex.arg_eq_neg_pi_div_two_iff.mpr
      constructor
      · simp
      · simpa using! (neg_neg_of_pos hpositive)
    rw [Complex.mul_re, Complex.log_im, harg,
      abs_of_pos hpositive]
    simp
    ring

theorem lowerWallis_norm_one_sub_I_mul (u : ℝ) :
    ‖1 - Complex.I * (u : ℂ)‖ =
      Real.sqrt (1 + u ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp
  ring

theorem lowerWallis_shifted_log_mul_re (u : ℝ) :
    ((1 - Complex.I * (u : ℂ)) *
      Complex.log (1 - Complex.I * (u : ℂ))).re =
        Real.log (1 + u ^ 2) / 2 -
          u * Real.arctan u := by
  rw [Complex.mul_re, Complex.log_re, Complex.log_im,
    lowerWallis_norm_one_sub_I_mul,
    lowerWallis_arg_one_sub_I_mul,
    Real.log_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
  simp

theorem lowerWallis_abs_mul_arctan_abs (u : ℝ) :
    |u| * Real.arctan |u| = u * Real.arctan u := by
  by_cases hu : 0 ≤ u
  · simp [abs_of_nonneg hu]
  · have hnegative : u < 0 := lt_of_not_ge hu
    rw [abs_of_neg hnegative, Real.arctan_neg]
    ring

theorem lowerWallis_complexEndpointPhase_re (u : ℝ) :
    (1 + (-Complex.I * (u : ℂ)) *
      Complex.log (-Complex.I * (u : ℂ)) -
      ((-Complex.I * (u : ℂ)) + 1) *
        Complex.log ((-Complex.I * (u : ℂ)) + 1)).re =
          1 + lowerEndpointPhase (2 * u) := by
  have hshift :
      (-Complex.I * (u : ℂ)) + 1 =
        1 - Complex.I * (u : ℂ) := by
    ring
  rw [hshift, Complex.sub_re, Complex.add_re,
    lowerWallis_imaginary_log_mul_re,
    lowerWallis_shifted_log_mul_re]
  simp only [Complex.one_re]
  unfold lowerEndpointPhase
  have habs : |(2 : ℝ) * u| = 2 * |u| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs]
  have hquad : 1 + (2 * u) ^ 2 / 4 = 1 + u ^ 2 := by
    ring
  rw [hquad]
  have harg : 2 * |u| / 2 = |u| := by ring
  rw [harg, lowerWallis_abs_mul_arctan_abs]
  ring

def lowerWallisComplexLogPhase (z : ℂ) : ℝ :=
  (1 + z * Complex.log z -
    (z + 1) * Complex.log (z + 1)).re

theorem lowerWallisComplexLogPhase_ofReal
    {a : ℝ} (ha : 0 ≤ a) :
    lowerWallisComplexLogPhase (a : ℂ) =
      1 + a * Real.log a -
        (a + 1) * Real.log (a + 1) := by
  have hcast : (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hnorm : ‖(a : ℂ) + 1‖ = a + 1 := by
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ a + 1 by linarith)]
  unfold lowerWallisComplexLogPhase
  simp [Complex.mul_re, Complex.log_re, hnorm,
    abs_of_nonneg ha]

theorem tendsto_lowerWallisComplexLogPhase_regularized (u : ℝ) :
    Tendsto
      (fun n : ℕ =>
        lowerWallisComplexLogPhase
          (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
            Complex.I * (u : ℂ)))
      atTop (𝓝 (1 + lowerEndpointPhase (2 * u))) := by
  have hparameter :
      Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ))
        atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hzero : u = 0
  · subst u
    have hreal :
        Continuous
          (fun a : ℝ =>
            1 + a * Real.log a -
              (a + 1) * Real.log (a + 1)) := by
      have hshift : Continuous (fun a : ℝ => a + 1) := by
        fun_prop
      exact
        (continuous_const.add Real.continuous_mul_log).sub
          (Real.continuous_mul_log.comp hshift)
    have hlimit := hreal.continuousAt.tendsto.comp hparameter
    have hcomputed :
        Tendsto
          (fun n : ℕ =>
            lowerWallisComplexLogPhase
              (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
          atTop (𝓝 (1 : ℝ)) := by
      have hrealLimit :
          Tendsto
            (fun n : ℕ =>
              1 + (1 / ((n : ℝ) + 1) : ℝ) *
                  Real.log (1 / ((n : ℝ) + 1)) -
                ((1 / ((n : ℝ) + 1) : ℝ) + 1) *
                  Real.log ((1 / ((n : ℝ) + 1) : ℝ) + 1))
            atTop (𝓝 (1 : ℝ)) := by
        simpa only [Function.comp_apply, zero_mul, mul_zero,
          zero_add, add_zero, one_mul, Real.log_one,
          sub_zero] using! hlimit
      apply hrealLimit.congr'
      filter_upwards [] with n
      exact
        (lowerWallisComplexLogPhase_ofReal
          (show 0 ≤ (1 / ((n : ℝ) + 1) : ℝ) by
            positivity)).symm
    simpa [lowerEndpointPhase] using! hcomputed
  · let z : ℂ := -Complex.I * (u : ℂ)
    have hcast :
        Tendsto
          (fun n : ℕ =>
            ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
          atTop (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hparameter
    have hz :
        Tendsto
          (fun n : ℕ =>
            (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
              Complex.I * (u : ℂ)))
          atTop (𝓝 z) := by
      try dsimp [z]
      simpa using!
        hcast.sub (tendsto_const_nhds
          (x := Complex.I * (u : ℂ)))
    have hslit : z ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      right
      try dsimp [z]
      simpa using! hzero
    have hshift : z + 1 ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      try dsimp [z]
      simp
    let w : ℕ → ℂ := fun n =>
      (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
        Complex.I * (u : ℂ))
    have hw : Tendsto w atTop (𝓝 z) := by
      exact hz
    have hzlog := hw.clog hslit
    have htranslate := hw.add_const (1 : ℂ)
    have htranslatedLog := htranslate.clog hshift
    have hcomplex :
        Tendsto
          (fun n : ℕ =>
            (1 : ℂ) + w n * Complex.log (w n) -
              (w n + 1) * Complex.log (w n + 1))
          atTop
          (𝓝 ((1 : ℂ) + z * Complex.log z -
            (z + 1) * Complex.log (z + 1))) := by
      exact
        ((tendsto_const_nhds.add (hw.mul hzlog)).sub
          (htranslate.mul htranslatedLog))
    have hreal :
        Tendsto
          (fun n : ℕ => lowerWallisComplexLogPhase (w n))
          atTop (𝓝 (lowerWallisComplexLogPhase z)) := by
      simpa only [lowerWallisComplexLogPhase,
        Function.comp_apply] using!
        (Complex.continuous_re.continuousAt.tendsto.comp hcomplex)
    have hendpoint :
        lowerWallisComplexLogPhase z =
          1 + lowerEndpointPhase (2 * u) := by
      exact lowerWallis_complexEndpointPhase_re u
    rw [hendpoint] at hreal
    exact hreal

theorem integral_lowerWallisPhaseKernel (u : ℝ) :
    (∫ t : ℝ in Ioi 0, lowerWallisPhaseKernel u t) =
      1 + lowerEndpointPhase (2 * u) := by
  have hdominated :=
    tendsto_integral_lowerWallisRegularizedPhaseKernel u
  have hcomputed :
      Tendsto
        (fun n : ℕ =>
          ∫ t : ℝ in Ioi 0,
            lowerWallisRegularizedPhaseKernel
              (1 / ((n : ℝ) + 1)) u t)
        atTop (𝓝 (1 + lowerEndpointPhase (2 * u))) := by
    have hidentity (n : ℕ) :
        (∫ t : ℝ in Ioi 0,
          lowerWallisRegularizedPhaseKernel
            (1 / ((n : ℝ) + 1)) u t) =
          lowerWallisComplexLogPhase
            (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
              Complex.I * (u : ℂ)) := by
      exact integral_lowerWallisRegularizedPhaseKernel
        (by positivity) u
    simp_rw [hidentity]
    exact tendsto_lowerWallisComplexLogPhase_regularized u
  exact tendsto_nhds_unique hdominated hcomputed

theorem integral_poissonLogistic_one_add_lowerEndpointPhase :
    (∫ u : ℝ,
      poissonLogisticDensity u *
        (1 + lowerEndpointPhase (2 * u))) =
          Real.log (Real.pi / 2) := by
  calc
    (∫ u : ℝ,
      poissonLogisticDensity u *
        (1 + lowerEndpointPhase (2 * u))) =
        ∫ u : ℝ, ∫ t : ℝ in Ioi 0,
          poissonLogisticDensity u *
            lowerWallisPhaseKernel u t := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [integral_const_mul, integral_lowerWallisPhaseKernel]
    _ = ∫ t : ℝ in Ioi 0, ∫ u : ℝ,
          poissonLogisticDensity u *
            lowerWallisPhaseKernel u t := by
      exact integral_integral_swap
        poissonLogistic_lowerWallisPhase_product_integrable
    _ = ∫ t : ℝ in Ioi 0, wallisLaplaceKernel t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact integral_poissonLogistic_mul_lowerWallisPhaseKernel ht
    _ = Real.log (Real.pi / 2) :=
      integral_wallisLaplaceKernel

theorem poissonLogistic_lowerEndpointPhase_integrable :
    Integrable
      (fun u : ℝ =>
        poissonLogisticDensity u *
          lowerEndpointPhase (2 * u)) := by
  have hproduct :=
    poissonLogistic_lowerWallisPhase_product_integrable.integral_prod_left
  have hone :
      Integrable
        (fun u : ℝ =>
          poissonLogisticDensity u *
            (1 + lowerEndpointPhase (2 * u))) := by
    apply hproduct.congr
    filter_upwards [] with u
    rw [integral_const_mul, integral_lowerWallisPhaseKernel]
  have hdifference := hone.sub poissonLogisticDensity_integrable
  apply hdifference.congr
  filter_upwards [] with u
  change
    poissonLogisticDensity u *
        (1 + lowerEndpointPhase (2 * u)) -
      poissonLogisticDensity u =
        poissonLogisticDensity u * lowerEndpointPhase (2 * u)
  ring

theorem integral_poissonLogistic_lowerEndpointPhase :
    (∫ u : ℝ,
      poissonLogisticDensity u *
        lowerEndpointPhase (2 * u)) =
          Real.log (Real.pi / 2) - 1 := by
  have hsplit :
      (∫ u : ℝ,
        poissonLogisticDensity u *
          (1 + lowerEndpointPhase (2 * u))) =
        (∫ u : ℝ, poissonLogisticDensity u) +
          ∫ u : ℝ,
            poissonLogisticDensity u *
              lowerEndpointPhase (2 * u) := by
    calc
      (∫ u : ℝ,
        poissonLogisticDensity u *
          (1 + lowerEndpointPhase (2 * u))) =
          ∫ u : ℝ,
            poissonLogisticDensity u +
              poissonLogisticDensity u *
                lowerEndpointPhase (2 * u) := by
        apply integral_congr_ae
        filter_upwards [] with u
        ring
      _ = (∫ u : ℝ, poissonLogisticDensity u) +
            ∫ u : ℝ,
              poissonLogisticDensity u *
                lowerEndpointPhase (2 * u) :=
        integral_add poissonLogisticDensity_integrable
          poissonLogistic_lowerEndpointPhase_integrable
  have hwallis :=
    integral_poissonLogistic_one_add_lowerEndpointPhase
  rw [hsplit, integral_poissonLogisticDensity] at hwallis
  linarith

theorem limitingPoissonEndpointExpectation_eq_log_pi_div_two_sub_one :
    limitingPoissonEndpointExpectation =
      Real.log (Real.pi / 2) - 1 := by
  have hscale :
      (∫ u : ℝ,
        limitingStripPoissonDensity (2 * u) *
          lowerEndpointPhase (2 * u)) =
        (1 / 2 : ℝ) * limitingPoissonEndpointExpectation := by
    unfold limitingPoissonEndpointExpectation
    have h := Measure.integral_comp_mul_left
      (fun T : ℝ =>
        limitingStripPoissonDensity T * lowerEndpointPhase T)
      (2 : ℝ)
    simpa [smul_eq_mul,
      abs_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)] using! h
  have hlogistic :
      (∫ u : ℝ,
        poissonLogisticDensity u *
          lowerEndpointPhase (2 * u)) =
        2 * (∫ u : ℝ,
          limitingStripPoissonDensity (2 * u) *
            lowerEndpointPhase (2 * u)) := by
    calc
      (∫ u : ℝ,
        poissonLogisticDensity u *
          lowerEndpointPhase (2 * u)) =
        ∫ u : ℝ,
          2 * (limitingStripPoissonDensity (2 * u) *
            lowerEndpointPhase (2 * u)) := by
        apply integral_congr_ae
        filter_upwards [] with u
        rw [poissonLogisticDensity_eq_limitingStripPoissonDensity]
        ring
      _ = 2 * (∫ u : ℝ,
          limitingStripPoissonDensity (2 * u) *
            lowerEndpointPhase (2 * u)) := by
        rw [integral_const_mul]
  have hphase := integral_poissonLogistic_lowerEndpointPhase
  linarith

theorem lowerPoissonEndpointSharpCoefficient_eq
    {c : ℝ} (hc : 0 < c) :
    Real.log (2 * Real.pi * Real.exp 1 * c ^ 2) +
        limitingPoissonEndpointExpectation =
      Real.log (Real.pi ^ 2 * c ^ 2) := by
  rw [limitingPoissonEndpointExpectation_eq_log_pi_div_two_sub_one]
  have hleft : 2 * Real.pi * Real.exp 1 * c ^ 2 ≠ 0 := by
    positivity
  have hright : Real.pi / 2 ≠ 0 := by
    positivity
  have hfactor :
      (2 * Real.pi * Real.exp 1 * c ^ 2) *
          (Real.pi / 2) =
        (Real.pi ^ 2 * c ^ 2) * Real.exp 1 := by
    ring
  calc
    Real.log (2 * Real.pi * Real.exp 1 * c ^ 2) +
        (Real.log (Real.pi / 2) - 1) =
      Real.log
        ((2 * Real.pi * Real.exp 1 * c ^ 2) *
          (Real.pi / 2)) - 1 := by
        rw [Real.log_mul hleft hright]
        ring
    _ = Real.log (Real.pi ^ 2 * c ^ 2) := by
      rw [hfactor,
        Real.log_mul
          (show Real.pi ^ 2 * c ^ 2 ≠ 0 by positivity)
          (show Real.exp (1 : ℝ) ≠ 0 by positivity),
        Real.log_exp]
      ring

theorem lowerPoissonEndpointSharpCoefficient_neg
    {c : ℝ} (hc : 0 < c)
    (hsharp : c < Real.pi⁻¹) :
    Real.log (2 * Real.pi * Real.exp 1 * c ^ 2) +
      limitingPoissonEndpointExpectation < 0 := by
  rw [lowerPoissonEndpointSharpCoefficient_eq hc]
  have hproduct : Real.pi * c < 1 := by
    have hdiv : c < 1 / Real.pi := by
      simpa [one_div] using! hsharp
    have h := (lt_div_iff₀ Real.pi_pos).mp hdiv
    nlinarith
  have hpositive : 0 < Real.pi * c :=
    mul_pos Real.pi_pos hc
  have hbelow : Real.pi ^ 2 * c ^ 2 < 1 := by
    have hfactor :
        0 < (1 - Real.pi * c) *
          (1 + Real.pi * c) :=
      mul_pos (sub_pos.mpr hproduct) (by linarith)
    nlinarith
  exact Real.log_neg (by positivity) hbelow

theorem tendsto_lowerPoissonEndpointSharpCoefficient
    {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun σ : ℝ =>
        Real.log (2 * Real.pi * Real.exp 1 * c ^ 2) +
          lowerPoissonEndpointExpectation σ)
      (𝓝[<] 1)
      (𝓝 (Real.log (Real.pi ^ 2 * c ^ 2))) := by
  rw [← lowerPoissonEndpointSharpCoefficient_eq hc]
  exact tendsto_const_nhds.add
    tendsto_lowerPoissonEndpointExpectation

theorem eventually_lowerPoissonEndpointSharpCoefficient_neg
    {c : ℝ} (hc : 0 < c)
    (hsharp : c < Real.pi⁻¹) :
    ∀ᶠ σ : ℝ in 𝓝[<] 1,
      Real.log (2 * Real.pi * Real.exp 1 * c ^ 2) +
        lowerPoissonEndpointExpectation σ < 0 := by
  have hlimit := tendsto_lowerPoissonEndpointSharpCoefficient hc
  have hnegative : Real.log (Real.pi ^ 2 * c ^ 2) < 0 := by
    rw [← lowerPoissonEndpointSharpCoefficient_eq hc]
    exact lowerPoissonEndpointSharpCoefficient_neg hc hsharp
  exact hlimit (Iio_mem_nhds hnegative)

#print axioms eventually_lowerPoissonEndpointSharpCoefficient_neg

end

end CohnElkies

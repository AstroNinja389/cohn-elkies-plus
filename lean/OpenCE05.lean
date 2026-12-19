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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 23372–28566.
import OpenCE04

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology

def radialCriticalLogProfile {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (u : ℝ) : ℂ :=
  Real.exp (-((d : ℝ) / 2) * u) •
    radialProfile hd f (Real.exp (-u))

theorem radialCriticalLogProfile_eq_reflected_tilt {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (u : ℝ) :
    radialCriticalLogProfile hd f u =
      schwartzExponentialTilt (radialSchwartzProfile hd f)
        ((d : ℝ) / 2) 1 (-u) := by
  simp [radialCriticalLogProfile, schwartzExponentialTilt,
    radialSchwartzProfile_apply, mul_neg]

theorem radialCriticalLogProfile_integrable {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) :
    Integrable (radialCriticalLogProfile hd f) := by
  have hdimension : 0 < (d : ℝ) / 2 :=
    div_pos (by exact_mod_cast hd) (by norm_num)
  have h := (schwartzExponentialTilt_integrable
    (radialSchwartzProfile hd f) hdimension
    (show (0 : ℝ) < 1 by norm_num)).comp_neg
  apply h.congr
  filter_upwards [] with u
  exact (radialCriticalLogProfile_eq_reflected_tilt hd f u).symm

theorem radialCriticalLogProfile_continuous {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) :
    Continuous (radialCriticalLogProfile hd f) := by
  unfold radialCriticalLogProfile
  exact (by fun_prop :
    Continuous (fun u : ℝ => Real.exp (-((d : ℝ) / 2) * u))).smul
      ((radialProfile_continuous hd f).comp
        (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u))))

theorem radialCriticalLogProfile_fourier_integrable {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) :
    Integrable (𝓕 (radialCriticalLogProfile hd f) : ℝ → ℂ) := by
  have hdimension : 0 < (d : ℝ) / 2 :=
    div_pos (by exact_mod_cast hd) (by norm_num)
  let G : ℝ → ℂ :=
    schwartzExponentialTilt (radialSchwartzProfile hd f)
      ((d : ℝ) / 2) 1
  have hG : Integrable (𝓕 G : ℝ → ℂ) :=
    schwartzExponentialTilt_fourier_integrable
      (radialSchwartzProfile hd f) hdimension
      (show (0 : ℝ) < 1 by norm_num)
  have hneg := hG.comp_neg
  apply hneg.congr
  filter_upwards [] with u
  have hprofile :
      radialCriticalLogProfile hd f =
        (fun v : ℝ => G (-v)) := by
    funext v
    exact radialCriticalLogProfile_eq_reflected_tilt hd f v
  rw [hprofile]
  simpa [Function.comp_def, G] using!
    (Real.fourier_comp_linearIsometry
      (LinearIsometryEquiv.neg ℝ) G u).symm

theorem radialMellinFrequency_eq_criticalLogFourier {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (t : ℝ) :
    radialMellinFrequency hd f t =
      (𝓕 (radialCriticalLogProfile hd f) : ℝ → ℂ)
        (-t / (2 * Real.pi)) := by
  exact radialMellinFrequency_eq_fourier hd f t

theorem plusSaddleFourierData_continuous {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (plusSaddleFourierData ε ℓ) := by
  unfold plusSaddleFourierData
  exact (plusSaddleSpectrum_continuous hε hℓ horder).comp
    (by fun_prop)

theorem minusSaddleFourierData_continuous {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (minusSaddleFourierData ε ℓ) := by
  unfold minusSaddleFourierData
  exact (minusSaddleSpectrum_continuous hε hℓ horder).comp
    (by fun_prop)

theorem plusSaddleFourierData_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Integrable (plusSaddleFourierData ε ℓ) := by
  have hnorm : Integrable
      (fun y : ℝ => ‖plusSaddleFourierData ε ℓ y‖) := by
    simpa using!
      plusSaddleFourierData_norm_moment_integrable hε hℓ horder 0
  exact (integrable_norm_iff
    (plusSaddleFourierData_continuous
      hε hℓ horder).aestronglyMeasurable).mp hnorm

theorem minusSaddleFourierData_integrable {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Integrable (minusSaddleFourierData ε ℓ) := by
  have hnorm : Integrable
      (fun y : ℝ => ‖minusSaddleFourierData ε ℓ y‖) := by
    simpa using!
      minusSaddleFourierData_norm_moment_integrable hε hℓ horder 0
  exact (integrable_norm_iff
    (minusSaddleFourierData_continuous
      hε hℓ horder).aestronglyMeasurable).mp hnorm

theorem radialProfile_eq_plusSaddleProfile_of_source
    {ε : ℝ} {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = plusSaddleFunction ε d x)
    {r : ℝ} (hr : 0 ≤ r) :
    radialProfile hd f r = plusSaddleProfile ε ((d : ℝ) / 2) r := by
  unfold radialProfile
  rw [hf]
  simp [plusSaddleFunction, norm_smul,
    norm_radialUnitDirection hd, abs_of_nonneg hr]

theorem radialProfile_eq_minusSaddleProfile_of_source
    {ε : ℝ} {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = minusSaddleFunction ε d x)
    {r : ℝ} (hr : 0 ≤ r) :
    radialProfile hd f r = minusSaddleProfile ε ((d : ℝ) / 2) r := by
  unfold radialProfile
  rw [hf]
  simp [minusSaddleFunction, norm_smul,
    norm_radialUnitDirection hd, abs_of_nonneg hr]

theorem exp_neg_rpow_neg_half_dimension {d : ℕ} (u : ℝ) :
    (Real.exp (-u)) ^ (-((d : ℝ) / 2)) =
      Real.exp (((d : ℝ) / 2) * u) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp]
  congr 1
  ring

theorem plusSaddleCriticalLogProfile_eq_fourierInv
    {ε : ℝ} {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = plusSaddleFunction ε d x) :
    radialCriticalLogProfile hd f =
      (𝓕⁻ (plusSaddleFourierData ε ((d : ℝ) / 2)) : ℝ → ℂ) := by
  funext u
  unfold radialCriticalLogProfile
  rw [radialProfile_eq_plusSaddleProfile_of_source
    hd f hf (Real.exp_pos (-u)).le]
  rw [plusSaddleProfile_eq_fourier ε ((d : ℝ) / 2)
    (Real.exp_pos (-u))]
  rw [exp_neg_rpow_neg_half_dimension,
    Real.log_exp, Real.fourierInv_eq_fourier_neg]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem minusSaddleCriticalLogProfile_eq_fourierInv
    {ε : ℝ} {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = minusSaddleFunction ε d x) :
    radialCriticalLogProfile hd f =
      (𝓕⁻ (minusSaddleFourierData ε ((d : ℝ) / 2)) : ℝ → ℂ) := by
  funext u
  unfold radialCriticalLogProfile
  rw [radialProfile_eq_minusSaddleProfile_of_source
    hd f hf (Real.exp_pos (-u)).le]
  rw [minusSaddleProfile_eq_fourier ε ((d : ℝ) / 2)
    (Real.exp_pos (-u))]
  rw [exp_neg_rpow_neg_half_dimension,
    Real.log_exp, Real.fourierInv_eq_fourier_neg]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem plusSaddleFourierData_fourier_integrable_of_source
    {ε : ℝ} {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = plusSaddleFunction ε d x) :
    Integrable
      (𝓕 (plusSaddleFourierData ε ((d : ℝ) / 2)) : ℝ → ℂ) := by
  have hlog := (radialCriticalLogProfile_integrable hd f).comp_neg
  apply hlog.congr
  filter_upwards [] with u
  have h := congrFun
    (plusSaddleCriticalLogProfile_eq_fourierInv hd f hf) (-u)
  simpa [Real.fourierInv_eq_fourier_neg] using! h

theorem minusSaddleFourierData_fourier_integrable_of_source
    {ε : ℝ} {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = minusSaddleFunction ε d x) :
    Integrable
      (𝓕 (minusSaddleFourierData ε ((d : ℝ) / 2)) : ℝ → ℂ) := by
  have hlog := (radialCriticalLogProfile_integrable hd f).comp_neg
  apply hlog.congr
  filter_upwards [] with u
  have h := congrFun
    (minusSaddleCriticalLogProfile_eq_fourierInv hd f hf) (-u)
  simpa [Real.fourierInv_eq_fourier_neg] using! h

theorem plusSaddle_radialMellinFrequency_of_source
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = plusSaddleFunction ε d x)
    (t : ℝ) :
    radialMellinFrequency hd f t =
      plusSaddleSpectrum ε ((d : ℝ) / 2) t := by
  have hdimension : 0 < (d : ℝ) / 2 :=
    div_pos (by exact_mod_cast hd) (by norm_num)
  have hdata := plusSaddleFourierData_integrable
    hε hdimension horder
  have hfourier := plusSaddleFourierData_fourier_integrable_of_source
    hd f hf
  have hcontinuous := plusSaddleFourierData_continuous
    hε hdimension horder
  rw [radialMellinFrequency_eq_criticalLogFourier,
    plusSaddleCriticalLogProfile_eq_fourierInv hd f hf]
  rw [hdata.fourier_fourierInv_eq hfourier
    hcontinuous.continuousAt]
  unfold plusSaddleFourierData
  congr 1
  field_simp [Real.pi_ne_zero]

theorem minusSaddle_radialMellinFrequency_of_source
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = minusSaddleFunction ε d x)
    (t : ℝ) :
    radialMellinFrequency hd f t =
      minusSaddleSpectrum ε ((d : ℝ) / 2) t := by
  have hdimension : 0 < (d : ℝ) / 2 :=
    div_pos (by exact_mod_cast hd) (by norm_num)
  have hdata := minusSaddleFourierData_integrable
    hε hdimension horder
  have hfourier := minusSaddleFourierData_fourier_integrable_of_source
    hd f hf
  have hcontinuous := minusSaddleFourierData_continuous
    hε hdimension horder
  rw [radialMellinFrequency_eq_criticalLogFourier,
    minusSaddleCriticalLogProfile_eq_fourierInv hd f hf]
  rw [hdata.fourier_fourierInv_eq hfourier
    hcontinuous.continuousAt]
  unfold minusSaddleFourierData
  congr 1
  field_simp [Real.pi_ne_zero]

theorem radialMellinFrequency_injective {d : ℕ}
    (hd : 0 < d) {f g : TestFunction d}
    (hf : IsRadial f) (hg : IsRadial g)
    (hfrequency : ∀ t : ℝ,
      radialMellinFrequency hd f t =
        radialMellinFrequency hd g t) :
    f = g := by
  have hfourier :
      (𝓕 (radialCriticalLogProfile hd f) : ℝ → ℂ) =
        (𝓕 (radialCriticalLogProfile hd g) : ℝ → ℂ) := by
    funext ξ
    have h := hfrequency (-(2 * Real.pi * ξ))
    rw [radialMellinFrequency_eq_criticalLogFourier,
      radialMellinFrequency_eq_criticalLogFourier] at h
    rw [show -(-(2 * Real.pi * ξ)) / (2 * Real.pi) = ξ by field_simp [Real.pi_ne_zero]] at h
    exact h
  have hlog : radialCriticalLogProfile hd f =
      radialCriticalLogProfile hd g := by
    funext u
    calc
      radialCriticalLogProfile hd f u =
          (𝓕⁻ (𝓕 (radialCriticalLogProfile hd f) : ℝ → ℂ) :
            ℝ → ℂ) u :=
        ((radialCriticalLogProfile_integrable hd f).fourierInv_fourier_eq
          (radialCriticalLogProfile_fourier_integrable hd f)
          (radialCriticalLogProfile_continuous hd f).continuousAt).symm
      _ = (𝓕⁻ (𝓕 (radialCriticalLogProfile hd g) : ℝ → ℂ) :
            ℝ → ℂ) u := by rw [hfourier]
      _ = radialCriticalLogProfile hd g u :=
        (radialCriticalLogProfile_integrable hd g).fourierInv_fourier_eq
          (radialCriticalLogProfile_fourier_integrable hd g)
          (radialCriticalLogProfile_continuous hd g).continuousAt
  have hpositive (r : ℝ) (hr : 0 < r) :
      radialProfile hd f r = radialProfile hd g r := by
    have h := congrFun hlog (-Real.log r)
    simp only [radialCriticalLogProfile, neg_neg,
      Real.exp_log hr, Complex.real_smul] at h
    apply mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr
        (Real.exp_ne_zero (-((d : ℝ) / 2) * -Real.log r)))
    exact h
  have heventually :
      radialProfile hd f =ᶠ[𝓝[>] (0 : ℝ)]
        radialProfile hd g := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hpositive r hr
  have hleft :
      Tendsto (radialProfile hd f)
        (𝓝[>] (0 : ℝ)) (𝓝 (radialProfile hd f 0)) :=
    (radialProfile_continuous hd f).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hright :
      Tendsto (radialProfile hd f)
        (𝓝[>] (0 : ℝ)) (𝓝 (radialProfile hd g 0)) :=
    ((radialProfile_continuous hd g).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' heventually.symm
  have hzero : radialProfile hd f 0 = radialProfile hd g 0 :=
    tendsto_nhds_unique hleft hright
  apply SchwartzMap.ext
  intro x
  by_cases hx : x = 0
  · subst x
    simpa using! hzero
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc
      f x = radialProfile hd f ‖x‖ :=
        (radialProfile_norm hd f hf x).symm
      _ = radialProfile hd g ‖x‖ := hpositive ‖x‖ hr
      _ = g x := radialProfile_norm hd g hg x

theorem plusSaddle_radial_of_source {ε : ℝ} {d : ℕ}
    (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = plusSaddleFunction ε d x) :
    IsRadial f := by
  intro x y hxy
  rw [hf x, hf y]
  exact plusSaddleFunction_radial ε d x y hxy

theorem minusSaddle_radial_of_source {ε : ℝ} {d : ℕ}
    (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = minusSaddleFunction ε d x) :
    IsRadial f := by
  intro x y hxy
  rw [hf x, hf y]
  exact minusSaddleFunction_radial ε d x y hxy

theorem plusSaddle_real_of_source {ε : ℝ} {d : ℕ}
    (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = plusSaddleFunction ε d x) :
    IsRealValued f := by
  intro x
  rw [hf x]
  exact plusSaddleFunction_real ε d x

theorem minusSaddle_real_of_source {ε : ℝ} {d : ℕ}
    (f : TestFunction d)
    (hf : ∀ x : Euclidean d, f x = minusSaddleFunction ε d x) :
    IsRealValued f := by
  intro x
  rw [hf x]
  exact minusSaddleFunction_real ε d x

theorem saddleSource_fourier_minus_eq_plus
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (fminus fplus : TestFunction d)
    (hminus : ∀ x : Euclidean d,
      fminus x = minusSaddleFunction ε d x)
    (hplus : ∀ x : Euclidean d,
      fplus x = plusSaddleFunction ε d x) :
    (𝓕 fminus : TestFunction d) = fplus := by
  have hdimension : 0 < (d : ℝ) / 2 :=
    div_pos (by exact_mod_cast hd) (by norm_num)
  have hrminus : IsRadial fminus :=
    minusSaddle_radial_of_source fminus hminus
  have hrplus : IsRadial fplus :=
    plusSaddle_radial_of_source fplus hplus
  apply radialMellinFrequency_injective hd
    (gaussianMellin_fourier_radial hrminus) hrplus
  intro t
  calc
    radialMellinFrequency hd
        (𝓕 fminus : TestFunction d) t =
      mellinMultiplier ((d : ℝ) / 2) t *
        radialMellinFrequency hd fminus (-t) :=
      radialMellinMultiplier hd fminus hrminus t
    _ = mellinMultiplier ((d : ℝ) / 2) t *
        minusSaddleSpectrum ε ((d : ℝ) / 2) (-t) := by
      rw [minusSaddle_radialMellinFrequency_of_source
        hε hd horder fminus hminus]
    _ = plusSaddleSpectrum ε ((d : ℝ) / 2) t :=
      mellinMultiplier_mul_minusSaddleSpectrum_neg hdimension t
    _ = radialMellinFrequency hd fplus t :=
      (plusSaddle_radialMellinFrequency_of_source
        hε hd horder fplus hplus t).symm

theorem saddleSource_zero_pos
    {ε : ℝ} (hε : 0 < ε) {d : ℕ}
    (fminus fplus : TestFunction d)
    (hminus : ∀ x : Euclidean d,
      fminus x = minusSaddleFunction ε d x)
    (hplus : ∀ x : Euclidean d,
      fplus x = plusSaddleFunction ε d x) :
    0 < (fminus (0 : Euclidean d)).re ∧
      0 < (fplus (0 : Euclidean d)).re := by
  rw [hminus, hplus]
  exact (saddleFunction_zero_pos hε d).symm

theorem saddleSource_zero_eq {ε : ℝ} {d : ℕ}
    (fminus fplus : TestFunction d)
    (hminus : ∀ x : Euclidean d,
      fminus x = minusSaddleFunction ε d x)
    (hplus : ∀ x : Euclidean d,
      fplus x = plusSaddleFunction ε d x) :
    fminus (0 : Euclidean d) = fplus (0 : Euclidean d) := by
  rw [hminus, hplus, minusSaddleFunction_zero,
    plusSaddleFunction_zero]

def saddleSourceAdmissible
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {R : ℝ} (hR : 0 < R)
    (fminus fplus : TestFunction d)
    (hminus : ∀ x : Euclidean d,
      fminus x = minusSaddleFunction ε d x)
    (hplus : ∀ x : Euclidean d,
      fplus x = plusSaddleFunction ε d x)
    (hplusnonneg : ∀ x : Euclidean d,
      0 ≤ (plusSaddleFunction ε d x).re)
    (hminusoutside : ∀ x : Euclidean d,
      R ≤ ‖x‖ → (minusSaddleFunction ε d x).re ≤ 0) :
    Admissible d := by
  have hfourier : (𝓕 fminus : TestFunction d) = fplus :=
    saddleSource_fourier_minus_eq_plus
      hε hd horder fminus fplus hminus hplus
  have hrealplus : IsRealValued fplus :=
    plusSaddle_real_of_source fplus hplus
  have hnonneg (ξ : Euclidean d) : 0 ≤ (fplus ξ).re := by
    rw [hplus ξ]
    exact hplusnonneg ξ
  have hzero : 0 < (fplus (0 : Euclidean d)).re :=
    (saddleSource_zero_pos hε fminus fplus hminus hplus).2
  refine
    { function := dilate fminus R hR
      real := (minusSaddle_real_of_source fminus hminus).dilate R hR
      radial := (minusSaddle_radial_of_source fminus hminus).dilate R hR
      fourier_real := ?_
      fourier_nonneg := ?_
      fourier_zero_pos := ?_
      outside_nonpos := ?_ }
  · intro ξ
    rw [fourier_dilate_apply, hfourier, Complex.smul_im,
      hrealplus (R⁻¹ • ξ)]
    simp
  · intro ξ
    rw [fourier_dilate_apply, hfourier, Complex.smul_re]
    simpa [smul_eq_mul] using!
      mul_nonneg
        (inv_nonneg.mpr (pow_nonneg hR.le d))
        (hnonneg (R⁻¹ • ξ))
  · rw [fourier_dilate_zero, hfourier, Complex.smul_re]
    simpa [smul_eq_mul] using!
      mul_pos (inv_pos.mpr (pow_pos hR d)) hzero
  · intro x hx
    change (fminus (R • x)).re ≤ 0
    rw [hminus]
    apply hminusoutside
    have hscaled := mul_le_mul_of_nonneg_left hx hR.le
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hR] using! hscaled

@[simp] theorem saddleSourceAdmissible_function
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {R : ℝ} (hR : 0 < R)
    (fminus fplus : TestFunction d)
    (hminus : ∀ x : Euclidean d,
      fminus x = minusSaddleFunction ε d x)
    (hplus : ∀ x : Euclidean d,
      fplus x = plusSaddleFunction ε d x)
    (hplusnonneg : ∀ x : Euclidean d,
      0 ≤ (plusSaddleFunction ε d x).re)
    (hminusoutside : ∀ x : Euclidean d,
      R ≤ ‖x‖ → (minusSaddleFunction ε d x).re ≤ 0) :
    (saddleSourceAdmissible hε hd horder hR
      fminus fplus hminus hplus hplusnonneg
      hminusoutside).function = dilate fminus R hR := by
  rfl

theorem saddleSourceAdmissible_quotient
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {R : ℝ} (hR : 0 < R)
    (fminus fplus : TestFunction d)
    (hminus : ∀ x : Euclidean d,
      fminus x = minusSaddleFunction ε d x)
    (hplus : ∀ x : Euclidean d,
      fplus x = plusSaddleFunction ε d x)
    (hplusnonneg : ∀ x : Euclidean d,
      0 ≤ (plusSaddleFunction ε d x).re)
    (hminusoutside : ∀ x : Euclidean d,
      R ≤ ‖x‖ → (minusSaddleFunction ε d x).re ≤ 0) :
    quotient (saddleSourceAdmissible hε hd horder hR
      fminus fplus hminus hplus hplusnonneg
      hminusoutside) = R ^ d := by
  have hfourier : (𝓕 fminus : TestFunction d) = fplus :=
    saddleSource_fourier_minus_eq_plus
      hε hd horder fminus fplus hminus hplus
  have hzero : 0 < (fplus (0 : Euclidean d)).re :=
    (saddleSource_zero_pos hε fminus fplus hminus hplus).2
  have hpow : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  unfold quotient
  rw [saddleSourceAdmissible_function
    hε hd horder hR fminus fplus hminus hplus
    hplusnonneg hminusoutside]
  rw [dilate_zero]
  change (fminus (0 : Euclidean d)).re /
    ((𝓕 (dilate fminus R hR) : TestFunction d)
      (0 : Euclidean d)).re = R ^ d
  rw [fourier_dilate_zero, hfourier,
    saddleSource_zero_eq fminus fplus hminus hplus,
    Complex.smul_re]
  simp only [smul_eq_mul]
  field_simp [hpow, hzero.ne']

theorem saddleSourceAdmissible_normalizedCost
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {R : ℝ} (hR : 0 < R)
    (fminus fplus : TestFunction d)
    (hminus : ∀ x : Euclidean d,
      fminus x = minusSaddleFunction ε d x)
    (hplus : ∀ x : Euclidean d,
      fplus x = plusSaddleFunction ε d x)
    (hplusnonneg : ∀ x : Euclidean d,
      0 ≤ (plusSaddleFunction ε d x).re)
    (hminusoutside : ∀ x : Euclidean d,
      R ≤ ‖x‖ → (minusSaddleFunction ε d x).re ≤ 0) :
    normalizedCost (saddleSourceAdmissible hε hd horder hR
      fminus fplus hminus hplus hplusnonneg
      hminusoutside) = R / Real.sqrt (d : ℝ) := by
  calc
    normalizedCost (saddleSourceAdmissible hε hd horder hR
        fminus fplus hminus hplus hplusnonneg
        hminusoutside) =
      (R ^ d : ℝ) ^ ((d : ℝ)⁻¹) /
        Real.sqrt (d : ℝ) := by
      unfold normalizedCost
      rw [saddleSourceAdmissible_quotient
        hε hd horder hR fminus fplus hminus hplus
        hplusnonneg hminusoutside]
    _ = R / Real.sqrt (d : ℝ) := by
      congr 1
      rw [← Real.rpow_natCast_mul hR.le]
      rw [mul_inv_cancel₀ (by exact_mod_cast hd.ne'),
        Real.rpow_one]

def saddleDigamma (x : ℝ) : ℝ :=
  deriv (Real.log ∘ Real.Gamma) x

def saddleLogRadius (ε : ℝ) (d : ℕ) (u : ℝ) : ℝ :=
  -(Real.log Real.pi) / 2 +
    saddleDigamma (((d : ℝ) / 2) * (1 + u) / 2) / 2 +
    (∫ a in shortCutoff ε..shortEndpoint ε,
      shortShellDensity ε a * a * Real.sinh (u * a)) +
    (∫ a in shellLocation ε..shellLocation ε + 1,
      positiveShellDensity ε a * a * Real.sinh (u * a))

def saddleSourceRadius (ε : ℝ) (d : ℕ) : ℝ :=
  Real.exp (saddleLogRadius ε d (1 + ε / 4))

theorem saddleSourceRadius_pos (ε : ℝ) (d : ℕ) :
    0 < saddleSourceRadius ε d := by
  exact Real.exp_pos _

theorem saddleLogGamma_add_one {x : ℝ} (hx : 0 < x) :
    (Real.log ∘ Real.Gamma) (x + 1) =
      (Real.log ∘ Real.Gamma) x + Real.log x := by
  simp only [Function.comp_apply, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

theorem saddleLogGamma_differentiableAt {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := by
  exact (Real.differentiableAt_Gamma
    (fun n => ne_of_gt (by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith))).log (Real.Gamma_pos_of_pos hx).ne'

theorem saddleDigamma_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ saddleDigamma x ∧
      saddleDigamma x ≤ Real.log x := by
  have hxpositive : 0 < x := by linarith
  have hxprevious : 0 < x - 1 := by linarith
  have hnext : 0 < x + 1 := by linarith
  have hdiff := saddleLogGamma_differentiableAt hxpositive
  constructor
  · have hconv := Real.convexOn_log_Gamma.slope_le_deriv
      (show x - 1 ∈ Ioi (0 : ℝ) from hxprevious)
      (show x ∈ Ioi (0 : ℝ) from hxpositive)
      (show x - 1 < x by linarith) hdiff
    have hrec := saddleLogGamma_add_one hxprevious
    have hshift : (x - 1) + 1 = x := by ring
    rw [hshift] at hrec
    unfold saddleDigamma
    rw [slope_def_field] at hconv
    have hden : x - (x - 1) = (1 : ℝ) := by ring
    rw [hden, div_one, hrec] at hconv
    simpa using! hconv
  · have hconv := Real.convexOn_log_Gamma.deriv_le_slope
      (show x ∈ Ioi (0 : ℝ) from hxpositive)
      (show x + 1 ∈ Ioi (0 : ℝ) from hnext)
      (show x < x + 1 by linarith) hdiff
    have hrec := saddleLogGamma_add_one hxpositive
    unfold saddleDigamma
    rw [slope_def_field] at hconv
    have hden : (x + 1) - x = (1 : ℝ) := by ring
    rw [hden, div_one, hrec] at hconv
    simpa using! hconv

theorem tendsto_saddleDigamma_sub_log :
    Tendsto (fun x : ℝ => saddleDigamma x - Real.log x)
      atTop (𝓝 (0 : ℝ)) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹)
      atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hargument : Tendsto (fun x : ℝ => 1 - x⁻¹)
      atTop (𝓝 (1 : ℝ)) := by
    simpa using! (tendsto_const_nhds.sub hinv)
  have hlog : Tendsto (fun x : ℝ =>
      Real.log (1 - x⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    convert! (Real.continuousAt_log
      (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp
        hargument using 1
    all_goals simp
  have hlower : Tendsto (fun x : ℝ =>
      Real.log (x - 1) - Real.log x)
      atTop (𝓝 (0 : ℝ)) := by
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxzero : x ≠ 0 := by linarith
    have hxprevious : x - 1 ≠ 0 := by linarith
    rw [← Real.log_div hxprevious hxzero]
    congr 1
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower (tendsto_const_nhds (x := (0 : ℝ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact sub_le_sub_right (saddleDigamma_bounds hx).1 _
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact sub_nonpos.mpr (saddleDigamma_bounds hx).2

theorem saddle_exp_half_log_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [← Real.log_sqrt hx.le,
    Real.exp_log (Real.sqrt_pos.2 hx)]

def saddleCriticalGammaArgument (ε : ℝ) (d : ℕ) : ℝ :=
  ((d : ℝ) / 2) * (2 + ε / 4) / 2

theorem saddleCriticalGammaArgument_pos {ε : ℝ}
    (hε : 0 < ε) {d : ℕ} (hd : 0 < d) :
    0 < saddleCriticalGammaArgument ε d := by
  unfold saddleCriticalGammaArgument
  positivity

theorem tendsto_saddleCriticalGammaArgument_atTop
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (saddleCriticalGammaArgument ε)
      atTop atTop := by
  have hc : 0 < (2 + ε / 4) / 4 := by positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hc
  refine h.congr' ?_
  filter_upwards [] with d
  unfold saddleCriticalGammaArgument
  ring

theorem saddleLogRadius_critical_eq (ε : ℝ) (d : ℕ) :
    saddleLogRadius ε d (1 + ε / 4) =
      -(Real.log Real.pi) / 2 +
        saddleDigamma (saddleCriticalGammaArgument ε d) / 2 +
        shortShellRadiusContribution ε +
        positiveShellRadiusContribution ε := by
  unfold saddleLogRadius saddleCriticalGammaArgument
    shortShellRadiusContribution shortShellRadiusIntegrand
    positiveShellRadiusContribution
  congr 2
  ring_nf

theorem saddleSourceRadius_div_sqrt_eq
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 0 < d) :
    saddleSourceRadius ε d / Real.sqrt (d : ℝ) =
      Real.exp ((saddleDigamma (saddleCriticalGammaArgument ε d) -
          Real.log (saddleCriticalGammaArgument ε d)) / 2) *
        limitingSaddleRadius ε := by
  let a : ℝ := 2 + ε / 4
  let m : ℝ := saddleCriticalGammaArgument ε d
  let S : ℝ := shortShellRadiusContribution ε +
    positiveShellRadiusContribution ε
  have ha : 0 < a := by
    try dsimp [a]
    positivity
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : 0 < m := saddleCriticalGammaArgument_pos hε hd
  have hquotient : 0 < a / (4 * Real.pi) := by positivity
  have hmformula : m = (d : ℝ) * a / 4 := by
    try dsimp [m, a, saddleCriticalGammaArgument]
    ring
  have hlogm : Real.log m =
      Real.log (d : ℝ) + Real.log a - Real.log (4 : ℝ) := by
    rw [hmformula,
      Real.log_div (mul_ne_zero hdreal.ne' ha.ne')
        (by norm_num : (4 : ℝ) ≠ 0),
      Real.log_mul hdreal.ne' ha.ne']
  have hlogquotient :
      Real.log (a / (4 * Real.pi)) =
        Real.log a - Real.log (4 : ℝ) - Real.log Real.pi := by
    rw [Real.log_div ha.ne'
      (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
        Real.pi_ne_zero),
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
        Real.pi_ne_zero]
    ring
  have hv : saddleLogRadius ε d (1 + ε / 4) =
      -(Real.log Real.pi) / 2 +
        saddleDigamma m / 2 + S := by
    rw [saddleLogRadius_critical_eq]
    try dsimp [m, S]
    ring
  calc
    saddleSourceRadius ε d / Real.sqrt (d : ℝ) =
      Real.exp
        (-(Real.log Real.pi) / 2 +
          saddleDigamma m / 2 + S -
          Real.log (d : ℝ) / 2) := by
      unfold saddleSourceRadius
      rw [hv, ← saddle_exp_half_log_eq_sqrt hdreal,
        ← Real.exp_sub]
    _ = Real.exp
        ((saddleDigamma m - Real.log m) / 2 +
          Real.log (a / (4 * Real.pi)) / 2 + S) := by
      congr 1
      rw [hlogm, hlogquotient]
      ring
    _ = Real.exp ((saddleDigamma m - Real.log m) / 2) *
          Real.sqrt (a / (4 * Real.pi)) * Real.exp S := by
      rw [Real.exp_add, Real.exp_add,
        saddle_exp_half_log_eq_sqrt hquotient]
    _ = Real.exp
          ((saddleDigamma (saddleCriticalGammaArgument ε d) -
            Real.log (saddleCriticalGammaArgument ε d)) / 2) *
          limitingSaddleRadius ε := by
      unfold limitingSaddleRadius
      try dsimp [m, a, S]
      ring

theorem tendsto_saddleSourceRadius_normalized
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun d : ℕ =>
        saddleSourceRadius ε d / Real.sqrt (d : ℝ))
      atTop (𝓝 (limitingSaddleRadius ε)) := by
  have hargument := tendsto_saddleDigamma_sub_log.comp
    (tendsto_saddleCriticalGammaArgument_atTop hε)
  have hhalf : Tendsto
      (fun d : ℕ =>
        (saddleDigamma (saddleCriticalGammaArgument ε d) -
          Real.log (saddleCriticalGammaArgument ε d)) / 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using! hargument.div_const (2 : ℝ)
  have hcorrection : Tendsto
      (fun d : ℕ =>
        Real.exp
          ((saddleDigamma (saddleCriticalGammaArgument ε d) -
            Real.log (saddleCriticalGammaArgument ε d)) / 2))
      atTop (𝓝 (1 : ℝ)) := by
    simpa using! hhalf.rexp
  have htarget : Tendsto
      (fun d : ℕ =>
        Real.exp
          ((saddleDigamma (saddleCriticalGammaArgument ε d) -
            Real.log (saddleCriticalGammaArgument ε d)) / 2) *
          limitingSaddleRadius ε)
      atTop (𝓝 (limitingSaddleRadius ε)) := by
    simpa using! hcorrection.mul_const (limitingSaddleRadius ε)
  refine htarget.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  exact (saddleSourceRadius_div_sqrt_eq hε hd).symm

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

def saddleSourceMellinContour (ℓ u T : ℝ) : ℂ :=
  ((ℓ * (1 + u) : ℝ) : ℂ) -
    Complex.I * ((ℓ * T : ℝ) : ℂ)

theorem saddleSourceMellinContour_shellArgument
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u T : ℝ) :
    Complex.I *
        (saddleSourceMellinContour ℓ u T - (ℓ : ℂ)) /
          (ℓ : ℂ) =
      (T : ℂ) + Complex.I * (u : ℂ) := by
  have hℓcomplex : (ℓ : ℂ) ≠ 0 := by
    exact_mod_cast hℓ.ne'
  unfold saddleSourceMellinContour
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem saddleSourceMellinContour_gammaArgument
    (ℓ u T : ℝ) :
    saddleSourceMellinContour ℓ u T / 2 =
      ((ℓ * (1 + u) / 2 : ℝ) : ℂ) -
        Complex.I * ((ℓ * T / 2 : ℝ) : ℂ) := by
  unfold saddleSourceMellinContour
  push_cast
  ring

theorem norm_saddleShellExponential_eq_exp_neg_damping
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ T u : ℝ) :
    ‖Complex.exp
      ((ℓ : ℂ) * mellinShellPhase ε
        ((T : ℂ) + Complex.I * (u : ℂ)))‖ =
      Real.exp (ℓ * realHyperbolicShellPhase ε u) *
        Real.exp
          (-(positiveShellDamping ε ℓ (u - 1) T -
            upperShortShellDamping ε ℓ (u - 1) T)) := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hphase := saddleShellPhase_damping_identity
    hε horder ℓ T u
  rw [← Real.exp_add]
  congr 1
  linarith

def saddleSourceShellDerivative (ε u : ℝ) : ℝ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    shortShellDensity ε a * a * Real.sinh (u * a)) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * a * Real.sinh (u * a))

theorem saddleSourceShellDerivative_one (ε : ℝ) :
    saddleSourceShellDerivative ε 1 =
      saddleShellDerivativeOne ε := by
  simp [saddleSourceShellDerivative, saddleShellDerivativeOne]

theorem saddleSourceShellDerivative_neg
    (ε u : ℝ) :
    saddleSourceShellDerivative ε (-u) =
      -saddleSourceShellDerivative ε u := by
  unfold saddleSourceShellDerivative
  have hshort :
      (∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * a *
          Real.sinh (-u * a)) =
        -(∫ a in shortCutoff ε..shortEndpoint ε,
          shortShellDensity ε a * a *
            Real.sinh (u * a)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro a ha
    change
      shortShellDensity ε a * a * Real.sinh (-u * a) =
        -(shortShellDensity ε a * a * Real.sinh (u * a))
    rw [neg_mul, Real.sinh_neg]
    ring
  have hpositive :
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * a *
          Real.sinh (-u * a)) =
        -(∫ a in shellLocation ε..shellLocation ε + 1,
          positiveShellDensity ε a * a *
            Real.sinh (u * a)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro a ha
    change
      positiveShellDensity ε a * a * Real.sinh (-u * a) =
        -(positiveShellDensity ε a * a * Real.sinh (u * a))
    rw [neg_mul, Real.sinh_neg]
    ring
  rw [hshort, hpositive]
  ring

theorem saddleLogRadius_eq_digamma_add_shellDerivative
    (ε : ℝ) (d : ℕ) (u : ℝ) :
    saddleLogRadius ε d u =
      -(Real.log Real.pi) / 2 +
        saddleDigamma (((d : ℝ) / 2) * (1 + u) / 2) / 2 +
          saddleSourceShellDerivative ε u := by
  unfold saddleLogRadius saddleSourceShellDerivative
  ring

def saddleSmallRadiusStarOrdinate (ε : ℝ) (d : ℕ) : ℝ :=
  let _sourceParameter : ℝ := ε
  show ℝ from
    -1 + Real.log ((d : ℝ) / 2) /
      (4 * ((d : ℝ) / 2))

def saddleSmallRadiusStar (ε : ℝ) (d : ℕ) : ℝ :=
  Real.exp
    (saddleLogRadius ε d
      (saddleSmallRadiusStarOrdinate ε d))

theorem saddleSmallRadiusStar_pos (ε : ℝ) (d : ℕ) :
    0 < saddleSmallRadiusStar ε d := by
  unfold saddleSmallRadiusStar
  exact Real.exp_pos _

theorem saddleSmallRadiusStar_gammaArgument
    {d : ℕ} (hd : 0 < d) (ε : ℝ) :
    ((d : ℝ) / 2) *
        (1 + saddleSmallRadiusStarOrdinate ε d) / 2 =
      Real.log ((d : ℝ) / 2) / 8 := by
  have hdreal : (d : ℝ) ≠ 0 := by
    exact_mod_cast hd.ne'
  unfold saddleSmallRadiusStarOrdinate
  field_simp
  ring

theorem saddleSourceShellDerivative_eq_deriv
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (u : ℝ) :
    saddleSourceShellDerivative ε u =
      deriv (realHyperbolicShellPhase ε) u := by
  have h :=
    (realHyperbolicShellPhase_hasDerivAt
      hε horder u).deriv
  unfold saddleSourceShellDerivative
  simpa [mul_comm] using! h.symm

theorem saddleSourceShellDerivative_contDiff_one
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiff ℝ (1 : WithTop ℕ∞)
      (saddleSourceShellDerivative ε) := by
  have hphase :
      ContDiff ℝ ((1 : WithTop ℕ∞) + 1)
        (realHyperbolicShellPhase ε) := by
    convert! realHyperbolicShellPhase_contDiff
      hε horder (2 : WithTop ℕ∞) using 1
  have hderiv :
      ContDiff ℝ (1 : WithTop ℕ∞)
        (deriv (realHyperbolicShellPhase ε)) :=
    (contDiff_succ_iff_deriv.mp hphase).2.2
  have heq :
      saddleSourceShellDerivative ε =
        deriv (realHyperbolicShellPhase ε) := by
    funext u
    exact saddleSourceShellDerivative_eq_deriv hε horder u
  rw [heq]
  exact hderiv

theorem saddleSmallRadiusVariable_star_eq
    {ε : ℝ} {d : ℕ} (hd : 0 < d) :
    saddleSmallRadiusVariable ε (saddleSmallRadiusStar ε d) =
      Real.exp
        (saddleDigamma
            (Real.log ((d : ℝ) / 2) / 8) +
          2 *
            (saddleShellDerivativeOne ε +
              saddleSourceShellDerivative ε
                (saddleSmallRadiusStarOrdinate ε d))) := by
  have hpi : Real.pi = Real.exp (Real.log Real.pi) :=
    (Real.exp_log Real.pi_pos).symm
  unfold saddleSmallRadiusVariable saddleSmallRadiusStar
  rw [saddleLogRadius_eq_digamma_add_shellDerivative,
    saddleSmallRadiusStar_gammaArgument hd ε]
  nth_rw 1 [hpi]
  rw [show (Real.exp
      (-(Real.log Real.pi) / 2 +
        saddleDigamma (Real.log ((d : ℝ) / 2) / 8) / 2 +
        saddleSourceShellDerivative ε
          (saddleSmallRadiusStarOrdinate ε d))) ^ 2 =
      Real.exp
        (2 * (-(Real.log Real.pi) / 2 +
          saddleDigamma (Real.log ((d : ℝ) / 2) / 8) / 2 +
          saddleSourceShellDerivative ε
            (saddleSmallRadiusStarOrdinate ε d))) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem saddleSourceShellDerivative_neg_one
    (ε : ℝ) :
    saddleSourceShellDerivative ε (-1) =
      -saddleShellDerivativeOne ε := by
  simpa [saddleSourceShellDerivative_one] using!
    saddleSourceShellDerivative_neg ε 1

theorem exists_saddleSourceShellDerivative_endpoint_bound
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (-1 : ℝ) 0,
        |saddleShellDerivativeOne ε +
          saddleSourceShellDerivative ε u| ≤
            C * (u + 1) := by
  have hcont :
      ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1)
        (saddleSourceShellDerivative ε)
        (Icc (-1 : ℝ) 0) := by
    convert! (saddleSourceShellDerivative_contDiff_one
      hε horder).contDiffOn using 1
  obtain ⟨C, hC⟩ :=
    exists_taylor_mean_remainder_bound
      (f := saddleSourceShellDerivative ε)
      (n := 0) hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro u hu
  have hbound := hC u hu
  simp only [taylor_within_zero_eval,
    Real.norm_eq_abs, Nat.zero_add, pow_one] at hbound
  rw [saddleSourceShellDerivative_neg_one] at hbound
  have hidentity :
      saddleShellDerivativeOne ε +
          saddleSourceShellDerivative ε u =
        saddleSourceShellDerivative ε u -
          -saddleShellDerivativeOne ε := by
    ring
  rw [hidentity]
  calc
    |saddleSourceShellDerivative ε u -
        -saddleShellDerivativeOne ε| ≤
      C * (u - -1) := hbound
    _ ≤ max C 0 * (u + 1) := by
      have hnonneg : 0 ≤ u + 1 := by
        linarith [hu.1]
      calc
        C * (u - -1) = C * (u + 1) := by ring
        _ ≤ max C 0 * (u + 1) :=
          mul_le_mul_of_nonneg_right
            (le_max_left _ _) hnonneg

theorem saddle_log_sq_le_four_mul
    {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 4 * x := by
  have hxpos : 0 < x := by linarith
  have hspos : 0 < Real.sqrt x :=
    Real.sqrt_pos.2 hxpos
  have hsquare := Real.sq_sqrt hxpos.le
  have hlogsplit :
      Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← hsquare, Real.log_pow]
    norm_num
  have hslog := Real.log_le_sub_one_of_pos hspos
  have hlognonnegative : 0 ≤ Real.log x :=
    Real.log_nonneg hx
  have hupper : Real.log x ≤ 2 * Real.sqrt x := by
    rw [hlogsplit]
    nlinarith
  have hfactor := mul_nonneg
    (sub_nonneg.mpr hupper)
    (add_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (Real.sqrt_nonneg x))
      hlognonnegative)
  nlinarith

theorem exists_saddleSmallRadiusStar_coordinate_bound
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ d : ℕ,
        8 < Real.log ((d : ℝ) / 2) →
          saddleSmallRadiusVariable ε
            (saddleSmallRadiusStar ε d) ≤
              Real.log ((d : ℝ) / 2) / 8 + C := by
  obtain ⟨K, hK, hKbound⟩ :=
    exists_saddleSourceShellDerivative_endpoint_bound
      hε horder
  let C : ℝ := K / 4 * Real.exp (K / 2)
  have hC : 0 ≤ C := by
    try dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro d hloglarge
  let ℓ : ℝ := (d : ℝ) / 2
  let m : ℝ := Real.log ℓ / 8
  let q : ℝ := Real.log ℓ / (4 * ℓ)
  let z : ℝ := 2 * K * q
  have hℓnonnegative : 0 ≤ ℓ := by
    try dsimp [ℓ]
    positivity
  have hlogpositive : 0 < Real.log ℓ := by
    try dsimp [ℓ]
    linarith
  have hℓone : 1 < ℓ :=
    (Real.log_pos_iff hℓnonnegative).mp hlogpositive
  have hℓ : 0 < ℓ := by linarith
  have hdreal : 0 < (d : ℝ) := by
    try dsimp [ℓ] at hℓ
    linarith
  have hd : 0 < d := by
    exact_mod_cast hdreal
  have hm : 1 < m := by
    try dsimp [m, ℓ]
    linarith
  have hmpositive : 0 < m := by linarith
  have hqnonnegative : 0 ≤ q := by
    try dsimp [q]
    positivity
  have hlogupper : Real.log ℓ ≤ ℓ := by
    linarith [Real.log_le_sub_one_of_pos hℓ]
  have hqbound : q ≤ 1 / 4 := by
    try dsimp [q]
    apply (div_le_iff₀ (show 0 < 4 * ℓ by positivity)).mpr
    nlinarith
  have hstar :
      saddleSmallRadiusStarOrdinate ε d = -1 + q := by
    rfl
  have huinterval :
      saddleSmallRadiusStarOrdinate ε d ∈
        Icc (-1 : ℝ) 0 := by
    rw [hstar]
    constructor <;> linarith
  have hshell :
      saddleShellDerivativeOne ε +
          saddleSourceShellDerivative ε
            (saddleSmallRadiusStarOrdinate ε d) ≤
        K * q := by
    calc
      saddleShellDerivativeOne ε +
          saddleSourceShellDerivative ε
            (saddleSmallRadiusStarOrdinate ε d) ≤
        |saddleShellDerivativeOne ε +
          saddleSourceShellDerivative ε
            (saddleSmallRadiusStarOrdinate ε d)| :=
          le_abs_self _
      _ ≤ K *
          (saddleSmallRadiusStarOrdinate ε d + 1) :=
        hKbound _ huinterval
      _ = K * q := by
        rw [hstar]
        ring
  have hznonnegative : 0 ≤ z := by
    try dsimp [z]
    positivity
  have hzupper : z ≤ K / 2 := by
    try dsimp [z]
    calc
      2 * K * q ≤ 2 * K * (1 / 4 : ℝ) := by
        gcongr
      _ = K / 2 := by ring
  have hlogquad := saddle_log_sq_le_four_mul hℓone.le
  have hmz : m * z ≤ K / 4 := by
    have hid :
        m * z =
          K * (Real.log ℓ) ^ 2 / (16 * ℓ) := by
      try dsimp [m, z, q]
      field_simp
      ring
    rw [hid]
    apply (div_le_iff₀
      (show 0 < 16 * ℓ by positivity)).mpr
    nlinarith [mul_nonneg hK
      (sub_nonneg.mpr hlogquad)]
  have hexpdifference :
      Real.exp z - 1 ≤ z * Real.exp z := by
    have hsource :=
      abs_exp_sub_one_le_abs_mul_exp_abs z
    rw [abs_of_nonneg
      (sub_nonneg.mpr (by
        simpa using! Real.exp_le_exp.mpr hznonnegative)),
      abs_of_nonneg hznonnegative] at hsource
    exact hsource
  have hproduct :
      m * Real.exp z ≤
        m + K / 4 * Real.exp (K / 2) := by
    have hdifference :=
      mul_le_mul_of_nonneg_left hexpdifference
        hmpositive.le
    have hexpbound :=
      Real.exp_le_exp.mpr hzupper
    have hscaled :
        m * z * Real.exp z ≤
          (K / 4) * Real.exp (K / 2) := by
      exact mul_le_mul hmz hexpbound
        (Real.exp_pos z).le (by positivity)
    nlinarith
  calc
    saddleSmallRadiusVariable ε
        (saddleSmallRadiusStar ε d) =
      Real.exp
        (saddleDigamma m +
          2 * (saddleShellDerivativeOne ε +
            saddleSourceShellDerivative ε
              (saddleSmallRadiusStarOrdinate ε d))) := by
        simpa [m, ℓ] using!
          saddleSmallRadiusVariable_star_eq
            (ε := ε) hd
    _ ≤ Real.exp (Real.log m + z) := by
      apply Real.exp_le_exp.mpr
      have hdigamma := (saddleDigamma_bounds hm).2
      try dsimp [z]
      linarith
    _ = m * Real.exp z := by
      rw [Real.exp_add, Real.exp_log hmpositive]
    _ ≤ m + K / 4 * Real.exp (K / 2) := hproduct
    _ = Real.log ((d : ℝ) / 2) / 8 + C := by
      rfl

theorem exists_eventually_y_star_le_log_eighth_add
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ r : ℝ, 0 ≤ r →
          r ≤ saddleSmallRadiusStar ε d →
            saddleSmallRadiusVariable ε r ≤
              Real.log ((d : ℝ) / 2) / 8 + C := by
  obtain ⟨C, hC, hstar⟩ :=
    exists_saddleSmallRadiusStar_coordinate_bound
      hε horder
  refine ⟨C, hC, ?_⟩
  have hcast :
      Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlarge :
      ∀ᶠ d : ℕ in atTop,
        2 * Real.exp 8 < (d : ℝ) :=
    hcast.eventually
      (eventually_gt_atTop (2 * Real.exp 8))
  filter_upwards [hlarge] with d hd
  intro r hr hrstar
  have hℓ : 0 < (d : ℝ) / 2 := by
    have he := Real.exp_pos (8 : ℝ)
    linarith
  have hlog : 8 < Real.log ((d : ℝ) / 2) := by
    apply (Real.lt_log_iff_exp_lt hℓ).mpr
    linarith
  have hstarpositive : 0 < saddleSmallRadiusStar ε d :=
    saddleSmallRadiusStar_pos ε d
  have hsquare :
      r ^ 2 ≤ (saddleSmallRadiusStar ε d) ^ 2 := by
    nlinarith [mul_nonneg
      (sub_nonneg.mpr hrstar)
      (add_nonneg hstarpositive.le hr)]
  calc
    saddleSmallRadiusVariable ε r ≤
        saddleSmallRadiusVariable ε
          (saddleSmallRadiusStar ε d) := by
      unfold saddleSmallRadiusVariable
      gcongr
    _ ≤ Real.log ((d : ℝ) / 2) / 8 + C :=
      hstar d hlog

def saddleSmallResidueTruncation (ℓ : ℝ) : ℕ :=
  Nat.ceil (20 * Real.log ℓ)

theorem saddleSmallResidueTruncation_lower
    (ℓ : ℝ) :
    20 * Real.log ℓ ≤
      (saddleSmallResidueTruncation ℓ : ℝ) := by
  exact Nat.le_ceil (20 * Real.log ℓ)

theorem saddleSmallResidueTruncation_upper
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (saddleSmallResidueTruncation ℓ : ℝ) ≤
      20 * Real.log ℓ + 1 := by
  exact (Nat.ceil_lt_add_one
    (mul_nonneg (by norm_num)
      (Real.log_nonneg hℓ))).le

theorem tendsto_logLinear_div_atTop :
    Tendsto
      (fun ℓ : ℝ => (20 * Real.log ℓ + 1) / ℓ)
      atTop (𝓝 0) := by
  have hlog : Tendsto
      (fun ℓ : ℝ => Real.log ℓ / ℓ)
      atTop (𝓝 0) := by
    simpa using!
      Real.tendsto_pow_log_div_mul_add_atTop
        1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hinv : Tendsto
      (fun ℓ : ℝ => (1 : ℝ) / ℓ)
      atTop (𝓝 0) := by
    simpa [one_div] using!
      (tendsto_inv_atTop_zero :
        Tendsto (fun ℓ : ℝ => ℓ⁻¹)
          atTop (𝓝 0))
  convert! (hlog.const_mul 20).add hinv using 1
  · funext ℓ
    ring
  · norm_num

theorem tendsto_logLinear_sq_div_atTop :
    Tendsto
      (fun ℓ : ℝ => (20 * Real.log ℓ + 1) ^ 2 / ℓ)
      atTop (𝓝 0) := by
  have hlog1 : Tendsto
      (fun ℓ : ℝ => Real.log ℓ / ℓ)
      atTop (𝓝 0) := by
    simpa using!
      Real.tendsto_pow_log_div_mul_add_atTop
        1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hlog2 : Tendsto
      (fun ℓ : ℝ => Real.log ℓ ^ 2 / ℓ)
      atTop (𝓝 0) := by
    simpa using!
      Real.tendsto_pow_log_div_mul_add_atTop
        1 0 2 (by norm_num : (1 : ℝ) ≠ 0)
  have hinv : Tendsto
      (fun ℓ : ℝ => (1 : ℝ) / ℓ)
      atTop (𝓝 0) := by
    simpa [one_div] using!
      (tendsto_inv_atTop_zero :
        Tendsto (fun ℓ : ℝ => ℓ⁻¹)
          atTop (𝓝 0))
  convert! ((hlog2.const_mul 400).add
    (hlog1.const_mul 40)).add hinv using 1
  · funext ℓ
    ring
  · norm_num

theorem tendsto_saddleSmallResidueTruncation_div :
    Tendsto
      (fun ℓ : ℝ =>
        (saddleSmallResidueTruncation ℓ : ℝ) / ℓ)
      atTop (𝓝 0) := by
  apply squeeze_zero'
    (f := fun ℓ : ℝ =>
      (saddleSmallResidueTruncation ℓ : ℝ) / ℓ)
    (g := fun ℓ : ℝ => (20 * Real.log ℓ + 1) / ℓ)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)]
      with ℓ hℓ
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)]
      with ℓ hℓ
    exact div_le_div_of_nonneg_right
      (saddleSmallResidueTruncation_upper hℓ)
      (by linarith)
  · exact tendsto_logLinear_div_atTop

theorem tendsto_saddleSmallResidueTruncation_sq_div :
    Tendsto
      (fun ℓ : ℝ =>
        (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ)
      atTop (𝓝 0) := by
  apply squeeze_zero'
    (f := fun ℓ : ℝ =>
      (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ)
    (g := fun ℓ : ℝ =>
      (20 * Real.log ℓ + 1) ^ 2 / ℓ)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)]
      with ℓ hℓ
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)]
      with ℓ hℓ
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact (sq_le_sq₀
      (by exact_mod_cast (Nat.zero_le
        (saddleSmallResidueTruncation ℓ)))
      (by nlinarith [Real.log_nonneg hℓ])).mpr
      (saddleSmallResidueTruncation_upper hℓ)
  · exact tendsto_logLinear_sq_div_atTop

theorem eventually_saddleSmallResidueTruncation_double_le :
    ∀ᶠ ℓ : ℝ in atTop,
      2 * (saddleSmallResidueTruncation ℓ : ℝ) ≤ ℓ := by
  have hsmall :=
    tendsto_saddleSmallResidueTruncation_div.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hsmall,
    eventually_gt_atTop (0 : ℝ)]
    with ℓ hratio hℓ
  have h := (div_lt_iff₀ hℓ).mp hratio
  linarith

theorem eventually_saddleSmallResidueTruncation_succ_double_le :
    ∀ᶠ ℓ : ℝ in atTop,
      2 * ((saddleSmallResidueTruncation ℓ + 1 : ℕ) : ℝ) ≤ ℓ := by
  have hsmall :=
    tendsto_saddleSmallResidueTruncation_div.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hsmall,
    eventually_ge_atTop (4 : ℝ)]
    with ℓ hratio hℓ
  have hℓpos : 0 < ℓ := by linarith
  have h := (div_lt_iff₀ hℓpos).mp hratio
  push_cast
  linarith

theorem eventually_saddleSmallResidueTruncation_dominates_window
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ y : ℝ,
        0 ≤ y → y ≤ Real.log ℓ / 8 + C →
          2 * y ≤
            (saddleSmallResidueTruncation ℓ : ℝ) + 2 := by
  filter_upwards
    [Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max C 0))] with ℓ hlog
  intro y hy hyupper
  have hlogC : C ≤ Real.log ℓ := by
    simpa [max_eq_left hC] using! hlog
  have hN := saddleSmallResidueTruncation_lower ℓ
  nlinarith [hlogC]

theorem saddleExpSeries_term_le_exp_mul_half_pow
    {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    y ^ m / (m.factorial : ℝ) ≤
      Real.exp (2 * y) * (1 / 2 : ℝ) ^ m := by
  have hterm :
      (2 * y) ^ m / (m.factorial : ℝ) ≤
        Real.exp (2 * y) := by
    simpa using!
      (sum_le_hasSum ({m} : Finset ℕ)
        (fun n hn => by positivity)
        (saddleExpSeries_hasSum (2 * y)))
  have hpower :
      (2 * y) ^ m * (1 / 2 : ℝ) ^ m = y ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    y ^ m / (m.factorial : ℝ) =
        ((2 * y) ^ m / (m.factorial : ℝ)) *
          (1 / 2 : ℝ) ^ m := by
      rw [div_mul_eq_mul_div, hpower]
    _ ≤ Real.exp (2 * y) * (1 / 2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hterm (by positivity)

theorem saddleSmallResidue_half_log_le :
    Real.log (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos
    (by norm_num : (0 : ℝ) < 1 / 2)
  linarith

theorem saddleSmallResidueTruncation_half_pow_le
    (ℓ : ℝ) :
    (1 / 2 : ℝ) ^
        (saddleSmallResidueTruncation ℓ + 1) ≤
      Real.exp (-10 * Real.log ℓ) := by
  let m : ℕ := saddleSmallResidueTruncation ℓ + 1
  have hmlower :
      20 * Real.log ℓ ≤ (m : ℝ) := by
    try dsimp [m]
    push_cast
    linarith [saddleSmallResidueTruncation_lower ℓ]
  have hhalf := saddleSmallResidue_half_log_le
  have hproduct :=
    mul_le_mul_of_nonneg_left hhalf
      (show 0 ≤ (m : ℝ) by positivity)
  have hexponent :
      (m : ℝ) * Real.log (1 / 2 : ℝ) ≤
        -10 * Real.log ℓ := by
    nlinarith
  change (1 / 2 : ℝ) ^ m ≤ _
  calc
    (1 / 2 : ℝ) ^ m =
        Real.exp ((m : ℝ) * Real.log (1 / 2 : ℝ)) := by
      rw [Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ Real.exp (-10 * Real.log ℓ) :=
      Real.exp_le_exp.mpr hexponent

def saddleSmallResidueTailMajorant (C ℓ : ℝ) : ℝ :=
  Real.exp (3 * C - (77 / 8 : ℝ) * Real.log ℓ)

theorem saddleSmallResidue_tail_le_majorant
    {C ℓ y : ℝ}
    (hy : 0 ≤ y)
    (hyupper : y ≤ Real.log ℓ / 8 + C) :
    Real.exp y *
        (y ^ (saddleSmallResidueTruncation ℓ + 1) /
          ((saddleSmallResidueTruncation ℓ + 1).factorial : ℝ)) ≤
      saddleSmallResidueTailMajorant C ℓ := by
  let m : ℕ := saddleSmallResidueTruncation ℓ + 1
  have hterm := saddleExpSeries_term_le_exp_mul_half_pow
    hy m
  have hgeo := saddleSmallResidueTruncation_half_pow_le ℓ
  change Real.exp y *
      (y ^ m / (m.factorial : ℝ)) ≤ _
  calc
    Real.exp y * (y ^ m / (m.factorial : ℝ)) ≤
        Real.exp y *
          (Real.exp (2 * y) * (1 / 2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
    _ = Real.exp (3 * y) * (1 / 2 : ℝ) ^ m := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf
    _ ≤ Real.exp
          (3 * (Real.log ℓ / 8 + C)) *
        Real.exp (-10 * Real.log ℓ) := by
      apply mul_le_mul
      · exact Real.exp_le_exp.mpr (by linarith)
      · exact hgeo
      · positivity
      · positivity
    _ = saddleSmallResidueTailMajorant C ℓ := by
      rw [← Real.exp_add]
      unfold saddleSmallResidueTailMajorant
      congr 1
      ring

theorem tendsto_saddleSmallResidueTailMajorant
    (C : ℝ) :
    Tendsto (saddleSmallResidueTailMajorant C)
      atTop (𝓝 0) := by
  have hneg :
      Tendsto
        (fun ℓ : ℝ =>
          (-(77 / 8 : ℝ)) * Real.log ℓ)
        atTop atBot :=
    Real.tendsto_log_atTop.const_mul_atTop_of_neg
      (by norm_num : (-(77 / 8 : ℝ)) < 0)
  have hsmall :=
    (Real.tendsto_exp_atBot.comp hneg).const_mul
      (Real.exp (3 * C))
  convert! hsmall using 1
  · funext ℓ
    unfold saddleSmallResidueTailMajorant
    rw [show
      3 * C - (77 / 8 : ℝ) * Real.log ℓ =
        3 * C + (-(77 / 8 : ℝ)) * Real.log ℓ by ring,
      Real.exp_add]
    rfl
  · simp

def saddleSmallResidueCoefficientMajorant
    (K C ℓ : ℝ) : ℝ :=
  K *
    Real.exp
      (K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ) *
    (2 * (Real.log ℓ / 8 + C) +
      (Real.log ℓ / 8 + C) ^ 2) *
    Real.exp
      (2 * C - (3 / 4 : ℝ) * Real.log ℓ)

theorem saddleSmallResidue_coefficient_le_majorant
    {K C ℓ y : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hℓ : 1 ≤ ℓ)
    (hy : 0 ≤ y)
    (hyupper : y ≤ Real.log ℓ / 8 + C) :
    (K / ℓ) *
        Real.exp
          (K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ) *
        (2 * y + y ^ 2) * Real.exp (2 * y) ≤
      saddleSmallResidueCoefficientMajorant K C ℓ := by
  let Y : ℝ := Real.log ℓ / 8 + C
  have hℓpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hY : 0 ≤ Y := by
    try dsimp [Y]
    exact add_nonneg
      (div_nonneg (Real.log_nonneg hℓ)
        (by norm_num)) hC
  have hpoly : 2 * y + y ^ 2 ≤ 2 * Y + Y ^ 2 := by
    have hproduct : 0 ≤ (Y - y) * (Y + y) :=
      mul_nonneg (sub_nonneg.mpr hyupper)
        (add_nonneg hY hy)
    nlinarith
  have hrat :
      Real.exp (2 * Y) / ℓ =
        Real.exp (2 * C - (3 / 4 : ℝ) * Real.log ℓ) := by
    calc
      Real.exp (2 * Y) / ℓ =
          Real.exp (2 * Y) / Real.exp (Real.log ℓ) := by
        rw [Real.exp_log hℓpos]
      _ = Real.exp (2 * Y - Real.log ℓ) := by
        rw [Real.exp_sub]
      _ = Real.exp
          (2 * C - (3 / 4 : ℝ) * Real.log ℓ) := by
        congr 1
        try dsimp [Y]
        ring
  calc
    (K / ℓ) *
        Real.exp
          (K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ) *
        (2 * y + y ^ 2) * Real.exp (2 * y) ≤
      (K / ℓ) *
        Real.exp
          (K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ) *
        (2 * Y + Y ^ 2) * Real.exp (2 * Y) := by
      gcongr
    _ = K *
        Real.exp
          (K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ) *
        (2 * Y + Y ^ 2) *
          (Real.exp (2 * Y) / ℓ) := by
      ring
    _ = saddleSmallResidueCoefficientMajorant K C ℓ := by
      rw [hrat]
      rfl

theorem tendsto_saddleLogWindowPolynomial_exp_neg
    (C : ℝ) :
    Tendsto
      (fun t : ℝ =>
        (2 * (t / 8 + C) + (t / 8 + C) ^ 2) *
          Real.exp (-(3 / 4 : ℝ) * t))
      atTop (𝓝 0) := by
  have hscale :
      Tendsto
        (fun t : ℝ => (3 / 4 : ℝ) * t)
        atTop atTop :=
    tendsto_id.const_mul_atTop
      (by norm_num : (0 : ℝ) < 3 / 4)
  have h2base :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      hscale
  have h2 :
      Tendsto
        (fun t : ℝ =>
          t ^ 2 * Real.exp (-(3 / 4 : ℝ) * t))
        atTop (𝓝 0) := by
    convert! h2base.const_mul ((4 / 3 : ℝ) ^ 2)
      using 1
    · funext t
      try dsimp
      have ha :
          -((3 / 4 : ℝ) * t) =
            (-(3 / 4 : ℝ)) * t := by ring
      rw [ha]
      ring
    · norm_num
  have h1base :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      hscale
  have h1 :
      Tendsto
        (fun t : ℝ =>
          t * Real.exp (-(3 / 4 : ℝ) * t))
        atTop (𝓝 0) := by
    convert! h1base.const_mul (4 / 3 : ℝ)
      using 1
    · funext t
      try dsimp
      have ha :
          -((3 / 4 : ℝ) * t) =
            (-(3 / 4 : ℝ)) * t := by ring
      rw [ha]
      ring
    · norm_num
  have h0 :
      Tendsto
        (fun t : ℝ =>
          Real.exp (-(3 / 4 : ℝ) * t))
        atTop (𝓝 0) := by
    simpa only [Function.comp_apply] using!
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg
          (by norm_num : (-(3 / 4 : ℝ)) < 0)))
  have hpoly :=
    ((h2.const_mul (1 / 64 : ℝ)).add
      (h1.const_mul (C / 4 + 1 / 4))).add
        (h0.const_mul (C ^ 2 + 2 * C))
  convert! hpoly using 1
  · funext t
    ring
  · norm_num

theorem tendsto_saddleSmallResidueCoefficientMajorant
    (K C : ℝ) :
    Tendsto (saddleSmallResidueCoefficientMajorant K C)
      atTop (𝓝 0) := by
  have hscaled :
      Tendsto
        (fun ℓ : ℝ =>
          K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ)
        atTop (𝓝 0) := by
    convert! tendsto_saddleSmallResidueTruncation_sq_div.const_mul K
      using 1
    · funext ℓ
      ring
    · norm_num
  have hfactor :
      Tendsto
        (fun ℓ : ℝ =>
          Real.exp
            (K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ))
        atTop (𝓝 1) := by
    simpa using! hscaled.rexp
  have hwindow :=
    (tendsto_saddleLogWindowPolynomial_exp_neg C).comp
      Real.tendsto_log_atTop
  have hwindowScaled := hwindow.const_mul
    (Real.exp (2 * C))
  have htotal :=
    (hfactor.const_mul K).mul hwindowScaled
  convert! htotal using 1
  · funext ℓ
    unfold saddleSmallResidueCoefficientMajorant
    rw [show
      2 * C - (3 / 4 : ℝ) * Real.log ℓ =
        2 * C + (-(3 / 4 : ℝ)) * Real.log ℓ by ring,
      Real.exp_add]
    simp only [Function.comp_apply]
    ring
  · norm_num

def saddleSmallResidueRelativeErrorMajorant
    (K C ℓ : ℝ) : ℝ :=
  saddleSmallResidueCoefficientMajorant K C ℓ +
    2 * saddleSmallResidueTailMajorant C ℓ

theorem tendsto_saddleSmallResidueRelativeErrorMajorant
    (K C : ℝ) :
    Tendsto (saddleSmallResidueRelativeErrorMajorant K C)
      atTop (𝓝 0) := by
  have h :=
    (tendsto_saddleSmallResidueCoefficientMajorant K C).add
      ((tendsto_saddleSmallResidueTailMajorant C).const_mul 2)
  simpa [saddleSmallResidueRelativeErrorMajorant] using! h

theorem eventually_plusSaddleSmallRadius_relativeFiniteResidue_lt_half
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ y : ℝ,
        0 ≤ y → y ≤ Real.log ℓ / 8 + C →
          Real.exp y *
            |(∑ n ∈ Finset.range
                (saddleSmallResidueTruncation ℓ + 1),
              ((-y) ^ n / (n.factorial : ℝ)) *
                plusSaddleSmallRadiusCoefficient ε ℓ n) -
              Real.exp (-y)| < 1 / 2 := by
  obtain ⟨K, hK, hfinite⟩ :=
    exists_plusSaddleSmallRadius_relativeFiniteResidue_error
      hε horder
  have hmajor :=
    (tendsto_saddleSmallResidueRelativeErrorMajorant K C).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards
    [hmajor,
      eventually_saddleSmallResidueTruncation_double_le,
      eventually_saddleSmallResidueTruncation_dominates_window hC,
      eventually_ge_atTop (1 : ℝ)]
    with ℓ hsmall hN hwindow hℓ
  intro y hy hyupper
  have hℓpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hratio := hwindow y hy hyupper
  have hbound := hfinite ℓ hℓpos
    (saddleSmallResidueTruncation ℓ) hN y hy hratio
  have hcoeff := saddleSmallResidue_coefficient_le_majorant
    hK hC hℓ hy hyupper
  have htail := saddleSmallResidue_tail_le_majorant
    hy hyupper
  have htailtwo :
      2 * Real.exp y *
          (y ^ (saddleSmallResidueTruncation ℓ + 1) /
            ((saddleSmallResidueTruncation ℓ + 1).factorial : ℝ)) ≤
        2 * saddleSmallResidueTailMajorant C ℓ := by
    calc
      2 * Real.exp y *
          (y ^ (saddleSmallResidueTruncation ℓ + 1) /
            ((saddleSmallResidueTruncation ℓ + 1).factorial : ℝ)) =
        2 * (Real.exp y *
          (y ^ (saddleSmallResidueTruncation ℓ + 1) /
            ((saddleSmallResidueTruncation ℓ + 1).factorial : ℝ))) := by
        ring
      _ ≤ 2 * saddleSmallResidueTailMajorant C ℓ :=
        mul_le_mul_of_nonneg_left htail
          (by norm_num : (0 : ℝ) ≤ 2)
  calc
    Real.exp y *
        |(∑ n ∈ Finset.range
            (saddleSmallResidueTruncation ℓ + 1),
          ((-y) ^ n / (n.factorial : ℝ)) *
            plusSaddleSmallRadiusCoefficient ε ℓ n) -
          Real.exp (-y)| ≤
      (K / ℓ) *
          Real.exp
            (K * (saddleSmallResidueTruncation ℓ : ℝ) ^ 2 / ℓ) *
          (2 * y + y ^ 2) * Real.exp (2 * y) +
        2 * Real.exp y *
          (y ^ (saddleSmallResidueTruncation ℓ + 1) /
            ((saddleSmallResidueTruncation ℓ + 1).factorial : ℝ)) :=
      hbound
    _ ≤ saddleSmallResidueCoefficientMajorant K C ℓ +
          2 * saddleSmallResidueTailMajorant C ℓ := by
      exact add_le_add hcoeff htailtwo
    _ < 1 / 2 := by
      exact hsmall

theorem tendsto_saddleResidue_dimension_half :
    Tendsto
      (fun d : ℕ => (d : ℝ) / 2)
      atTop atTop := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hmul := hcast.atTop_mul_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  convert! hmul using 1
  funext d
  ring

theorem eventually_plusSaddleSmallRadius_relativeFiniteResidue_lt_half_on_star
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∀ᶠ d : ℕ in atTop,
      ∀ r : ℝ,
        0 ≤ r → r ≤ saddleSmallRadiusStar ε d →
          let ℓ : ℝ := (d : ℝ) / 2
          let y : ℝ := saddleSmallRadiusVariable ε r
          Real.exp y *
            |(∑ n ∈ Finset.range
                (saddleSmallResidueTruncation ℓ + 1),
              ((-y) ^ n / (n.factorial : ℝ)) *
                plusSaddleSmallRadiusCoefficient ε ℓ n) -
              Real.exp (-y)| < 1 / 2 := by
  obtain ⟨C, hC, hstar⟩ :=
    exists_eventually_y_star_le_log_eighth_add hε horder
  have hrelative :=
    eventually_plusSaddleSmallRadius_relativeFiniteResidue_lt_half
      hε horder hC
  have hdimension :=
    tendsto_saddleResidue_dimension_half.eventually hrelative
  filter_upwards [hdimension, hstar]
    with d hres hcut
  intro r hr hrstar
  try dsimp
  exact hres (saddleSmallRadiusVariable ε r)
    (saddleSmallRadiusVariable_nonneg ε r)
    (hcut r hr hrstar)

end

noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators

theorem gamma_half_factorial_lower (N : ℕ) :
    Real.Gamma (3 / 2 : ℝ) * (N.factorial : ℝ) ≤
      Real.Gamma ((N : ℝ) + 3 / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hq : 0 < (N : ℝ) + 3 / 2 := by positivity
    have hrec :
        Real.Gamma (((N + 1 : ℕ) : ℝ) + 3 / 2) =
          ((N : ℝ) + 3 / 2) *
            Real.Gamma ((N : ℝ) + 3 / 2) := by
      convert! Real.Gamma_add_one hq.ne' using 1
      all_goals
        push_cast
        ring_nf
    calc
      Real.Gamma (3 / 2 : ℝ) *
          (((N + 1).factorial : ℕ) : ℝ) =
        ((N : ℝ) + 1) *
          (Real.Gamma (3 / 2 : ℝ) *
            (N.factorial : ℝ)) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ ≤ ((N : ℝ) + 1) *
          Real.Gamma ((N : ℝ) + 3 / 2) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((N : ℝ) + 3 / 2) *
          Real.Gamma ((N : ℝ) + 3 / 2) := by
        apply mul_le_mul_of_nonneg_right
          (by norm_num : (N : ℝ) + 1 ≤ (N : ℝ) + 3 / 2)
          (Real.Gamma_pos_of_pos hq).le
      _ = Real.Gamma (((N + 1 : ℕ) : ℝ) + 3 / 2) :=
        hrec.symm

theorem saddleNegativeTruncation_half_pow_le (ℓ : ℝ) :
    (1 / 2 : ℝ) ^ saddleSmallResidueTruncation ℓ ≤
      2 * Real.exp (-10 * Real.log ℓ) := by
  have hnext := saddleSmallResidueTruncation_half_pow_le ℓ
  calc
    (1 / 2 : ℝ) ^ saddleSmallResidueTruncation ℓ =
      2 * (1 / 2 : ℝ) ^
        (saddleSmallResidueTruncation ℓ + 1) := by
          rw [pow_succ]
          ring
    _ ≤ 2 * Real.exp (-10 * Real.log ℓ) :=
      mul_le_mul_of_nonneg_left hnext (by norm_num)

theorem saddleNegative_factorialTail_le_majorant
    {C ℓ y : ℝ}
    (hy : 0 ≤ y)
    (hyupper : y ≤ Real.log ℓ / 8 + C) :
    Real.exp y *
      (y ^ saddleSmallResidueTruncation ℓ /
        ((saddleSmallResidueTruncation ℓ).factorial : ℝ)) ≤
      2 * saddleSmallResidueTailMajorant C ℓ := by
  let N : ℕ := saddleSmallResidueTruncation ℓ
  have hterm := saddleExpSeries_term_le_exp_mul_half_pow hy N
  have hgeo := saddleNegativeTruncation_half_pow_le ℓ
  change Real.exp y * (y ^ N / (N.factorial : ℝ)) ≤ _
  calc
    Real.exp y * (y ^ N / (N.factorial : ℝ)) ≤
      Real.exp y *
        (Real.exp (2 * y) * (1 / 2 : ℝ) ^ N) :=
      mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
    _ = Real.exp (3 * y) * (1 / 2 : ℝ) ^ N := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf
    _ ≤ Real.exp (3 * (Real.log ℓ / 8 + C)) *
        (2 * Real.exp (-10 * Real.log ℓ)) := by
      apply mul_le_mul
      · exact Real.exp_le_exp.mpr (by linarith)
      · exact hgeo
      · positivity
      · positivity
    _ = 2 * saddleSmallResidueTailMajorant C ℓ := by
      unfold saddleSmallResidueTailMajorant
      calc
        Real.exp (3 * (Real.log ℓ / 8 + C)) *
            (2 * Real.exp (-10 * Real.log ℓ)) =
          2 *
            (Real.exp (3 * (Real.log ℓ / 8 + C)) *
              Real.exp (-10 * Real.log ℓ)) := by ring
        _ = 2 *
            Real.exp
              (3 * (Real.log ℓ / 8 + C) +
                (-10 * Real.log ℓ)) := by
          rw [← Real.exp_add]
        _ = 2 *
            Real.exp
              (3 * C - (77 / 8 : ℝ) * Real.log ℓ) := by
          congr 2
          ring

theorem saddleNegative_sqrt_le_one_add
    {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt y ≤ 1 + y := by
  have hs := Real.sqrt_nonneg y
  have hsq := Real.sq_sqrt hy
  nlinarith [sq_nonneg (Real.sqrt y - 1)]

def saddleNegativeRelativeGammaTailMajorant
    (C K Kε ℓ : ℝ) : ℝ :=
  (2 * Kε / Real.Gamma (3 / 2 : ℝ)) *
    (1 + (Real.log ℓ / 8 + C)) *
      saddleSmallResidueTailMajorant C ℓ *
        Real.exp
          (K *
            (2 * (saddleSmallResidueTruncation ℓ : ℝ) + 1) ^ 2 /
              ℓ)

theorem saddleNegative_relativeGammaTail_le_majorant
    {C K Kε ℓ y : ℝ}
    (hKε : 0 ≤ Kε)
    (hC : 0 ≤ C)
    (hℓ : 1 ≤ ℓ)
    (hy : 0 ≤ y)
    (hyupper : y ≤ Real.log ℓ / 8 + C) :
    Real.exp y *
      (Kε * Real.sqrt y *
          y ^ saddleSmallResidueTruncation ℓ /
            Real.Gamma
              ((saddleSmallResidueTruncation ℓ : ℝ) + 3 / 2) *
        Real.exp
          (K *
            (2 * (saddleSmallResidueTruncation ℓ : ℝ) + 1) ^ 2 /
              ℓ)) ≤
      saddleNegativeRelativeGammaTailMajorant C K Kε ℓ := by
  let N : ℕ := saddleSmallResidueTruncation ℓ
  let Y : ℝ := Real.log ℓ / 8 + C
  have hY : 0 ≤ Y := by
    try dsimp [Y]
    exact add_nonneg
      (div_nonneg (Real.log_nonneg hℓ) (by norm_num)) hC
  have hΓ : 0 < Real.Gamma (3 / 2 : ℝ) :=
    Real.Gamma_pos_of_pos (by norm_num)
  have hfactorial : 0 < (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hq : 0 < Real.Gamma ((N : ℝ) + 3 / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hfrac :
      y ^ N / Real.Gamma ((N : ℝ) + 3 / 2) ≤
        (y ^ N / (N.factorial : ℝ)) /
          Real.Gamma (3 / 2 : ℝ) := by
    calc
      y ^ N / Real.Gamma ((N : ℝ) + 3 / 2) ≤
          y ^ N /
            (Real.Gamma (3 / 2 : ℝ) * (N.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (pow_nonneg hy N)
          (mul_pos hΓ hfactorial)
          (gamma_half_factorial_lower N)
      _ = (y ^ N / (N.factorial : ℝ)) /
          Real.Gamma (3 / 2 : ℝ) := by
        field_simp [hΓ.ne', hfactorial.ne']
  have hsqrt := saddleNegative_sqrt_le_one_add hy
  have hsqrtY : Real.sqrt y ≤ 1 + Y := by
    calc
      Real.sqrt y ≤ 1 + y := hsqrt
      _ ≤ 1 + Y := by dsimp [Y]; linarith
  have htail :=
    saddleNegative_factorialTail_le_majorant hy hyupper
  have hbase : 0 ≤ y ^ N / (N.factorial : ℝ) := by
    positivity
  have hmajor : 0 ≤ saddleSmallResidueTailMajorant C ℓ := by
    unfold saddleSmallResidueTailMajorant
    positivity
  let E : ℝ := Real.exp
    (K * (2 * (N : ℝ) + 1) ^ 2 / ℓ)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  change Real.exp y *
    (Kε * Real.sqrt y * y ^ N /
      Real.Gamma ((N : ℝ) + 3 / 2) * E) ≤ _
  calc
    Real.exp y *
        (Kε * Real.sqrt y * y ^ N /
          Real.Gamma ((N : ℝ) + 3 / 2) * E) =
      Kε * Real.sqrt y *
        (Real.exp y *
          (y ^ N / Real.Gamma ((N : ℝ) + 3 / 2))) * E := by
      ring
    _ ≤ Kε * Real.sqrt y *
        (Real.exp y *
          ((y ^ N / (N.factorial : ℝ)) /
            Real.Gamma (3 / 2 : ℝ))) * E := by
      gcongr
    _ = (Kε / Real.Gamma (3 / 2 : ℝ)) *
        Real.sqrt y *
          (Real.exp y * (y ^ N / (N.factorial : ℝ))) * E := by
      ring
    _ ≤ (Kε / Real.Gamma (3 / 2 : ℝ)) *
        (1 + Y) *
          (2 * saddleSmallResidueTailMajorant C ℓ) * E := by
      gcongr
    _ = saddleNegativeRelativeGammaTailMajorant C K Kε ℓ := by
      unfold saddleNegativeRelativeGammaTailMajorant
      try dsimp [N, Y, E]
      ring

theorem tendsto_saddleNegativeTruncation_odd_sq_div :
    Tendsto
      (fun ℓ : ℝ =>
        (2 * (saddleSmallResidueTruncation ℓ : ℝ) + 1) ^ 2 / ℓ)
      atTop (𝓝 0) := by
  have hinv : Tendsto
      (fun ℓ : ℝ => (1 : ℝ) / ℓ)
      atTop (𝓝 0) := by
    simpa [one_div] using!
      (tendsto_inv_atTop_zero :
        Tendsto (fun ℓ : ℝ => ℓ⁻¹) atTop (𝓝 0))
  have h :=
    ((tendsto_saddleSmallResidueTruncation_sq_div.const_mul 4).add
      (tendsto_saddleSmallResidueTruncation_div.const_mul 4)).add
        hinv
  convert! h using 1
  · funext ℓ
    ring
  · norm_num

theorem tendsto_saddleNegativeLogWindowTailMajorant
    (C : ℝ) :
    Tendsto
      (fun ℓ : ℝ =>
        (1 + (Real.log ℓ / 8 + C)) *
          saddleSmallResidueTailMajorant C ℓ)
      atTop (𝓝 0) := by
  have hscale :
      Tendsto
        (fun t : ℝ => (77 / 8 : ℝ) * t)
        atTop atTop :=
    tendsto_id.const_mul_atTop
      (by norm_num : (0 : ℝ) < 77 / 8)
  have h1base :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      hscale
  have h1 :
      Tendsto
        (fun t : ℝ =>
          t * Real.exp (-(77 / 8 : ℝ) * t))
        atTop (𝓝 0) := by
    convert! h1base.const_mul (8 / 77 : ℝ) using 1
    · funext t
      try dsimp
      ring_nf
    · norm_num
  have h0 :
      Tendsto
        (fun t : ℝ => Real.exp (-(77 / 8 : ℝ) * t))
        atTop (𝓝 0) := by
    simpa only [Function.comp_apply] using!
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg
          (by norm_num : (-(77 / 8 : ℝ)) < 0)))
  have hpoly :=
    (h1.const_mul (1 / 8 : ℝ)).add
      (h0.const_mul (1 + C))
  have hlog := hpoly.comp Real.tendsto_log_atTop
  have hscaled := hlog.const_mul (Real.exp (3 * C))
  convert! hscaled using 1
  · funext ℓ
    unfold saddleSmallResidueTailMajorant
    rw [show
      3 * C - (77 / 8 : ℝ) * Real.log ℓ =
        3 * C + (-(77 / 8 : ℝ)) * Real.log ℓ by ring,
      Real.exp_add]
    simp only [Function.comp_apply]
    ring
  · norm_num

theorem tendsto_saddleNegativeRelativeGammaTailMajorant
    (C K Kε : ℝ) :
    Tendsto (saddleNegativeRelativeGammaTailMajorant C K Kε)
      atTop (𝓝 0) := by
  have hsmall :=
    tendsto_saddleNegativeLogWindowTailMajorant C
  have herror :=
    (tendsto_saddleNegativeTruncation_odd_sq_div.const_mul K).rexp
  have htotal :=
    (hsmall.const_mul
      (2 * Kε / Real.Gamma (3 / 2 : ℝ))).mul herror
  convert! htotal using 1
  · funext ℓ
    unfold saddleNegativeRelativeGammaTailMajorant
    ring_nf
  · norm_num

theorem eventually_saddleNegative_relativeGammaTail_lt_half
    {ε : ℝ} (hε : 0 < ε)
    (C K Kε : ℝ)
    (hC : 0 ≤ C)
    (hK : 0 ≤ K)
    (hKε : 0 ≤ Kε) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ y : ℝ,
        0 ≤ y → y ≤ Real.log ℓ / 8 + C →
          Real.exp y *
            (Kε * Real.sqrt y *
              y ^ saddleSmallResidueTruncation ℓ /
                Real.Gamma
                  ((saddleSmallResidueTruncation ℓ : ℝ) + 3 / 2) *
              Real.exp
                (K *
                  (2 * (saddleSmallResidueTruncation ℓ : ℝ) + 1) ^ 2 /
                    ℓ)) < 1 / 2 := by
  have _hε : 0 < ε := hε
  have _hK : 0 ≤ K := hK
  have hmajor :=
    (tendsto_saddleNegativeRelativeGammaTailMajorant C K Kε).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hmajor, eventually_ge_atTop (1 : ℝ)]
    with ℓ hsmall hℓ
  intro y hy hyupper
  exact (saddleNegative_relativeGammaTail_le_majorant
    hKε hC hℓ hy hyupper).trans_lt hsmall

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

def upperCosLaplaceKernel (c T a : ℝ) : ℝ :=
  (1 - Real.cos (a * T)) * Real.exp (-c * a) / a

theorem upperCosLaplaceKernel_eq_frullani_re
    (c T a : ℝ) :
    upperCosLaplaceKernel c T a =
      (complexFrullaniKernel (c : ℂ)
        ((c : ℂ) + Complex.I * (T : ℂ)) a).re := by
  simp [upperCosLaplaceKernel, complexFrullaniKernel,
    Complex.exp_re, Real.cos_neg]
  ring_nf

theorem upperCosLaplaceKernel_integrable
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    IntegrableOn (upperCosLaplaceKernel c T) (Ioi 0) := by
  have hw : 0 < ((c : ℂ) + Complex.I * (T : ℂ)).re := by
    simpa using! hc
  have h := complexFrullaniKernel_integrable (z := (c : ℂ))
    (w := (c : ℂ) + Complex.I * (T : ℂ)) (by simpa using! hc) hw
  have hr := h.re
  exact hr.congr (Filter.Eventually.of_forall
    (fun a => (upperCosLaplaceKernel_eq_frullani_re c T a).symm))

theorem integral_upperCosLaplaceKernel
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    (∫ a : ℝ in Ioi 0, upperCosLaplaceKernel c T a) =
      Real.log
        (‖((c : ℂ) + Complex.I * (T : ℂ))‖ / c) := by
  let z : ℂ := (c : ℂ)
  let w : ℂ := (c : ℂ) + Complex.I * (T : ℂ)
  have hz : 0 < z.re := by simpa [z] using! hc
  have hw : 0 < w.re := by simpa [w] using! hc
  have hi := complexFrullaniKernel_integrable hz hw
  calc
    (∫ a : ℝ in Ioi 0, upperCosLaplaceKernel c T a) =
        ∫ a : ℝ in Ioi 0, (complexFrullaniKernel z w a).re := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      exact upperCosLaplaceKernel_eq_frullani_re c T a
    _ = (∫ a : ℝ in Ioi 0, complexFrullaniKernel z w a).re :=
      integral_re hi
    _ = (Complex.log w - Complex.log z).re := by
      rw [integral_complexFrullaniKernel hz hw]
    _ = Real.log (‖((c : ℂ) + Complex.I * (T : ℂ))‖ / c) := by
      rw [Complex.sub_re, Complex.log_re, Complex.log_re,
        Real.log_div]
      · simp [z, w, abs_of_pos hc]
      · exact (norm_pos_iff.mpr (ne_of_apply_ne Complex.re
          (by simpa [w] using! hc.ne'))).ne'
      · exact hc.ne'

def upperGammaTruncatedDampingIntegrand
    (ℓ η T : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  upperCosLaplaceKernel η T a *
    ∑ k ∈ Finset.range (n + 1),
      Real.exp (-(2 * a / ℓ)) ^ k

theorem upperGammaTruncatedDampingIntegrand_eq_sum
    (ℓ η T : ℝ) (n : ℕ) (a : ℝ) :
    upperGammaTruncatedDampingIntegrand ℓ η T n a =
      ∑ k ∈ Finset.range (n + 1),
        upperCosLaplaceKernel
          (η + 2 * (k : ℝ) / ℓ) T a := by
  classical
  unfold upperGammaTruncatedDampingIntegrand
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he :
      Real.exp (-η * a) *
          Real.exp (-(2 * a / ℓ)) ^ k =
        Real.exp (-(η + 2 * (k : ℝ) / ℓ) * a) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  unfold upperCosLaplaceKernel
  calc
    ((1 - Real.cos (a * T)) * Real.exp (-η * a) / a) *
        Real.exp (-(2 * a / ℓ)) ^ k =
      (1 - Real.cos (a * T)) *
        (Real.exp (-η * a) *
          Real.exp (-(2 * a / ℓ)) ^ k) / a := by
          ring
    _ = (1 - Real.cos (a * T)) *
        Real.exp (-(η + 2 * (k : ℝ) / ℓ) * a) / a := by
          rw [he]

theorem upperGammaGeometricLimit_eq_integrand
    (ℓ η T a : ℝ) :
    upperCosLaplaceKernel η T a *
        (1 - Real.exp (-(2 * a / ℓ)))⁻¹ =
      upperGammaDampingIntegrand ℓ η T a := by
  simp [upperCosLaplaceKernel, upperGammaDampingIntegrand,
    upperGammaMeasureDensity, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc]

theorem tendsto_integral_upperGammaTruncatedDampingIntegrand
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ∫ a : ℝ in Ioi 0,
          upperGammaTruncatedDampingIntegrand ℓ η T n a)
      atTop (𝓝 (upperGammaDamping ℓ η T)) := by
  unfold upperGammaDamping
  refine tendsto_integral_of_dominated_convergence
    (upperGammaDampingIntegrand ℓ η T) ?_
    (upperGammaDampingIntegrand_integrable hℓ hη T) ?_ ?_
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold upperGammaTruncatedDampingIntegrand
      upperCosLaplaceKernel
    fun_prop
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    have hq0 : 0 ≤ Real.exp (-(2 * a / ℓ)) :=
      (Real.exp_pos _).le
    have hq1 : Real.exp (-(2 * a / ℓ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have : 0 < 2 * a / ℓ :=
        div_pos (mul_pos (by norm_num) ha) hℓ
      linarith
    have hbase : 0 ≤ upperCosLaplaceKernel η T a := by
      unfold upperCosLaplaceKernel
      exact div_nonneg
        (mul_nonneg
          (sub_nonneg.mpr (Real.cos_le_one _))
          (Real.exp_pos _).le) ha.le
    have hsum :
        (∑ k ∈ Finset.range (n + 1),
          Real.exp (-(2 * a / ℓ)) ^ k) ≤
          (1 - Real.exp (-(2 * a / ℓ)))⁻¹ := by
      exact sum_le_hasSum (Finset.range (n + 1))
        (fun k hk => pow_nonneg hq0 k)
        (hasSum_geometric_of_lt_one hq0 hq1)
    have hpartial : 0 ≤
        upperGammaTruncatedDampingIntegrand ℓ η T n a := by
      unfold upperGammaTruncatedDampingIntegrand
      exact mul_nonneg hbase
        (Finset.sum_nonneg (fun k hk => pow_nonneg hq0 k))
    rw [Real.norm_eq_abs, abs_of_nonneg hpartial]
    calc
      upperGammaTruncatedDampingIntegrand ℓ η T n a =
          upperCosLaplaceKernel η T a *
            ∑ k ∈ Finset.range (n + 1),
              Real.exp (-(2 * a / ℓ)) ^ k := rfl
      _ ≤ upperCosLaplaceKernel η T a *
          (1 - Real.exp (-(2 * a / ℓ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum hbase
      _ = upperGammaDampingIntegrand ℓ η T a :=
        upperGammaGeometricLimit_eq_integrand ℓ η T a
  · filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    have hq0 : 0 ≤ Real.exp (-(2 * a / ℓ)) :=
      (Real.exp_pos _).le
    have hq1 : Real.exp (-(2 * a / ℓ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have : 0 < 2 * a / ℓ :=
        div_pos (mul_pos (by norm_num) ha) hℓ
      linarith
    have hgeo :=
      (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat
    have hshift := hgeo.comp (tendsto_add_atTop_nat 1)
    have hlimit :=
      Filter.Tendsto.mul
        (tendsto_const_nhds
          (x := upperCosLaplaceKernel η T a)) hshift
    simpa [upperGammaTruncatedDampingIntegrand,
      upperGammaGeometricLimit_eq_integrand] using! hlimit

theorem upperGammaLaplaceRate_pos
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (k : ℕ) :
    0 < η + 2 * (k : ℝ) / ℓ := by
  exact add_pos_of_pos_of_nonneg hη
    (div_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hℓ.le)

theorem integral_upperGammaTruncatedDampingIntegrand
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) (n : ℕ) :
    (∫ a : ℝ in Ioi 0,
      upperGammaTruncatedDampingIntegrand ℓ η T n a) =
      ∑ k ∈ Finset.range (n + 1),
        Real.log
          (‖((η + 2 * (k : ℝ) / ℓ : ℝ) : ℂ) +
                Complex.I * (T : ℂ)‖ /
            (η + 2 * (k : ℝ) / ℓ)) := by
  classical
  calc
    (∫ a : ℝ in Ioi 0,
      upperGammaTruncatedDampingIntegrand ℓ η T n a) =
        ∫ a : ℝ in Ioi 0,
          ∑ k ∈ Finset.range (n + 1),
            upperCosLaplaceKernel
              (η + 2 * (k : ℝ) / ℓ) T a := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      exact upperGammaTruncatedDampingIntegrand_eq_sum
        ℓ η T n a
    _ = ∑ k ∈ Finset.range (n + 1),
          ∫ a : ℝ in Ioi 0,
            upperCosLaplaceKernel
              (η + 2 * (k : ℝ) / ℓ) T a := by
      apply integral_finsetSum
      intro k hk
      exact upperCosLaplaceKernel_integrable
        (upperGammaLaplaceRate_pos hℓ hη k) T
    _ = ∑ k ∈ Finset.range (n + 1),
        Real.log
          (‖((η + 2 * (k : ℝ) / ℓ : ℝ) : ℂ) +
                Complex.I * (T : ℂ)‖ /
            (η + 2 * (k : ℝ) / ℓ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact integral_upperCosLaplaceKernel
        (upperGammaLaplaceRate_pos hℓ hη k) T

theorem upperComplex_norm_ratio_scale
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (T : ℝ) :
    ‖((s * c : ℝ) : ℂ) +
        Complex.I * ((s * T : ℝ) : ℂ)‖ / (s * c) =
      ‖(c : ℂ) + Complex.I * (T : ℂ)‖ / c := by
  have he :
      ((s * c : ℝ) : ℂ) +
          Complex.I * ((s * T : ℝ) : ℂ) =
        (s : ℂ) * ((c : ℂ) + Complex.I * (T : ℂ)) := by
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_of_nonneg hs.le]
  field_simp [hs.ne', hc.ne']

theorem upperGammaLaplaceRate_log_ratio
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) (k : ℕ) :
    Real.log
        (‖((η + 2 * (k : ℝ) / ℓ : ℝ) : ℂ) +
            Complex.I * (T : ℂ)‖ /
          (η + 2 * (k : ℝ) / ℓ)) =
      Real.log
        (‖((ℓ * η / 2 : ℝ) : ℂ) +
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ) +
              (k : ℂ)‖ /
          (ℓ * η / 2 + (k : ℝ))) := by
  have hs : 0 < ℓ / 2 := by positivity
  have hc := upperGammaLaplaceRate_pos hℓ hη k
  have hreal :
      ℓ / 2 * (η + 2 * (k : ℝ) / ℓ) =
        ℓ * η / 2 + (k : ℝ) := by
    field_simp [hℓ.ne']
  have himag : ℓ / 2 * T = ℓ * T / 2 := by
    ring
  have harg :
      (((ℓ * η / 2 + (k : ℝ) : ℝ) : ℂ) +
        Complex.I * ((ℓ * T / 2 : ℝ) : ℂ)) =
        ((ℓ * η / 2 : ℝ) : ℂ) +
          Complex.I * ((ℓ * T / 2 : ℝ) : ℂ) +
            (k : ℂ) := by
    push_cast
    ring
  have hscale := upperComplex_norm_ratio_scale
    (s := ℓ / 2)
    (c := η + 2 * (k : ℝ) / ℓ) hs hc T
  rw [hreal, himag, harg] at hscale
  exact congrArg Real.log hscale.symm

theorem upperGammaEuler_real_factor_norm
    {m : ℝ} (hm : 0 < m) (k : ℕ) :
    ‖(m : ℂ) + (k : ℂ)‖ = m + (k : ℝ) := by
  have hp : 0 ≤ m + (k : ℝ) := by positivity
  convert! Complex.norm_of_nonneg hp using 1;
    push_cast; ring

theorem upperGammaEuler_complex_factor_pos
    {m : ℝ} (hm : 0 < m) (b : ℝ) (k : ℕ) :
    0 < ‖(m : ℂ) + Complex.I * (b : ℂ) + (k : ℂ)‖ := by
  apply norm_pos_iff.mpr
  apply ne_of_apply_ne Complex.re
  simp
  exact (add_pos_of_pos_of_nonneg hm (Nat.cast_nonneg k)).ne'

theorem upperGammaEuler_log_norm_ratio
    {m : ℝ} (hm : 0 < m) (b : ℝ)
    {n : ℕ} (hn : 0 < n) :
    Real.log
      (‖Complex.GammaSeq
          ((m : ℂ) + Complex.I * (b : ℂ)) n‖ /
        ‖Complex.GammaSeq (m : ℂ) n‖) =
      -(∑ k ∈ Finset.range (n + 1),
        Real.log
          (‖(m : ℂ) + Complex.I * (b : ℂ) + (k : ℂ)‖ /
            (m + (k : ℝ)))) := by
  classical
  let z : ℂ := (m : ℂ) + Complex.I * (b : ℂ)
  have hpow : ‖(n : ℂ) ^ z‖ = ‖(n : ℂ) ^ (m : ℂ)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos hn,
      Complex.norm_natCast_cpow_of_pos hn]
    simp [z]
  have hpown : ‖(n : ℂ) ^ (m : ℂ)‖ ≠ 0 :=
    (Complex.norm_natCast_cpow_pos_of_pos hn (m : ℂ)).ne'
  have hfactorial : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hreal (k : ℕ) : 0 < m + (k : ℝ) := by
    positivity
  have hcomplex (k : ℕ) : 0 < ‖z + (k : ℂ)‖ := by
    simpa [z] using! upperGammaEuler_complex_factor_pos hm b k
  have hprodreal :
      (∏ k ∈ Finset.range (n + 1),
        (m + (k : ℝ))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr
      (fun k hk => (hreal k).ne')
  have hprodcomplex :
      (∏ k ∈ Finset.range (n + 1),
        ‖z + (k : ℂ)‖) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr
      (fun k hk => (hcomplex k).ne')
  have hratio :
      ‖Complex.GammaSeq z n‖ /
          ‖Complex.GammaSeq (m : ℂ) n‖ =
        (∏ k ∈ Finset.range (n + 1),
          (‖z + (k : ℂ)‖ / (m + (k : ℝ))))⁻¹ := by
    rw [Complex.GammaSeq, Complex.GammaSeq,
      norm_div, norm_div, norm_mul, norm_mul,
      norm_prod, norm_prod, hpow]
    simp_rw [upperGammaEuler_real_factor_norm hm]
    rw [Finset.prod_div_distrib]
    simp only [norm_natCast]
    field_simp [hpown, hfactorial, hprodreal, hprodcomplex]
  change Real.log (‖Complex.GammaSeq z n‖ /
      ‖Complex.GammaSeq (m : ℂ) n‖) = _
  rw [hratio, Real.log_inv, Real.log_prod]
  intro k hk
  exact div_ne_zero (hcomplex k).ne' (hreal k).ne'

theorem tendsto_upperGammaEuler_log_norm_ratio
    {m : ℝ} (hm : 0 < m) (b : ℝ) :
    Tendsto
      (fun n : ℕ =>
        Real.log
          (‖Complex.GammaSeq
              ((m : ℂ) + Complex.I * (b : ℂ)) n‖ /
            ‖Complex.GammaSeq (m : ℂ) n‖))
      atTop
      (𝓝
        (Real.log
          (‖Complex.Gamma
              ((m : ℂ) + Complex.I * (b : ℂ))‖ /
            ‖Complex.Gamma (m : ℂ)‖))) := by
  let z : ℂ := (m : ℂ) + Complex.I * (b : ℂ)
  have hzre : 0 < z.re := by simpa [z] using! hm
  have hnum : ‖Complex.Gamma z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (Complex.Gamma_ne_zero_of_re_pos hzre)
  have hden : ‖Complex.Gamma (m : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (Complex.Gamma_ne_zero_of_re_pos
        (by simpa using! hm))
  have hratio :=
    (Complex.GammaSeq_tendsto_Gamma z).norm.div
      (Complex.GammaSeq_tendsto_Gamma (m : ℂ)).norm
      hden
  exact hratio.log (div_ne_zero hnum hden)

theorem upperGammaPositiveShifted_log_norm_eq_neg_damping
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    Real.log
        (‖Complex.Gamma
            (((ℓ * η / 2 : ℝ) : ℂ) +
              Complex.I * ((ℓ * T / 2 : ℝ) : ℂ))‖ /
          Real.Gamma (ℓ * η / 2)) =
      -upperGammaDamping ℓ η T := by
  let m : ℝ := ℓ * η / 2
  let b : ℝ := ℓ * T / 2
  have hm : 0 < m := by
    try dsimp [m]
    positivity
  have hfinite :
      (fun n : ℕ =>
        Real.log
          (‖Complex.GammaSeq
              ((m : ℂ) + Complex.I * (b : ℂ)) n‖ /
            ‖Complex.GammaSeq (m : ℂ) n‖)) =ᶠ[atTop]
      (fun n : ℕ =>
        -(∫ a : ℝ in Ioi 0,
          upperGammaTruncatedDampingIntegrand ℓ η T n a)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)]
      with n hn
    calc
      Real.log
          (‖Complex.GammaSeq
              ((m : ℂ) + Complex.I * (b : ℂ)) n‖ /
            ‖Complex.GammaSeq (m : ℂ) n‖) =
          -(∑ k ∈ Finset.range (n + 1),
            Real.log
              (‖(m : ℂ) + Complex.I * (b : ℂ) +
                    (k : ℂ)‖ /
                (m + (k : ℝ)))) :=
        upperGammaEuler_log_norm_ratio hm b hn
      _ = -(∑ k ∈ Finset.range (n + 1),
            Real.log
              (‖((η + 2 * (k : ℝ) / ℓ : ℝ) : ℂ) +
                  Complex.I * (T : ℂ)‖ /
                (η + 2 * (k : ℝ) / ℓ))) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        simpa [m, b] using!
          (upperGammaLaplaceRate_log_ratio hℓ hη T k).symm
      _ = -(∫ a : ℝ in Ioi 0,
          upperGammaTruncatedDampingIntegrand ℓ η T n a) := by
        rw [integral_upperGammaTruncatedDampingIntegrand
          hℓ hη T n]
  have hlog := tendsto_upperGammaEuler_log_norm_ratio hm b
  have hdamping :=
    tendsto_integral_upperGammaTruncatedDampingIntegrand
      hℓ hη T
  have hmatch :=
    Filter.Tendsto.congr' hfinite.symm hdamping.neg
  have hidentity := tendsto_nhds_unique hlog hmatch
  have hdennorm :
      ‖Complex.Gamma (m : ℂ)‖ = Real.Gamma m := by
    rw [Complex.Gamma_ofReal]
    exact Complex.norm_of_nonneg
      (Real.Gamma_pos_of_pos hm).le
  rw [hdennorm] at hidentity
  change Real.log
    (‖Complex.Gamma
        ((m : ℂ) + Complex.I * (b : ℂ))‖ /
      Real.Gamma m) = -upperGammaDamping ℓ η T
  exact hidentity

theorem upperGammaShifted_log_norm_eq_neg_damping
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    Real.log
        (‖Complex.Gamma
            (((ℓ * η / 2 : ℝ) : ℂ) -
              Complex.I * ((ℓ * T / 2 : ℝ) : ℂ))‖ /
          Real.Gamma (ℓ * η / 2)) =
      -upperGammaDamping ℓ η T := by
  have hconj :
      ‖Complex.Gamma
          (((ℓ * η / 2 : ℝ) : ℂ) -
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ))‖ =
      ‖Complex.Gamma
          (((ℓ * η / 2 : ℝ) : ℂ) +
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ))‖ := by
    have harg (m b : ℝ) :
        starRingEnd ℂ
          ((m : ℂ) + Complex.I * (b : ℂ)) =
          ((m : ℂ) - Complex.I * (b : ℂ)) := by
      simp [sub_eq_add_neg]
    rw [← harg (ℓ * η / 2) (ℓ * T / 2),
      Complex.Gamma_conj,
      Complex.norm_conj]
  rw [hconj]
  exact upperGammaPositiveShifted_log_norm_eq_neg_damping
    hℓ hη T

theorem upperGammaShifted_modulus_eq_exp_neg_damping
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    ‖Complex.Gamma
        (((ℓ * η / 2 : ℝ) : ℂ) -
          Complex.I * ((ℓ * T / 2 : ℝ) : ℂ))‖ =
      Real.Gamma (ℓ * η / 2) *
        Real.exp (-upperGammaDamping ℓ η T) := by
  let m : ℝ := ℓ * η / 2
  let b : ℝ := ℓ * T / 2
  have hm : 0 < m := by
    try dsimp [m]
    positivity
  have hΓ : 0 < Real.Gamma m :=
    Real.Gamma_pos_of_pos hm
  have hz :
      Complex.Gamma
          ((m : ℂ) - Complex.I * (b : ℂ)) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simpa using! hm
  have hratio :
      0 < ‖Complex.Gamma
          ((m : ℂ) - Complex.I * (b : ℂ))‖ /
            Real.Gamma m :=
    div_pos (norm_pos_iff.mpr hz) hΓ
  have hlog :=
    upperGammaShifted_log_norm_eq_neg_damping hℓ hη T
  change Real.log
    (‖Complex.Gamma
        ((m : ℂ) - Complex.I * (b : ℂ))‖ /
      Real.Gamma m) = -upperGammaDamping ℓ η T at hlog
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log hratio] at hexp
  change ‖Complex.Gamma
      ((m : ℂ) - Complex.I * (b : ℂ))‖ =
        Real.Gamma m *
          Real.exp (-upperGammaDamping ℓ η T)
  calc
    ‖Complex.Gamma
        ((m : ℂ) - Complex.I * (b : ℂ))‖ =
        (‖Complex.Gamma
            ((m : ℂ) - Complex.I * (b : ℂ))‖ /
          Real.Gamma m) * Real.Gamma m := by
      rw [div_mul_cancel₀ _ hΓ.ne']
    _ = Real.exp (-upperGammaDamping ℓ η T) *
        Real.Gamma m := by
      rw [hexp]
    _ = Real.Gamma m *
        Real.exp (-upperGammaDamping ℓ η T) := by
      ring

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

theorem plusSaddleProfile_re_pos_of_relative_residue_bounds
    {ε ℓ r : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r)
    (N : ℕ)
    (hfinite :
      Real.exp (saddleSmallRadiusVariable ε r) *
        |(∑ n ∈ Finset.range (N + 1),
            (-saddleSmallRadiusVariable ε r) ^ n /
              (n.factorial : ℝ) *
                plusSaddleSmallRadiusCoefficient ε ℓ n) -
          Real.exp (-(saddleSmallRadiusVariable ε r))| <
        (1 / 2 : ℝ))
    (hremainder :
      Real.exp (saddleSmallRadiusVariable ε r) *
        ‖plusSaddleTaylorRemainder ε ℓ N r /
          (saddleOriginValue ε ℓ : ℂ)‖ <
        (1 / 2 : ℝ)) :
    0 < (plusSaddleProfile ε ℓ r).re := by
  let y : ℝ := saddleSmallRadiusVariable ε r
  let S : ℝ :=
    ∑ n ∈ Finset.range (N + 1),
      (-y) ^ n / (n.factorial : ℝ) *
        plusSaddleSmallRadiusCoefficient ε ℓ n
  let Q : ℂ :=
    plusSaddleTaylorRemainder ε ℓ N r /
      (saddleOriginValue ε ℓ : ℂ)
  have hO : 0 < saddleOriginValue ε ℓ :=
    saddleOriginValue_pos hε ℓ
  have hnormal :
      (plusSaddleProfile ε ℓ r).re /
          saddleOriginValue ε ℓ = S + Q.re := by
    have h := congrArg Complex.re
      (plusSaddleProfile_div_origin_eq_small_radius_residue_series
        hε hℓ horder hr N)
    simpa [S, Q, y, Complex.div_ofReal_re,
      ← Complex.ofReal_neg, ← Complex.ofReal_pow] using! h
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have hone : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add]
    simp
  have hfinite' :
      Real.exp y * |S - Real.exp (-y)| < (1 / 2 : ℝ) := by
    simpa [S, y] using! hfinite
  have hremainder' :
      Real.exp y * ‖Q‖ < (1 / 2 : ℝ) := by
    simpa [Q, y] using! hremainder
  have hSabs :
      -|S - Real.exp (-y)| ≤ S - Real.exp (-y) :=
    neg_abs_le _
  have hSlower :
      (1 / 2 : ℝ) < Real.exp y * S := by
    have hscaled := mul_le_mul_of_nonneg_left
      hSabs hexp.le
    nlinarith
  have hQabs := Complex.abs_re_le_norm Q
  have hQneg : -‖Q‖ ≤ Q.re := by
    nlinarith [neg_abs_le Q.re]
  have hQlower :
      -(1 / 2 : ℝ) < Real.exp y * Q.re := by
    have hscaled := mul_le_mul_of_nonneg_left
      hQneg hexp.le
    nlinarith
  have hsum : 0 < S + Q.re := by
    have hscaled : 0 < Real.exp y * (S + Q.re) := by
      nlinarith
    exact (mul_pos_iff_of_pos_left hexp).mp hscaled
  exact (div_pos_iff_of_pos_right hO).mp
    (hnormal.symm ▸ hsum)

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

theorem upperPositiveHalfGamma_scaled_sq_le
    (n : ℕ) (x : ℝ) :
    Real.Gamma ((n : ℝ) + 1 / 2) ^ 2 ≤
      ‖Complex.Gamma
        (((((n : ℝ) + 1 / 2) : ℝ) : ℂ) +
          Complex.I * (x : ℂ))‖ ^ 2 *
        Real.cosh (Real.pi * x) := by
  induction n with
  | zero =>
      norm_num only [Nat.cast_zero, zero_add]
      have hhalf :
          ‖Complex.Gamma
            (((1 / 2 : ℝ) : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 =
            Real.pi / Real.cosh (Real.pi * x) := by
        convert! norm_gamma_half_add_imaginary_sq x using 1; norm_num
      rw [hhalf, Real.Gamma_one_half_eq,
        Real.sq_sqrt Real.pi_pos.le]
      field_simp [(Real.cosh_pos (Real.pi * x)).ne']; norm_num
  | succ n ih =>
      let q : ℝ := (n : ℝ) + 1 / 2
      have hq : 0 < q := by
        try dsimp [q]
        positivity
      have hreal :
          Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) =
            q * Real.Gamma q := by
        convert! Real.Gamma_add_one hq.ne' using 1
        · simp [q, Nat.cast_add, Nat.cast_one]
          ring_nf
      let z : ℂ := (q : ℂ) + Complex.I * (x : ℂ)
      have hz : z ≠ 0 := by
        intro hzero
        have h := congrArg Complex.re hzero
        have hqzero : q = 0 := by simpa [z] using! h
        exact hq.ne' hqzero
      have hcomplex :
          Complex.Gamma
              (((((n + 1 : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) +
                Complex.I * (x : ℂ)) =
            z * Complex.Gamma z := by
        convert! Complex.Gamma_add_one z hz using 1
        · simp [z, q, Nat.cast_add, Nat.cast_one]
          ring_nf
      have hzlower : q ≤ ‖z‖ := by
        have h := Complex.abs_re_le_norm z
        simpa [z, abs_of_pos hq] using! h
      have hcosh : 0 ≤ Real.cosh (Real.pi * x) :=
        (Real.cosh_pos _).le
      have hqnorm : 0 ≤ ‖Complex.Gamma z‖ ^ 2 :=
        sq_nonneg _
      rw [hreal, hcomplex, norm_mul]
      have ih' :
          Real.Gamma q ^ 2 ≤
            ‖Complex.Gamma z‖ ^ 2 *
              Real.cosh (Real.pi * x) := by
        simpa [q, z] using! ih
      calc
        (q * Real.Gamma q) ^ 2 =
            q ^ 2 * Real.Gamma q ^ 2 := by ring
        _ ≤ q ^ 2 *
            (‖Complex.Gamma z‖ ^ 2 *
              Real.cosh (Real.pi * x)) :=
          mul_le_mul_of_nonneg_left ih' (sq_nonneg q)
        _ ≤ ‖z‖ ^ 2 *
            (‖Complex.Gamma z‖ ^ 2 *
              Real.cosh (Real.pi * x)) := by
          gcongr
        _ = (‖z‖ * ‖Complex.Gamma z‖) ^ 2 *
            Real.cosh (Real.pi * x) := by ring

theorem upperNegativeContour_shortMeasure_pointwise
    {ε ℓ κ η a : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (hκ : 1 ≤ κ)
    (hη : 0 < η) (hκη : κ + η ≤ 3)
    (ha : 0 < a)
    (hmargin : 0 ≤ shortMargin ε a) :
    ℓ * (-shortShellDensity ε a) * Real.cosh (κ * a) ≤
      (1 - 4 * ε) * upperGammaMeasureDensity ℓ η a := by
  have hfactor : 0 ≤ 1 - 4 * ε := by
    apply (mul_nonneg_iff_of_pos_right hη).mp
    exact mul_nonneg (by linarith [hεsmall]) hη.le
  have hmargintop : shortMargin ε a ≤ 1 - 10 * ε := by
    unfold shortMargin
    nlinarith [mul_nonneg hε.le ha.le]
  have hbase :
      (ℓ / 2) * Real.exp (-η * a) / a ^ 2 ≤
        upperGammaMeasureDensity ℓ η a := by
    have hvariance :=
      (upperGammaVarianceDensity_pointwise_bounds
        (η := η) hℓ ha).1
    apply (div_le_iff₀ (sq_pos_of_pos ha)).2
    nlinarith
  have hbasepos :
      0 ≤ (ℓ / 2) * Real.exp (-η * a) / a ^ 2 := by
    positivity
  have hratio :
      Real.cosh (κ * a) / Real.cosh a ≤
        Real.exp ((κ - 1) * a) := by
    convert! cosh_ratio_upper ha.le
      (sub_nonneg.mpr hκ) using 1; ring_nf
  have hexp :
      Real.exp ((η - 2) * a) *
        Real.exp ((κ - 1) * a) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg
      (show 0 ≤ 3 - (κ + η) by linarith) ha.le]
  have hcoefficient :
      shortMargin ε a * Real.exp ((η - 2) * a) *
          (Real.cosh (κ * a) / Real.cosh a) ≤
        1 - 4 * ε := by
    calc
      shortMargin ε a * Real.exp ((η - 2) * a) *
          (Real.cosh (κ * a) / Real.cosh a) ≤
        shortMargin ε a * Real.exp ((η - 2) * a) *
          Real.exp ((κ - 1) * a) := by
          gcongr
      _ = shortMargin ε a *
          (Real.exp ((η - 2) * a) *
            Real.exp ((κ - 1) * a)) := by ring
      _ ≤ shortMargin ε a := by
          simpa using! mul_le_mul_of_nonneg_left hexp hmargin
      _ ≤ 1 - 10 * ε := hmargintop
      _ ≤ 1 - 4 * ε := by linarith
  have hidentity :
      ℓ * (-shortShellDensity ε a) * Real.cosh (κ * a) =
        (shortMargin ε a * Real.exp ((η - 2) * a) *
          (Real.cosh (κ * a) / Real.cosh a)) *
          ((ℓ / 2) * Real.exp (-η * a) / a ^ 2) := by
    have he : Real.exp ((η - 2) * a) *
        Real.exp (-η * a) = Real.exp (-2 * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold shortShellDensity
    field_simp [ha.ne', (Real.cosh_pos a).ne']
    calc
      shortMargin ε a * Real.exp (-(2 * a)) =
          shortMargin ε a *
            (Real.exp ((η - 2) * a) *
              Real.exp (-η * a)) := by
            rw [he]
            congr 1
            ring_nf
      _ = shortMargin ε a * Real.exp (a * (η - 2)) *
            Real.exp (-(a * η)) := by
            rw [show a * (η - 2) = (η - 2) * a by ring,
              show -(a * η) = -η * a by ring]
            ring
  rw [hidentity]
  calc
    (shortMargin ε a * Real.exp ((η - 2) * a) *
        (Real.cosh (κ * a) / Real.cosh a)) *
        ((ℓ / 2) * Real.exp (-η * a) / a ^ 2) ≤
      (1 - 4 * ε) *
        ((ℓ / 2) * Real.exp (-η * a) / a ^ 2) :=
      mul_le_mul_of_nonneg_right hcoefficient hbasepos
    _ ≤ (1 - 4 * ε) * upperGammaMeasureDensity ℓ η a :=
      mul_le_mul_of_nonneg_left hbase hfactor

theorem upperNegativeContour_shortDamping_le_gamma
    {ε ℓ κ η : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (hκ : 1 ≤ κ)
    (hη : 0 < η) (hκη : κ + η ≤ 3)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (T : ℝ) :
    upperShortShellDamping ε ℓ (-κ - 1) T ≤
      (1 - 4 * ε) * upperGammaDamping ℓ η T := by
  let a₀ : ℝ := shortCutoff ε
  let A : ℝ := shortEndpoint ε
  have ha₀ : 0 < a₀ := by
    try dsimp [a₀, shortCutoff]
    positivity
  have hfactor : 0 ≤ 1 - 4 * ε := by linarith
  have hsubset : Ioc a₀ A ⊆ Ioi (0 : ℝ) := by
    intro a ha
    exact ha₀.trans ha.1
  have hgamma := upperGammaDampingIntegrand_integrable hℓ hη T
  have hgammaOn : IntegrableOn
      (upperGammaDampingIntegrand ℓ η T) (Ioc a₀ A) :=
    hgamma.mono_set hsubset
  have hscaledOn : IntegrableOn
      (fun a : ℝ => (1 - 4 * ε) *
        upperGammaDampingIntegrand ℓ η T a)
      (Ioc a₀ A) :=
    hgammaOn.const_mul (1 - 4 * ε)
  have hs := shortShellDensity_intervalIntegrable hε horder
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh (κ * a)) := by
    fun_prop
  have hosc : Continuous
      (fun a : ℝ => 1 - Real.cos (a * T)) := by
    fun_prop
  have hshortInterval : IntervalIntegrable
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T)))
      volume a₀ A := by
    have hneg : IntervalIntegrable
        (fun a : ℝ => -shortShellDensity ε a)
        volume a₀ A := by
      simpa [a₀, A, Pi.neg_apply] using! hs.neg
    exact ((hneg.const_mul ℓ).mul_continuousOn
      hcosh.continuousOn).mul_continuousOn
        hosc.continuousOn
  have hshortOn : IntegrableOn
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T))) (Ioc a₀ A) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (show a₀ ≤ A by exact horder)).mp hshortInterval
  have hpoint (a : ℝ) (ha : a ∈ Ioc a₀ A) :
      ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T)) ≤
        (1 - 4 * ε) *
          upperGammaDampingIntegrand ℓ η T a := by
    have hcomparison :=
      upperNegativeContour_shortMeasure_pointwise
        hε hεsmall hℓ hκ hη hκη
        (ha₀.trans ha.1)
        (hmargin a ⟨ha.1.le, ha.2⟩)
    have hoscNonneg : 0 ≤ 1 - Real.cos (a * T) :=
      sub_nonneg.mpr (Real.cos_le_one _)
    have hmul :=
      mul_le_mul_of_nonneg_right hcomparison hoscNonneg
    simpa [upperGammaDampingIntegrand, mul_assoc,
      mul_left_comm, mul_comm] using! hmul
  have hmono := setIntegral_mono_on
    hshortOn hscaledOn measurableSet_Ioc hpoint
  have hnonnegative :
      0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        upperGammaDampingIntegrand ℓ η T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    unfold upperGammaDampingIntegrand
    exact mul_nonneg
      (sub_nonneg.mpr (Real.cos_le_one _))
      (upperGammaMeasureDensity_pos hℓ ha).le
  have haesubset :
      Ioc a₀ A ≤ᶠ[ae (volume : Measure ℝ)] Ioi 0 :=
    Filter.Eventually.of_forall fun a ha => hsubset ha
  have hrestrict :=
    setIntegral_mono_set hgamma hnonnegative haesubset
  have hscaleRestrict :=
    mul_le_mul_of_nonneg_left hrestrict hfactor
  have hshortEq :
      upperShortShellDamping ε ℓ (-κ - 1) T =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (κ * a) *
              (1 - Real.cos (a * T)) := by
    unfold upperShortShellDamping
    rw [show 1 + (-κ - 1) = -κ by ring,
      ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le horder]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a ha
    change
      ℓ * ((-shortShellDensity ε a) *
        Real.cosh ((-κ) * a) *
          (1 - Real.cos (a * T))) =
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (κ * a) *
            (1 - Real.cos (a * T))
    rw [show (-κ) * a = -(κ * a) by ring,
      Real.cosh_neg]
    ring
  calc
    upperShortShellDamping ε ℓ (-κ - 1) T =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (κ * a) *
              (1 - Real.cos (a * T)) := hshortEq
    _ ≤ ∫ a : ℝ in Ioc a₀ A,
          (1 - 4 * ε) *
            upperGammaDampingIntegrand ℓ η T a := hmono
    _ = (1 - 4 * ε) *
          ∫ a : ℝ in Ioc a₀ A,
            upperGammaDampingIntegrand ℓ η T a := by
      rw [integral_const_mul]
    _ ≤ (1 - 4 * ε) *
          ∫ a : ℝ in Ioi 0,
            upperGammaDampingIntegrand ℓ η T a :=
      hscaleRestrict
    _ = (1 - 4 * ε) * upperGammaDamping ℓ η T := by
      rfl

def saddleNegativeContourOrdinate (ℓ : ℝ) (N : ℕ) : ℝ :=
  1 + (2 * (N : ℝ) + 1) / ℓ

def saddleNegativeGammaRate (ℓ : ℝ) (N : ℕ) : ℝ :=
  (2 * (N : ℝ) + 3) / ℓ

theorem saddleNegativeGammaRate_pos
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    0 < saddleNegativeGammaRate ℓ N := by
  unfold saddleNegativeGammaRate
  positivity

theorem one_le_saddleNegativeContourOrdinate
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    1 ≤ saddleNegativeContourOrdinate ℓ N := by
  unfold saddleNegativeContourOrdinate
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hq : 0 ≤ (2 * (N : ℝ) + 1) / ℓ := by positivity
  linarith

theorem saddleNegativeContourOrdinate_add_rate_le_three
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ) :
    saddleNegativeContourOrdinate ℓ N +
        saddleNegativeGammaRate ℓ N ≤ 3 := by
  unfold saddleNegativeContourOrdinate saddleNegativeGammaRate
  have hratio : (4 * (N : ℝ) + 4) / ℓ ≤ 2 := by
    apply (div_le_iff₀ hℓ).2
    norm_num [Nat.cast_add, Nat.cast_one] at hN
    nlinarith
  calc
    1 + (2 * (N : ℝ) + 1) / ℓ +
        (2 * (N : ℝ) + 3) / ℓ =
      1 + (4 * (N : ℝ) + 4) / ℓ := by ring
    _ ≤ 1 + 2 := by
      simpa [add_comm] using! add_le_add_left hratio 1
    _ = 3 := by norm_num

theorem upperNegativeContour_reflectedGamma_damping_exp_le_cosh
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) (s : ℝ) :
    Real.exp
        (2 * upperGammaDamping ℓ
          (saddleNegativeGammaRate ℓ N) (-s / ℓ)) ≤
      Real.cosh (Real.pi * (s / 2)) := by
  let η : ℝ := saddleNegativeGammaRate ℓ N
  let D : ℝ := upperGammaDamping ℓ η (-s / ℓ)
  let q : ℝ := (N : ℝ) + 3 / 2
  have hη : 0 < η := saddleNegativeGammaRate_pos hℓ N
  have hq : 0 < q := by
    try dsimp [q]
    positivity
  have hΓ : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hmod :
      ‖Complex.Gamma
        ((q : ℂ) + Complex.I * (((s / 2 : ℝ) : ℂ)))‖ =
        Real.Gamma q * Real.exp (-D) := by
    have h := upperGammaShifted_modulus_eq_exp_neg_damping
      hℓ hη (-s / ℓ)
    have hmass : ℓ * η / 2 = q := by
      try dsimp [η, q, saddleNegativeGammaRate]
      field_simp [hℓ.ne']
    have hfreq : ℓ * (-s / ℓ) / 2 = -s / 2 := by
      field_simp [hℓ.ne']
    rw [hmass, hfreq] at h
    have harg :
        ((q : ℂ) - Complex.I * (((-s / 2 : ℝ) : ℂ))) =
          (q : ℂ) + Complex.I * (((s / 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg] at h
    exact h
  have hhalf := upperPositiveHalfGamma_scaled_sq_le
    (N + 1) (s / 2)
  have hhalfnormal :
      Real.Gamma q ^ 2 ≤
        ‖Complex.Gamma
          ((q : ℂ) + Complex.I * (((s / 2 : ℝ) : ℂ)))‖ ^ 2 *
            Real.cosh (Real.pi * (s / 2)) := by
    have hcast : ((N + 1 : ℕ) : ℝ) + 1 / 2 = q := by
      try dsimp [q]
      norm_num [Nat.cast_add, Nat.cast_one]; ring
    rw [hcast] at hhalf
    exact hhalf
  rw [hmod, mul_pow] at hhalfnormal
  have hcancel :
      1 ≤ Real.exp (-D) ^ 2 *
        Real.cosh (Real.pi * (s / 2)) := by
    have hscaled :
        Real.Gamma q ^ 2 * 1 ≤
          Real.Gamma q ^ 2 *
            (Real.exp (-D) ^ 2 *
              Real.cosh (Real.pi * (s / 2))) := by
      simpa [mul_assoc] using! hhalfnormal
    exact le_of_mul_le_mul_left hscaled
      (sq_pos_of_pos hΓ)
  have hinverse :
      Real.exp (2 * D) * Real.exp (-D) ^ 2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert! Real.exp_zero using 1; ring_nf
  change Real.exp (2 * D) ≤ Real.cosh (Real.pi * (s / 2))
  calc
    Real.exp (2 * D) = Real.exp (2 * D) * 1 := by ring
    _ ≤ Real.exp (2 * D) *
        (Real.exp (-D) ^ 2 *
          Real.cosh (Real.pi * (s / 2))) :=
      mul_le_mul_of_nonneg_left hcancel (Real.exp_pos _).le
    _ = Real.cosh (Real.pi * (s / 2)) := by
      rw [show Real.exp (2 * D) *
        (Real.exp (-D) ^ 2 * Real.cosh (Real.pi * (s / 2))) =
        (Real.exp (2 * D) * Real.exp (-D) ^ 2) *
          Real.cosh (Real.pi * (s / 2)) by ring,
        hinverse, one_mul]

theorem upperNegativeHalfGamma_reflection_norm
    (N : ℕ) (s : ℝ) :
    ‖Complex.Gamma (upperNegativeHalfGammaArgument N s)‖ *
      ‖Complex.Gamma
        (((((N : ℝ) + 3 / 2) : ℝ) : ℂ) +
          Complex.I * (((s / 2 : ℝ) : ℂ)))‖ =
      Real.pi / Real.cosh (Real.pi * (s / 2)) := by
  induction N with
  | zero =>
      let z : ℂ := (1 / 2 : ℂ) +
        Complex.I * (((s / 2 : ℝ) : ℂ))
      have hz : z ≠ 0 := by
        intro hz0
        have h := congrArg Complex.re hz0
        norm_num [z] at h
      have hneg : -z ≠ 0 := neg_ne_zero.mpr hz
      have hargneg : upperNegativeHalfGammaArgument 0 s = -z := by
        simp [upperNegativeHalfGammaArgument, z]
        ring
      have hargpos :
          (((((0 : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) +
            Complex.I * (((s / 2 : ℝ) : ℂ))) = z + 1 := by
        simp [z]
        ring
      have hconjarg : -z + 1 = starRingEnd ℂ z := by
        try dsimp [z]
        simp only [map_add, map_div₀, Complex.conj_ofReal,
          Complex.conj_I, Complex.conj_ofNat, map_mul, map_one]
        push_cast
        ring
      have hnegRec := Complex.Gamma_add_one (-z) hneg
      rw [hconjarg, Complex.Gamma_conj] at hnegRec
      have hnegNorm :
          ‖Complex.Gamma z‖ =
            ‖z‖ * ‖Complex.Gamma (-z)‖ := by
        have h := congrArg norm hnegRec
        simpa [norm_mul] using! h
      have hposRec := Complex.Gamma_add_one z hz
      have hposNorm :
          ‖Complex.Gamma (z + 1)‖ =
            ‖z‖ * ‖Complex.Gamma z‖ := by
        simpa [norm_mul] using! congrArg norm hposRec
      rw [hargneg, hargpos, hposNorm]
      calc
        ‖Complex.Gamma (-z)‖ *
            (‖z‖ * ‖Complex.Gamma z‖) =
          (‖z‖ * ‖Complex.Gamma (-z)‖) *
            ‖Complex.Gamma z‖ := by ring
        _ = ‖Complex.Gamma z‖ ^ 2 := by
          rw [← hnegNorm]
          ring
        _ = Real.pi / Real.cosh (Real.pi * (s / 2)) := by
          try dsimp [z]
          convert! norm_gamma_half_add_imaginary_sq (s / 2)
            using 1
  | succ N ih =>
      let z : ℂ :=
        (((((N : ℝ) + 3 / 2) : ℝ) : ℂ) +
          Complex.I * (((s / 2 : ℝ) : ℂ)))
      have hz : z ≠ 0 := by
        intro hz0
        have h := congrArg Complex.re hz0
        simp [z] at h
        have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      have harg :
          upperNegativeHalfGammaArgument (N + 1) s = -z := by
        unfold upperNegativeHalfGammaArgument
        simp [z, Nat.cast_add, Nat.cast_one]
        ring
      have hpos :
          (((((N + 1 : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) +
            Complex.I * (((s / 2 : ℝ) : ℂ))) = z + 1 := by
        simp [z, Nat.cast_add, Nat.cast_one]
        ring
      have hnegRec := Complex.Gamma_add_one
        (upperNegativeHalfGammaArgument (N + 1) s)
        (upperNegativeHalfGammaArgument_ne_zero (N + 1) s)
      rw [upperNegativeHalfGammaArgument_succ_add_one] at hnegRec
      have hnegNorm :
          ‖Complex.Gamma (upperNegativeHalfGammaArgument N s)‖ =
            ‖z‖ *
              ‖Complex.Gamma
                (upperNegativeHalfGammaArgument (N + 1) s)‖ := by
        have h := congrArg norm hnegRec
        rw [norm_mul, harg, norm_neg] at h
        simpa only [harg] using! h
      have hposRec := Complex.Gamma_add_one z hz
      have hposNorm :
          ‖Complex.Gamma (z + 1)‖ =
            ‖z‖ * ‖Complex.Gamma z‖ := by
        simpa [norm_mul] using! congrArg norm hposRec
      rw [hpos, hposNorm]
      calc
        ‖Complex.Gamma
            (upperNegativeHalfGammaArgument (N + 1) s)‖ *
            (‖z‖ * ‖Complex.Gamma z‖) =
          (‖z‖ *
            ‖Complex.Gamma
              (upperNegativeHalfGammaArgument (N + 1) s)‖) *
              ‖Complex.Gamma z‖ := by ring
        _ = ‖Complex.Gamma
            (upperNegativeHalfGammaArgument N s)‖ *
              ‖Complex.Gamma z‖ := by rw [← hnegNorm]
        _ = Real.pi / Real.cosh (Real.pi * (s / 2)) := by
          simpa [z] using! ih

theorem upperNegativeHalfGamma_norm_eq_reflected_damping
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) (s : ℝ) :
    ‖Complex.Gamma (upperNegativeHalfGammaArgument N s)‖ =
      (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp
          (upperGammaDamping ℓ
            (saddleNegativeGammaRate ℓ N) (-s / ℓ)) /
          Real.cosh (Real.pi * (s / 2)) := by
  let η : ℝ := saddleNegativeGammaRate ℓ N
  let D : ℝ := upperGammaDamping ℓ η (-s / ℓ)
  let q : ℝ := (N : ℝ) + 3 / 2
  have hη : 0 < η := saddleNegativeGammaRate_pos hℓ N
  have hq : 0 < q := by
    try dsimp [q]
    positivity
  have hΓ : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hmass : ℓ * η / 2 = q := by
    try dsimp [η, q, saddleNegativeGammaRate]
    field_simp [hℓ.ne']
  have hfreq : ℓ * (-s / ℓ) / 2 = -s / 2 := by
    field_simp [hℓ.ne']
  have hmod := upperGammaShifted_modulus_eq_exp_neg_damping
    hℓ hη (-s / ℓ)
  rw [hmass, hfreq] at hmod
  have harg :
      ((q : ℂ) - Complex.I * (((-s / 2 : ℝ) : ℂ))) =
        (q : ℂ) + Complex.I * (((s / 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg] at hmod
  have href := upperNegativeHalfGamma_reflection_norm N s
  change
    ‖Complex.Gamma (upperNegativeHalfGammaArgument N s)‖ *
      ‖Complex.Gamma
        ((q : ℂ) + Complex.I * (((s / 2 : ℝ) : ℂ)))‖ =
      Real.pi / Real.cosh (Real.pi * (s / 2)) at href
  rw [hmod] at href
  change
    ‖Complex.Gamma (upperNegativeHalfGammaArgument N s)‖ =
      (Real.pi / Real.Gamma q) * Real.exp D /
        Real.cosh (Real.pi * (s / 2))
  rw [Real.exp_neg] at href
  field_simp [hΓ.ne', (Real.exp_pos D).ne',
    (Real.cosh_pos (Real.pi * (s / 2))).ne'] at href ⊢
  simpa [D, neg_div, mul_comm, mul_left_comm, mul_assoc] using! href

theorem upper_log_cosh_ge_abs_sub_log_two (x : ℝ) :
    |x| - Real.log 2 ≤ Real.log (Real.cosh x) := by
  have hhalf : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have hp := (Real.exp_pos (-|x|)).le
    linarith
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (Real.cosh_pos x), Real.exp_sub,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact hhalf

theorem upperNegativeContour_gamma_mul_exp_short_le
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (s : ℝ) :
    ‖Complex.Gamma (upperNegativeHalfGammaArgument N s)‖ *
      Real.exp
        (upperShortShellDamping ε ℓ
          (-saddleNegativeContourOrdinate ℓ N - 1)
          (-s / ℓ)) ≤
      (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp (2 * ε * Real.log 2) *
          Real.exp (-ε * Real.pi * |s|) := by
  let κ : ℝ := saddleNegativeContourOrdinate ℓ N
  let η : ℝ := saddleNegativeGammaRate ℓ N
  let T : ℝ := -s / ℓ
  let D : ℝ := upperGammaDamping ℓ η T
  let C : ℝ := Real.cosh (Real.pi * (s / 2))
  have hκ : 1 ≤ κ := one_le_saddleNegativeContourOrdinate hℓ N
  have hη : 0 < η := saddleNegativeGammaRate_pos hℓ N
  have hκη : κ + η ≤ 3 :=
    saddleNegativeContourOrdinate_add_rate_le_three hℓ N hN
  have hshort := upperNegativeContour_shortDamping_le_gamma
    hε hεsmall hℓ hκ hη hκη horder hmargin T
  have hD : 0 ≤ D := upperGammaDamping_nonneg hℓ T
  have hC : 0 < C := Real.cosh_pos _
  have hreflect :=
    upperNegativeContour_reflectedGamma_damping_exp_le_cosh
      hℓ N s
  have hDlog : 2 * D ≤ Real.log C := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hC]
    exact hreflect
  have hlog := upper_log_cosh_ge_abs_sub_log_two
    (Real.pi * (s / 2))
  have hfactor : 0 ≤ 2 - 4 * ε := by linarith
  have hphase :
      (2 - 4 * ε) * D - Real.log C ≤
        -(2 * ε) * Real.log C := by
    nlinarith [mul_nonneg hfactor
      (show 0 ≤ Real.log C - 2 * D by linarith)]
  have hlogphase :
      -(2 * ε) * Real.log C ≤
        2 * ε * Real.log 2 - ε * Real.pi * |s| := by
    have habs : |Real.pi * (s / 2)| =
        Real.pi * |s| / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [habs] at hlog
    nlinarith [mul_nonneg (show 0 ≤ 2 * ε by positivity)
      (show 0 ≤ Real.log C -
        (Real.pi * |s| / 2 - Real.log 2) by
        try dsimp [C]
        linarith)]
  have hΓ : 0 < Real.Gamma ((N : ℝ) + 3 / 2) := by
    apply Real.Gamma_pos_of_pos
    positivity
  have hpref : 0 ≤ Real.pi /
      Real.Gamma ((N : ℝ) + 3 / 2) := by positivity
  rw [upperNegativeHalfGamma_norm_eq_reflected_damping
    hℓ N s]
  change
    ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
      Real.exp D / C) *
        Real.exp (upperShortShellDamping ε ℓ (-κ - 1) T) ≤
      (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp (2 * ε * Real.log 2) *
          Real.exp (-ε * Real.pi * |s|)
  have hshortexp :
      Real.exp (upperShortShellDamping ε ℓ (-κ - 1) T) ≤
        Real.exp ((1 - 4 * ε) * D) :=
    Real.exp_le_exp.mpr hshort
  calc
    ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
      Real.exp D / C) *
        Real.exp (upperShortShellDamping ε ℓ (-κ - 1) T) ≤
      ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp D / C) *
          Real.exp ((1 - 4 * ε) * D) := by
            gcongr
    _ = (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp ((2 - 4 * ε) * D - Real.log C) := by
      have he :
          Real.exp D * Real.exp ((1 - 4 * ε) * D) =
            Real.exp ((2 - 4 * ε) * D) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.exp_sub, Real.exp_log hC]
      calc
        ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
          Real.exp D / C) *
            Real.exp ((1 - 4 * ε) * D) =
          (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
            (Real.exp D *
              Real.exp ((1 - 4 * ε) * D)) / C := by ring
        _ = (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
            Real.exp ((2 - 4 * ε) * D) / C := by rw [he]
        _ = (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
            (Real.exp ((2 - 4 * ε) * D) / C) := by ring
    _ ≤ (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp (-(2 * ε) * Real.log C) := by
      gcongr
    _ ≤ (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp
          (2 * ε * Real.log 2 - ε * Real.pi * |s|) := by
      gcongr
    _ = (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
        Real.exp (2 * ε * Real.log 2) *
          Real.exp (-ε * Real.pi * |s|) := by
      rw [show 2 * ε * Real.log 2 - ε * Real.pi * |s| =
        (2 * ε * Real.log 2) + (-ε * Real.pi * |s|) by ring,
        Real.exp_add]
      ring

theorem upperShortShellDamping_neg_frequency
    (ε ℓ δ T : ℝ) :
    upperShortShellDamping ε ℓ δ (-T) =
      upperShortShellDamping ε ℓ δ T := by
  unfold upperShortShellDamping
  apply congrArg (ℓ * ·)
  apply intervalIntegral.integral_congr
  intro a ha
  change
    (-shortShellDensity ε a) *
        Real.cosh ((1 + δ) * a) *
          (1 - Real.cos (a * (-T))) =
      (-shortShellDensity ε a) *
        Real.cosh ((1 + δ) * a) *
          (1 - Real.cos (a * T))
  rw [show a * (-T) = -(a * T) by ring, Real.cos_neg]

theorem saddleTaylorContour_gammaArgument
    (N : ℕ) (s : ℝ) :
    (((saddleTaylorContour N : ℂ) +
      (s : ℂ) * Complex.I) / 2) =
      upperNegativeHalfGammaArgument N (-s) := by
  unfold saddleTaylorContour upperNegativeHalfGammaArgument
  push_cast
  ring

theorem saddleTaylorContour_shellArgument
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) (s : ℝ) :
    Complex.I *
        (((saddleTaylorContour N : ℂ) +
          (s : ℂ) * Complex.I) - (ℓ : ℂ)) /
          (ℓ : ℂ) =
      ((-s / ℓ : ℝ) : ℂ) +
        Complex.I *
          (((-saddleNegativeContourOrdinate ℓ N : ℝ) : ℂ)) := by
  unfold saddleTaylorContour saddleNegativeContourOrdinate
  push_cast
  field_simp [hℓ.ne']
  ring_nf
  simp [Complex.I_sq]; ring

theorem saddleNegativeContourOrdinate_le_two
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ) :
    saddleNegativeContourOrdinate ℓ N ≤ 2 := by
  unfold saddleNegativeContourOrdinate
  have hratio : (2 * (N : ℝ) + 1) / ℓ ≤ 1 := by
    apply (div_le_iff₀ hℓ).2
    norm_num [Nat.cast_add, Nat.cast_one] at hN
    nlinarith
  linarith

theorem upperNegativeContour_gamma_mul_shellExponential_le
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (s : ℝ) :
    ‖Complex.Gamma
        (((saddleTaylorContour N : ℂ) +
          (s : ℂ) * Complex.I) / 2) *
      Complex.exp
        ((ℓ : ℂ) * mellinShellPhase ε
          (Complex.I *
            (((saddleTaylorContour N : ℂ) +
              (s : ℂ) * Complex.I) - (ℓ : ℂ)) /
                (ℓ : ℂ)))‖ ≤
      Real.exp
        (ℓ * realHyperbolicShellPhase ε
          (saddleNegativeContourOrdinate ℓ N)) *
        ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
          Real.exp (2 * ε * Real.log 2) *
            Real.exp (-ε * Real.pi * |s|)) := by
  let κ : ℝ := saddleNegativeContourOrdinate ℓ N
  let T : ℝ := -s / ℓ
  let δ : ℝ := -κ - 1
  let S : ℝ := upperShortShellDamping ε ℓ δ T
  let P : ℝ := positiveShellDamping ε ℓ δ T
  have hP : 0 ≤ P := positiveShellDamping_nonneg hℓ.le
  have hgamma := upperNegativeContour_gamma_mul_exp_short_le
    hε hεsmall hℓ N hN horder hmargin (-s)
  have heven :
      upperShortShellDamping ε ℓ δ (-(-s) / ℓ) = S := by
    have h := upperShortShellDamping_neg_frequency
      ε ℓ δ T
    have hfreq : -T = -(-s) / ℓ := by
      try dsimp [T]
      ring
    rw [hfreq] at h
    exact h
  have hgamma' :
      ‖Complex.Gamma
        (upperNegativeHalfGammaArgument N (-s))‖ *
          Real.exp S ≤
        (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
          Real.exp (2 * ε * Real.log 2) *
            Real.exp (-ε * Real.pi * |s|) := by
    have h :
        ‖Complex.Gamma
          (upperNegativeHalfGammaArgument N (-s))‖ *
            Real.exp
              (upperShortShellDamping ε ℓ δ (s / ℓ)) ≤
          (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
            Real.exp (2 * ε * Real.log 2) *
              Real.exp (-ε * Real.pi * |s|) := by
      simpa [κ, δ, abs_neg] using! hgamma
    have hfreq : s / ℓ = -T := by
      try dsimp [T]
      ring
    rw [hfreq, upperShortShellDamping_neg_frequency] at h
    exact h
  have hshell := norm_saddleShellExponential_eq_exp_neg_damping
    hε horder ℓ T (-κ)
  have hshell' :
      ‖Complex.exp
        ((ℓ : ℂ) * mellinShellPhase ε
          ((T : ℂ) + Complex.I * ((-κ : ℝ) : ℂ)))‖ =
        Real.exp (ℓ * realHyperbolicShellPhase ε κ) *
          Real.exp (-(P - S)) := by
    rw [realHyperbolicShellPhase_neg] at hshell
    convert! hshell using 1
  have hexp : Real.exp (-(P - S)) ≤ Real.exp S := by
    apply Real.exp_le_exp.mpr
    linarith
  rw [saddleTaylorContour_gammaArgument,
    saddleTaylorContour_shellArgument hℓ N s,
    norm_mul, hshell']
  calc
    ‖Complex.Gamma (upperNegativeHalfGammaArgument N (-s))‖ *
        (Real.exp (ℓ * realHyperbolicShellPhase ε κ) *
          Real.exp (-(P - S))) ≤
      ‖Complex.Gamma (upperNegativeHalfGammaArgument N (-s))‖ *
        (Real.exp (ℓ * realHyperbolicShellPhase ε κ) *
          Real.exp S) := by
        gcongr
    _ = Real.exp (ℓ * realHyperbolicShellPhase ε κ) *
        (‖Complex.Gamma (upperNegativeHalfGammaArgument N (-s))‖ *
          Real.exp S) := by ring
    _ ≤ Real.exp (ℓ * realHyperbolicShellPhase ε κ) *
        ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
          Real.exp (2 * ε * Real.log 2) *
            Real.exp (-ε * Real.pi * |s|)) :=
      mul_le_mul_of_nonneg_left hgamma' (Real.exp_pos _).le

def saddleNegativeFrequencyMajorant (ε s : ℝ) : ℝ :=
  (1 + |s|) ^ 3 * Real.exp (-ε * Real.pi * |s|)

theorem saddleNegativeFrequencyMajorant_integrable
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (saddleNegativeFrequencyMajorant ε) := by
  have hrate : 0 < ε * Real.pi := mul_pos hε Real.pi_pos
  have h0 := integrable_abs_pow_mul_exp_neg_mul_abs 0 hrate
  have h1 := integrable_abs_pow_mul_exp_neg_mul_abs 1 hrate
  have h2 := integrable_abs_pow_mul_exp_neg_mul_abs 2 hrate
  have h3 := integrable_abs_pow_mul_exp_neg_mul_abs 3 hrate
  have hsum := h0.add
    ((h1.const_mul 3).add
      ((h2.const_mul 3).add h3))
  apply hsum.congr
  filter_upwards [] with s
  unfold saddleNegativeFrequencyMajorant
  simp only [Pi.add_apply, pow_zero, pow_one]
  ring_nf

theorem norm_plusPolynomial_negativeContour_le
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ)
    (s : ℝ) :
    ‖plusPolynomial ε
      (Complex.I *
        (((saddleTaylorContour N : ℂ) +
          (s : ℂ) * Complex.I) - (ℓ : ℂ)) /
            (ℓ : ℂ))‖ ≤
      27 * (1 + |beta ε|) * (1 + |s|) ^ 3 := by
  let κ : ℝ := saddleNegativeContourOrdinate ℓ N
  have hκ : 1 ≤ κ :=
    one_le_saddleNegativeContourOrdinate hℓ N
  have hκtop : κ ≤ 2 :=
    saddleNegativeContourOrdinate_le_two hℓ N hN
  have hℓone : 1 ≤ ℓ := by
    norm_num [Nat.cast_add, Nat.cast_one] at hN
    have hcast : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hdivide : |s| / ℓ ≤ |s| :=
    (div_le_self (abs_nonneg s) hℓone)
  have hnorm :
      ‖((-s / ℓ : ℝ) : ℂ) +
        Complex.I * (((-κ : ℝ) : ℂ))‖ ≤
        |s| / ℓ + κ := by
    calc
      ‖((-s / ℓ : ℝ) : ℂ) +
        Complex.I * (((-κ : ℝ) : ℂ))‖ ≤
        ‖((-s / ℓ : ℝ) : ℂ)‖ +
          ‖Complex.I * (((-κ : ℝ) : ℂ))‖ :=
        norm_add_le _ _
      _ = |s| / ℓ + κ := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ,
          abs_of_nonneg (show 0 ≤ κ by linarith)]
  have hbase :
      1 + ‖((-s / ℓ : ℝ) : ℂ) +
        Complex.I * (((-κ : ℝ) : ℂ))‖ ≤
        3 * (1 + |s|) := by
    nlinarith [abs_nonneg s]
  rw [saddleTaylorContour_shellArgument hℓ N s]
  calc
    ‖plusPolynomial ε
        (((-s / ℓ : ℝ) : ℂ) +
          Complex.I * (((-κ : ℝ) : ℂ)))‖ ≤
      (1 + |beta ε|) *
        (1 + ‖((-s / ℓ : ℝ) : ℂ) +
          Complex.I * (((-κ : ℝ) : ℂ))‖) ^ 3 :=
      norm_plusPolynomial_le ε _
    _ ≤ (1 + |beta ε|) *
        (3 * (1 + |s|)) ^ 3 := by
      gcongr
    _ = 27 * (1 + |beta ε|) * (1 + |s|) ^ 3 := by
      ring

theorem saddleNegativeContour_piExponential_norm
    (ℓ : ℝ) (N : ℕ) (s : ℝ) :
    ‖Complex.exp
      ((((ℓ : ℂ) -
        ((saddleTaylorContour N : ℂ) +
          (s : ℂ) * Complex.I)) *
          (Real.log Real.pi : ℂ) / 2))‖ =
      Real.exp
        ((ℓ - saddleTaylorContour N) *
          Real.log Real.pi / 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

def saddleNegativeMellinMajorantCoefficient
    (ε ℓ : ℝ) (N : ℕ) : ℝ :=
  27 * (1 + |beta ε|) *
    Real.exp (2 * ε * Real.log 2) *
    (Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
    Real.exp
      ((ℓ - saddleTaylorContour N) *
        Real.log Real.pi / 2) *
    Real.exp
      (ℓ * realHyperbolicShellPhase ε
        (saddleNegativeContourOrdinate ℓ N))

theorem plusSaddleMellinData_negativeContour_norm_le
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (s : ℝ) :
    ‖plusSaddleMellinData ε ℓ
        ((saddleTaylorContour N : ℂ) +
          (s : ℂ) * Complex.I)‖ ≤
      saddleNegativeMellinMajorantCoefficient ε ℓ N *
        saddleNegativeFrequencyMajorant ε s := by
  let z : ℂ := (saddleTaylorContour N : ℂ) +
    (s : ℂ) * Complex.I
  let q : ℂ := Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)
  have hfactor :=
    upperNegativeContour_gamma_mul_shellExponential_le
      hε hεsmall hℓ N hN horder hmargin s
  have hpoly := norm_plusPolynomial_negativeContour_le
    (ε := ε) hℓ N hN s
  have hpi := saddleNegativeContour_piExponential_norm
    ℓ N s
  change ‖plusSaddleMellinData ε ℓ z‖ ≤ _
  unfold plusSaddleMellinData saddleMellinEnvelope
  change
    ‖(Complex.exp
      (((ℓ : ℂ) - z) * (Real.log Real.pi : ℂ) / 2) *
        Complex.Gamma (z / 2) *
          Complex.exp ((ℓ : ℂ) * mellinShellPhase ε q)) *
            plusPolynomial ε q‖ ≤ _
  calc
    ‖(Complex.exp
      (((ℓ : ℂ) - z) * (Real.log Real.pi : ℂ) / 2) *
        Complex.Gamma (z / 2) *
          Complex.exp ((ℓ : ℂ) * mellinShellPhase ε q)) *
            plusPolynomial ε q‖ =
      ‖Complex.exp
        (((ℓ : ℂ) - z) * (Real.log Real.pi : ℂ) / 2)‖ *
        ‖Complex.Gamma (z / 2) *
          Complex.exp ((ℓ : ℂ) * mellinShellPhase ε q)‖ *
            ‖plusPolynomial ε q‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      ring
    _ ≤ Real.exp
        ((ℓ - saddleTaylorContour N) *
          Real.log Real.pi / 2) *
        (Real.exp
          (ℓ * realHyperbolicShellPhase ε
            (saddleNegativeContourOrdinate ℓ N)) *
          ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
            Real.exp (2 * ε * Real.log 2) *
              Real.exp (-ε * Real.pi * |s|))) *
          (27 * (1 + |beta ε|) * (1 + |s|) ^ 3) := by
      have hfactor' :
          ‖Complex.Gamma (z / 2) *
            Complex.exp ((ℓ : ℂ) * mellinShellPhase ε q)‖ ≤
            Real.exp
              (ℓ * realHyperbolicShellPhase ε
                (saddleNegativeContourOrdinate ℓ N)) *
              ((Real.pi / Real.Gamma ((N : ℝ) + 3 / 2)) *
                Real.exp (2 * ε * Real.log 2) *
                  Real.exp (-ε * Real.pi * |s|)) := by
        simpa [z, q] using! hfactor
      have hpoly' :
          ‖plusPolynomial ε q‖ ≤
            27 * (1 + |beta ε|) * (1 + |s|) ^ 3 := by
        simpa [z, q] using! hpoly
      have hpi' :
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ =
            Real.exp
              ((ℓ - saddleTaylorContour N) *
                Real.log Real.pi / 2) := by
        simpa [z] using! hpi
      rw [hpi']
      gcongr
    _ = saddleNegativeMellinMajorantCoefficient ε ℓ N *
        saddleNegativeFrequencyMajorant ε s := by
      unfold saddleNegativeMellinMajorantCoefficient
        saddleNegativeFrequencyMajorant
      ring

def saddleNegativeFrequencyMass (ε : ℝ) : ℝ :=
  ∫ s : ℝ, saddleNegativeFrequencyMajorant ε s

theorem saddleNegativeFrequencyMass_nonneg (ε : ℝ) :
    0 ≤ saddleNegativeFrequencyMass ε := by
  unfold saddleNegativeFrequencyMass
  apply integral_nonneg
  intro s
  unfold saddleNegativeFrequencyMajorant
  positivity

theorem plusSaddleMellinData_negativeContour_integral_norm_le
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a) :
    (∫ s : ℝ,
      ‖plusSaddleMellinData ε ℓ
        ((saddleTaylorContour N : ℂ) +
          (s : ℂ) * Complex.I)‖) ≤
      saddleNegativeMellinMajorantCoefficient ε ℓ N *
        saddleNegativeFrequencyMass ε := by
  have hdata : Integrable
      (fun s : ℝ =>
        plusSaddleMellinData ε ℓ
          ((saddleTaylorContour N : ℂ) +
            (s : ℂ) * Complex.I)) := by
    simpa using!
      plusSaddleMellinData_shiftedLine_moment_integrable
        hε hℓ horder
        (fun n : ℕ => saddleTaylorContour_ne_pole N n) 0
  have hmajor : Integrable
      (fun s : ℝ =>
        saddleNegativeMellinMajorantCoefficient ε ℓ N *
          saddleNegativeFrequencyMajorant ε s) :=
    (saddleNegativeFrequencyMajorant_integrable hε).const_mul
      (saddleNegativeMellinMajorantCoefficient ε ℓ N)
  calc
    (∫ s : ℝ,
      ‖plusSaddleMellinData ε ℓ
        ((saddleTaylorContour N : ℂ) +
          (s : ℂ) * Complex.I)‖) ≤
      ∫ s : ℝ,
        saddleNegativeMellinMajorantCoefficient ε ℓ N *
          saddleNegativeFrequencyMajorant ε s := by
        apply integral_mono hdata.norm hmajor
        intro s
        exact plusSaddleMellinData_negativeContour_norm_le
          hε hεsmall hℓ N hN horder hmargin s
    _ = saddleNegativeMellinMajorantCoefficient ε ℓ N *
          saddleNegativeFrequencyMass ε := by
      rw [integral_const_mul]
      rfl

theorem plusSaddleTaylorRemainder_negativeContour_bound
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    {r : ℝ} (hr : 0 < r) :
    ‖plusSaddleTaylorRemainder ε ℓ N r‖ ≤
      (1 / (2 * Real.pi)) * r ^ (2 * N + 1) *
        saddleNegativeMellinMajorantCoefficient ε ℓ N *
          saddleNegativeFrequencyMass ε := by
  let a : ℝ := saddleTaylorContour N
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hdata : Integrable
      (fun t : ℝ => plusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    simpa [a] using!
      plusSaddleMellinData_shiftedLine_moment_integrable
        hε hℓ horder
        (fun n : ℕ => saddleTaylorContour_ne_pole N n) 0
  have hline :=
    plusSaddleMellinData_negativeContour_integral_norm_le
      hε hεsmall hℓ N hN horder hmargin
  have hc : ‖c‖ = 1 / (2 * Real.pi) := by
    try dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  unfold plusSaddleTaylorRemainder
  change
    ‖c *
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
            plusSaddleMellinData ε ℓ
              ((a : ℂ) + (t : ℂ) * Complex.I))‖ ≤ _
  rw [norm_mul, hc]
  calc
    (1 / (2 * Real.pi)) *
        ‖∫ t : ℝ,
          saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
              plusSaddleMellinData ε ℓ
                ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (1 / (2 * Real.pi)) *
        (∫ t : ℝ,
          ‖saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
              plusSaddleMellinData ε ℓ
                ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
        gcongr
        exact MeasureTheory.norm_integral_le_integral_norm _
    _ = (1 / (2 * Real.pi)) *
        (r ^ (2 * N + 1) *
          (∫ t : ℝ,
            ‖plusSaddleMellinData ε ℓ
              ((a : ℂ) + (t : ℂ) * Complex.I)‖)) := by
      rw [saddleMellinInversePower_shiftedLine_integral_norm
        hr (plusSaddleMellinData ε ℓ) hdata]
      change
        (1 / (2 * Real.pi)) *
          (r ^ (-(saddleTaylorContour N)) * _) = _
      rw [saddleTaylorContour_rpow]
    _ ≤ (1 / (2 * Real.pi)) *
        (r ^ (2 * N + 1) *
          (saddleNegativeMellinMajorantCoefficient ε ℓ N *
            saddleNegativeFrequencyMass ε)) := by
      gcongr
    _ = (1 / (2 * Real.pi)) * r ^ (2 * N + 1) *
          saddleNegativeMellinMajorantCoefficient ε ℓ N *
            saddleNegativeFrequencyMass ε := by ring

theorem saddleSmallRadiusVariable_sqrt_eq_source
    (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (saddleSmallRadiusVariable ε r) =
      r * Real.exp
        (Real.log Real.pi / 2 + saddleShellDerivativeOne ε) := by
  let q : ℝ := r * Real.exp
    (Real.log Real.pi / 2 + saddleShellDerivativeOne ε)
  have hq : 0 ≤ q := by
    try dsimp [q]
    positivity
  have he :
      Real.exp
        (Real.log Real.pi / 2 + saddleShellDerivativeOne ε) ^ 2 =
        Real.pi * Real.exp (2 * saddleShellDerivativeOne ε) := by
    rw [pow_two, ← Real.exp_add]
    rw [show
      (Real.log Real.pi / 2 + saddleShellDerivativeOne ε) +
          (Real.log Real.pi / 2 + saddleShellDerivativeOne ε) =
        Real.log Real.pi + 2 * saddleShellDerivativeOne ε by ring,
      Real.exp_add, Real.exp_log Real.pi_pos]
  have hsq : q ^ 2 = saddleSmallRadiusVariable ε r := by
    try dsimp [q]
    rw [mul_pow, he]
    unfold saddleSmallRadiusVariable
    ring
  have hsqrt := Real.sq_sqrt
    (saddleSmallRadiusVariable_nonneg ε r)
  have hsqrtpos := Real.sqrt_nonneg
    (saddleSmallRadiusVariable ε r)
  change Real.sqrt (saddleSmallRadiusVariable ε r) = q
  nlinarith

theorem saddleSmallRadiusVariable_halfIntegerFactor
    (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    r ^ (2 * N + 1) *
      Real.exp
        (((2 * N + 1 : ℕ) : ℝ) *
          (Real.log Real.pi / 2 +
            saddleShellDerivativeOne ε)) =
      Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N := by
  let q : ℝ := r * Real.exp
    (Real.log Real.pi / 2 + saddleShellDerivativeOne ε)
  have hsqrt := saddleSmallRadiusVariable_sqrt_eq_source ε hr
  have hq : q ^ 2 = saddleSmallRadiusVariable ε r := by
    have he :
        Real.exp
          (Real.log Real.pi / 2 + saddleShellDerivativeOne ε) ^ 2 =
          Real.pi * Real.exp (2 * saddleShellDerivativeOne ε) := by
      rw [pow_two, ← Real.exp_add]
      rw [show
        (Real.log Real.pi / 2 + saddleShellDerivativeOne ε) +
            (Real.log Real.pi / 2 + saddleShellDerivativeOne ε) =
          Real.log Real.pi + 2 * saddleShellDerivativeOne ε by ring,
        Real.exp_add, Real.exp_log Real.pi_pos]
    try dsimp [q]
    rw [mul_pow, he]
    unfold saddleSmallRadiusVariable
    ring
  rw [Real.exp_nat_mul]
  rw [← mul_pow]
  change q ^ (2 * N + 1) =
    Real.sqrt (saddleSmallRadiusVariable ε r) *
      saddleSmallRadiusVariable ε r ^ N
  rw [hsqrt, ← hq]
  change q ^ (2 * N + 1) = q * (q ^ 2) ^ N
  rw [← pow_mul, pow_succ]
  ring

def saddleNegativeContourPhaseError
    (ε ℓ : ℝ) (N : ℕ) : ℝ :=
  ℓ *
      (realHyperbolicShellPhase ε
        (saddleNegativeContourOrdinate ℓ N) -
          realHyperbolicShellPhase ε 1) -
    (((2 * N + 1 : ℕ) : ℝ) *
      saddleShellDerivativeOne ε)

theorem saddleNegativeContour_sourceNormalizationFactor
    (ε ℓ : ℝ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ (2 * N + 1) *
      Real.exp
        ((ℓ - saddleTaylorContour N) *
          Real.log Real.pi / 2) *
      Real.exp
        (ℓ * realHyperbolicShellPhase ε
          (saddleNegativeContourOrdinate ℓ N)) /
      (Real.exp ((ℓ / 2) * Real.log Real.pi) *
        Real.exp (ℓ * realHyperbolicShellPhase ε 1)) =
      Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N *
          Real.exp (saddleNegativeContourPhaseError ε ℓ N) := by
  have hrad := saddleSmallRadiusVariable_halfIntegerFactor
    ε hr N
  have hden :
      Real.exp ((ℓ / 2) * Real.log Real.pi) *
        Real.exp (ℓ * realHyperbolicShellPhase ε 1) ≠ 0 := by
    positivity
  field_simp [hden]
  rw [show ℓ * Real.log Real.pi / 2 =
    (ℓ / 2) * Real.log Real.pi by ring]
  rw [show
    Real.exp ((ℓ / 2) * Real.log Real.pi) *
        Real.exp (ℓ * realHyperbolicShellPhase ε 1) *
        Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N *
        Real.exp (saddleNegativeContourPhaseError ε ℓ N) =
      (Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N) *
        (Real.exp ((ℓ / 2) * Real.log Real.pi) *
          Real.exp (ℓ * realHyperbolicShellPhase ε 1) *
          Real.exp (saddleNegativeContourPhaseError ε ℓ N)) by ring]
  rw [← hrad]
  unfold saddleNegativeContourPhaseError saddleTaylorContour
  push_cast
  have hexponents :
      Real.exp
          ((ℓ - -(2 * (N : ℝ) + 1)) *
            Real.log Real.pi / 2) *
        Real.exp
          (ℓ * realHyperbolicShellPhase ε
            (saddleNegativeContourOrdinate ℓ N)) =
      Real.exp
          ((2 * (N : ℝ) + 1) *
            (Real.log Real.pi / 2 +
              saddleShellDerivativeOne ε)) *
        (Real.exp ((ℓ / 2) * Real.log Real.pi) *
          Real.exp (ℓ * realHyperbolicShellPhase ε 1) *
          Real.exp
            (ℓ *
              (realHyperbolicShellPhase ε
                (saddleNegativeContourOrdinate ℓ N) -
                  realHyperbolicShellPhase ε 1) -
              (2 * (N : ℝ) + 1) *
                saddleShellDerivativeOne ε)) := by
    rw [← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    r ^ (2 * N + 1) *
      Real.exp
        ((ℓ - -(2 * (N : ℝ) + 1)) *
          Real.log Real.pi / 2) *
      Real.exp
        (ℓ * realHyperbolicShellPhase ε
          (saddleNegativeContourOrdinate ℓ N)) =
      r ^ (2 * N + 1) *
        (Real.exp
          ((ℓ - -(2 * (N : ℝ) + 1)) *
            Real.log Real.pi / 2) *
          Real.exp
            (ℓ * realHyperbolicShellPhase ε
              (saddleNegativeContourOrdinate ℓ N))) := by ring
    _ = r ^ (2 * N + 1) *
      (Real.exp
          ((2 * (N : ℝ) + 1) *
            (Real.log Real.pi / 2 +
              saddleShellDerivativeOne ε)) *
        (Real.exp ((ℓ / 2) * Real.log Real.pi) *
          Real.exp (ℓ * realHyperbolicShellPhase ε 1) *
          Real.exp
            (ℓ *
              (realHyperbolicShellPhase ε
                (saddleNegativeContourOrdinate ℓ N) -
                  realHyperbolicShellPhase ε 1) -
              (2 * (N : ℝ) + 1) *
                saddleShellDerivativeOne ε))) := by
        rw [hexponents]
    _ = _ := by ring

def saddleNegativeRelativeCoefficient (ε : ℝ) : ℝ :=
  27 * (1 + |beta ε|) *
    Real.exp (2 * ε * Real.log 2) *
      saddleNegativeFrequencyMass ε / (4 * beta ε)

theorem saddleNegativeRelativeCoefficient_nonneg
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ saddleNegativeRelativeCoefficient ε := by
  unfold saddleNegativeRelativeCoefficient
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (by positivity)
          (by positivity))
        (Real.exp_pos _).le)
      (saddleNegativeFrequencyMass_nonneg ε))
    (mul_pos (by norm_num) (beta_pos hε)).le

theorem saddleNegativeContour_normalizedMajorant_eq
    {ε : ℝ} (hε : 0 < ε)
    (ℓ : ℝ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((1 / (2 * Real.pi)) * r ^ (2 * N + 1) *
      saddleNegativeMellinMajorantCoefficient ε ℓ N *
        saddleNegativeFrequencyMass ε) /
          saddleOriginValue ε ℓ =
      saddleNegativeRelativeCoefficient ε *
        Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N /
          Real.Gamma ((N : ℝ) + 3 / 2) *
            Real.exp (saddleNegativeContourPhaseError ε ℓ N) := by
  have hb : beta ε ≠ 0 := (beta_pos hε).ne'
  have hΓ : Real.Gamma ((N : ℝ) + 3 / 2) ≠ 0 := by
    apply (Real.Gamma_pos_of_pos (by positivity)).ne'
  have horigin :
      saddleOriginValue ε ℓ =
        2 *
          (Real.exp ((ℓ / 2) * Real.log Real.pi) *
            Real.exp (ℓ * realHyperbolicShellPhase ε 1)) *
          beta ε := by
    unfold saddleOriginValue
    rw [Real.rpow_def_of_pos Real.pi_pos]
    rw [show Real.log Real.pi * (ℓ / 2) =
      (ℓ / 2) * Real.log Real.pi by ring]
    ring
  have hphase := saddleNegativeContour_sourceNormalizationFactor
    ε ℓ N hr
  calc
    ((1 / (2 * Real.pi)) * r ^ (2 * N + 1) *
      saddleNegativeMellinMajorantCoefficient ε ℓ N *
        saddleNegativeFrequencyMass ε) /
          saddleOriginValue ε ℓ =
      saddleNegativeRelativeCoefficient ε *
        (r ^ (2 * N + 1) *
          Real.exp
            ((ℓ - saddleTaylorContour N) *
              Real.log Real.pi / 2) *
          Real.exp
            (ℓ * realHyperbolicShellPhase ε
              (saddleNegativeContourOrdinate ℓ N)) /
          (Real.exp ((ℓ / 2) * Real.log Real.pi) *
            Real.exp (ℓ * realHyperbolicShellPhase ε 1))) /
          Real.Gamma ((N : ℝ) + 3 / 2) := by
        rw [horigin]
        unfold saddleNegativeMellinMajorantCoefficient
          saddleNegativeRelativeCoefficient
        field_simp [Real.pi_pos.ne', hb, hΓ,
          (Real.exp_pos ((ℓ / 2) * Real.log Real.pi)).ne',
          (Real.exp_pos
            (ℓ * realHyperbolicShellPhase ε 1)).ne']; ring
    _ = saddleNegativeRelativeCoefficient ε *
        (Real.sqrt (saddleSmallRadiusVariable ε r) *
          saddleSmallRadiusVariable ε r ^ N *
            Real.exp (saddleNegativeContourPhaseError ε ℓ N)) /
          Real.Gamma ((N : ℝ) + 3 / 2) := by
        rw [hphase]
    _ = saddleNegativeRelativeCoefficient ε *
        Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N /
          Real.Gamma ((N : ℝ) + 3 / 2) *
            Real.exp (saddleNegativeContourPhaseError ε ℓ N) := by
        ring

theorem plusSaddleTaylorRemainder_negativeContour_relative_bound
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (N : ℕ)
    (hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    {r : ℝ} (hr : 0 < r) :
    ‖plusSaddleTaylorRemainder ε ℓ N r /
      (saddleOriginValue ε ℓ : ℂ)‖ ≤
      saddleNegativeRelativeCoefficient ε *
        Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N /
          Real.Gamma ((N : ℝ) + 3 / 2) *
            Real.exp (saddleNegativeContourPhaseError ε ℓ N) := by
  have hO := saddleOriginValue_pos hε ℓ
  have hraw := plusSaddleTaylorRemainder_negativeContour_bound
    hε hεsmall hℓ N hN horder hmargin hr
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hO]
  calc
    ‖plusSaddleTaylorRemainder ε ℓ N r‖ /
        saddleOriginValue ε ℓ ≤
      ((1 / (2 * Real.pi)) * r ^ (2 * N + 1) *
        saddleNegativeMellinMajorantCoefficient ε ℓ N *
          saddleNegativeFrequencyMass ε) /
            saddleOriginValue ε ℓ := by
        exact (div_le_div_iff_of_pos_right hO).mpr hraw
    _ = saddleNegativeRelativeCoefficient ε *
        Real.sqrt (saddleSmallRadiusVariable ε r) *
        saddleSmallRadiusVariable ε r ^ N /
          Real.Gamma ((N : ℝ) + 3 / 2) *
            Real.exp (saddleNegativeContourPhaseError ε ℓ N) :=
      saddleNegativeContour_normalizedMajorant_eq hε ℓ N hr.le

theorem exists_saddleNegativeContourPhaseError_bound
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
        ∀ N : ℕ,
          2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ →
            |saddleNegativeContourPhaseError ε ℓ N| ≤
              K * (2 * (N : ℝ) + 1) ^ 2 / ℓ := by
  obtain ⟨K, hK, hTaylor⟩ :=
    exists_realHyperbolicShellPhase_quadratic_remainder
      hε horder
  refine ⟨K, hK, ?_⟩
  intro ℓ hℓ N hN
  let κ : ℝ := saddleNegativeContourOrdinate ℓ N
  have hκlow : 1 ≤ κ :=
    one_le_saddleNegativeContourOrdinate hℓ N
  have hκhigh : κ ≤ 2 :=
    saddleNegativeContourOrdinate_le_two hℓ N hN
  have hκmem : κ ∈ Icc (1 : ℝ) 2 :=
    ⟨hκlow, hκhigh⟩
  have ht := hTaylor κ hκmem
  have hscale :
      ℓ * (κ - 1) = 2 * (N : ℝ) + 1 := by
    try dsimp [κ, saddleNegativeContourOrdinate]
    field_simp [hℓ.ne']; ring
  have hidentity :
      saddleNegativeContourPhaseError ε ℓ N =
        ℓ *
          (realHyperbolicShellPhase ε κ -
            realHyperbolicShellPhase ε 1 -
              (κ - 1) * saddleShellDerivativeOne ε) := by
    unfold saddleNegativeContourPhaseError
    push_cast
    change
      ℓ * (realHyperbolicShellPhase ε κ -
        realHyperbolicShellPhase ε 1) -
          (2 * (N : ℝ) + 1) * saddleShellDerivativeOne ε = _
    rw [← hscale]
    ring
  rw [hidentity, abs_mul, abs_of_pos hℓ]
  calc
    ℓ *
      |realHyperbolicShellPhase ε κ -
        realHyperbolicShellPhase ε 1 -
          (κ - 1) * saddleShellDerivativeOne ε| ≤
      ℓ * (K * (κ - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left ht hℓ.le
    _ = K * (2 * (N : ℝ) + 1) ^ 2 / ℓ := by
      rw [← hscale]
      field_simp [hℓ.ne']

theorem eventually_plusSaddleTaylorRemainder_relative_lt_half_on_star
    {ε : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a) :
    ∀ᶠ d : ℕ in atTop,
      ∀ r : ℝ, 0 < r → r ≤ saddleSmallRadiusStar ε d →
        let ℓ : ℝ := (d : ℝ) / 2
        let N : ℕ := saddleSmallResidueTruncation ℓ
        let y : ℝ := saddleSmallRadiusVariable ε r
        Real.exp y *
          ‖plusSaddleTaylorRemainder ε ℓ N r /
            (saddleOriginValue ε ℓ : ℂ)‖ < 1 / 2 := by
  obtain ⟨C, hC, hstar⟩ :=
    exists_eventually_y_star_le_log_eighth_add hε horder
  obtain ⟨K, hK, hphase⟩ :=
    exists_saddleNegativeContourPhaseError_bound hε horder
  let Kε : ℝ := saddleNegativeRelativeCoefficient ε
  have hKε : 0 ≤ Kε :=
    saddleNegativeRelativeCoefficient_nonneg hε
  have htail := eventually_saddleNegative_relativeGammaTail_lt_half
    hε C K Kε hC hK hKε
  have htaildim :=
    tendsto_saddleResidue_dimension_half.eventually htail
  have hdepth :=
    tendsto_saddleResidue_dimension_half.eventually
      eventually_saddleSmallResidueTruncation_succ_double_le
  filter_upwards [hstar, htaildim, hdepth,
    eventually_gt_atTop (0 : ℕ)] with d hcut htaild hNd hd
  intro r hr hrstar
  try dsimp
  let ℓ : ℝ := (d : ℝ) / 2
  let N : ℕ := saddleSmallResidueTruncation ℓ
  let y : ℝ := saddleSmallRadiusVariable ε r
  have hℓ : 0 < ℓ := by
    try dsimp [ℓ]
    positivity
  have hy : 0 ≤ y := saddleSmallRadiusVariable_nonneg ε r
  have hyupper : y ≤ Real.log ℓ / 8 + C := by
    exact hcut r hr.le hrstar
  have hN : 2 * (((N + 1 : ℕ) : ℝ)) ≤ ℓ := hNd
  have hrelative :=
    plusSaddleTaylorRemainder_negativeContour_relative_bound
      hε hεsmall hℓ N hN horder hmargin hr
  have herr := hphase ℓ hℓ N hN
  have herror :
      saddleNegativeContourPhaseError ε ℓ N ≤
        K * (2 * (N : ℝ) + 1) ^ 2 / ℓ := by
    exact (le_abs_self _).trans herr
  have htarget := htaild y hy hyupper
  change
    Real.exp y *
      ‖plusSaddleTaylorRemainder ε ℓ N r /
        (saddleOriginValue ε ℓ : ℂ)‖ < 1 / 2
  calc
    Real.exp y *
      ‖plusSaddleTaylorRemainder ε ℓ N r /
        (saddleOriginValue ε ℓ : ℂ)‖ ≤
      Real.exp y *
        (Kε * Real.sqrt y * y ^ N /
          Real.Gamma ((N : ℝ) + 3 / 2) *
            Real.exp (saddleNegativeContourPhaseError ε ℓ N)) := by
      gcongr
    _ ≤ Real.exp y *
        (Kε * Real.sqrt y * y ^ N /
          Real.Gamma ((N : ℝ) + 3 / 2) *
            Real.exp
              (K * (2 * (N : ℝ) + 1) ^ 2 / ℓ)) := by
      gcongr
    _ < 1 / 2 := htarget

theorem eventually_plusSaddleProfile_re_pos_on_star_fixed
    {ε : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a) :
    ∀ᶠ d : ℕ in atTop,
      ∀ r : ℝ, 0 ≤ r → r ≤ saddleSmallRadiusStar ε d →
        0 < (plusSaddleProfile ε ((d : ℝ) / 2) r).re := by
  have hfinite :=
    eventually_plusSaddleSmallRadius_relativeFiniteResidue_lt_half_on_star
      hε horder
  have hremainder :=
    eventually_plusSaddleTaylorRemainder_relative_lt_half_on_star
      hε hεsmall horder hmargin
  filter_upwards [hfinite, hremainder,
    eventually_gt_atTop (0 : ℕ)] with d hfinite_d hrem_d hd
  intro r hr hrstar
  by_cases hzero : r = 0
  · subst r
    simpa [plusSaddleProfile] using!
      (saddleOriginValue_pos hε ((d : ℝ) / 2))
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
    have hℓ : 0 < (d : ℝ) / 2 := by positivity
    exact plusSaddleProfile_re_pos_of_relative_residue_bounds
      hε hℓ horder hrpos
      (saddleSmallResidueTruncation ((d : ℝ) / 2))
      (by simpa using! hfinite_d r hr hrstar)
      (by simpa using! hrem_d r hrpos hrstar)

theorem eventually_plusSaddleProfile_re_pos_on_star :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ r : ℝ, 0 ≤ r → r ≤ saddleSmallRadiusStar ε d →
          0 < (plusSaddleProfile ε ((d : ℝ) / 2) r).re := by
  have hsmall :=
    (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [self_mem_nhdsWithin, hsmall,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_upper_shortMargin_positive]
    with ε hε hεsmall horder hmargin
  change 0 < ε at hε
  apply eventually_plusSaddleProfile_re_pos_on_star_fixed
    hε (le_of_lt hεsmall) horder
  intro a ha
  have h := hmargin a ha
  linarith

end

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace Topology

theorem saddleRealCpow_hasDerivAt_zero
    {z : ℂ} (hz : 1 < z.re) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ z)
      (0 : ℂ) (0 : ℝ) := by
  have hz0 : z ≠ 0 := by
    intro heq
    subst z
    norm_num at hz
  have hsub : 0 < (z - 1).re := by
    simpa using! sub_pos.mpr hz
  have hsub0 : z - 1 ≠ 0 := by
    intro heq
    have := congrArg Complex.re heq
    simpa using! (ne_of_gt hsub) this
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have htend :
      Tendsto (fun t : ℝ => (t : ℂ) ^ (z - 1))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hcontinuous :=
      Complex.continuousAt_ofReal_cpow_const
        (0 : ℝ) (z - 1) (Or.inl hsub)
    simpa [Complex.zero_cpow hsub0] using!
      hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
  apply htend.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by
    simpa using! ht
  have htc : (t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ht0
  simp [hz0, Complex.real_smul, Complex.cpow_sub z 1 htc,
    div_eq_mul_inv, mul_comm]

theorem saddleRealCpow_hasDerivAt
    {z : ℂ} (hz : 1 < z.re) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ z)
      (z * (x : ℂ) ^ (z - 1)) x := by
  have hz0 : z ≠ 0 := by
    intro heq
    subst z
    norm_num at hz
  by_cases hx : x = 0
  · subst x
    have hsub : z - 1 ≠ 0 := by
      intro heq
      have hre := congrArg Complex.re heq
      norm_num at hre
      linarith
    simpa [Complex.zero_cpow hsub] using!
      saddleRealCpow_hasDerivAt_zero hz
  · exact hasDerivAt_ofReal_cpow_const hx hz0

def saddlePositiveCpow (z : ℂ) (x : ℝ) : ℂ :=
  ((max x 0 : ℝ) : ℂ) ^ z

theorem saddlePositiveCpow_continuous
    {z : ℂ} (hz : 0 < z.re) :
    Continuous (saddlePositiveCpow z) := by
  unfold saddlePositiveCpow
  exact (Complex.continuous_ofReal_cpow_const hz).comp
    (continuous_id.max continuous_const)

theorem saddlePositiveCpow_hasDerivAt_zero
    {z : ℂ} (hz : 1 < z.re) :
    HasDerivAt (saddlePositiveCpow z)
      (0 : ℂ) (0 : ℝ) := by
  have hz0 : z ≠ 0 := by
    intro heq
    subst z
    norm_num at hz
  have hsub : 0 < (z - 1).re := by
    change 0 < z.re - 1
    linarith
  have hsub0 : z - 1 ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    norm_num at hre
    linarith
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have htend :
      Tendsto (saddlePositiveCpow (z - 1))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hcontinuous :=
      (saddlePositiveCpow_continuous hsub).continuousAt
        (x := (0 : ℝ))
    simpa [saddlePositiveCpow,
      Complex.zero_cpow hsub0] using!
        hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
  apply htend.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by
    simpa using! ht
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hmax : max t 0 = 0 := max_eq_right hneg.le
    simp [saddlePositiveCpow, hmax,
      Complex.zero_cpow hz0, Complex.zero_cpow hsub0]
  · have hmax : max t 0 = t := max_eq_left hpos.le
    have htc : (t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ht0
    simp [saddlePositiveCpow, hmax, hz0,
      Complex.real_smul, Complex.cpow_sub z 1 htc,
      div_eq_mul_inv, mul_comm]

theorem saddlePositiveCpow_hasDerivAt
    {z : ℂ} (hz : 1 < z.re) (x : ℝ) :
    HasDerivAt (saddlePositiveCpow z)
      (z * saddlePositiveCpow (z - 1) x) x := by
  have hz0 : z ≠ 0 := by
    intro heq
    subst z
    norm_num at hz
  have hsub0 : z - 1 ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    norm_num at hre
    linarith
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · have hevent :
        saddlePositiveCpow z =ᶠ[𝓝 x]
          (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      change y < 0 at hy
      simp [saddlePositiveCpow, max_eq_right hy.le,
        Complex.zero_cpow hz0]
    have hvalue : saddlePositiveCpow (z - 1) x = 0 := by
      simp [saddlePositiveCpow, max_eq_right hneg.le,
        Complex.zero_cpow hsub0]
    simpa [hvalue] using!
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        hevent
  · subst x
    simp [saddlePositiveCpow, Complex.zero_cpow hsub0,
      saddlePositiveCpow_hasDerivAt_zero hz]
  · have hevent :
        saddlePositiveCpow z =ᶠ[𝓝 x]
          (fun y : ℝ => (y : ℂ) ^ z) := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      change 0 < y at hy
      simp [saddlePositiveCpow, max_eq_left hy.le]
    have hvalue :
        saddlePositiveCpow (z - 1) x =
          (x : ℂ) ^ (z - 1) := by
      simp [saddlePositiveCpow, max_eq_left hpos.le]
    rw [hvalue]
    exact (saddleRealCpow_hasDerivAt hz x).congr_of_eventuallyEq
      hevent

def saddleContourExponent (a t : ℝ) : ℂ :=
  -(((a : ℂ) + (t : ℂ) * Complex.I) / 2)

@[simp] theorem saddleContourExponent_re (a t : ℝ) :
    (saddleContourExponent a t).re = -a / 2 := by
  simp [saddleContourExponent, Complex.mul_re]
  ring

def saddleContourExponentPolynomial (a : ℝ) : Polynomial ℂ :=
  Polynomial.C (-(a : ℂ) / 2) -
    Polynomial.C (Complex.I / 2) * Polynomial.X

theorem saddleContourExponentPolynomial_eval (a t : ℝ) :
    (saddleContourExponentPolynomial a).eval (t : ℂ) =
      saddleContourExponent a t := by
  simp [saddleContourExponentPolynomial,
    saddleContourExponent]
  ring

def saddleContourFallingPolynomial (a : ℝ) (j : ℕ) :
    Polynomial ℂ :=
  ∏ i ∈ Finset.range j,
    (saddleContourExponentPolynomial a -
      Polynomial.C (i : ℂ))

theorem saddleContourFallingPolynomial_eval_succ
    (a t : ℝ) (j : ℕ) :
    (saddleContourFallingPolynomial a (j + 1)).eval
        (t : ℂ) =
      (saddleContourFallingPolynomial a j).eval
          (t : ℂ) *
        (saddleContourExponent a t - (j : ℂ)) := by
  simp [saddleContourFallingPolynomial,
    Finset.prod_range_succ,
    saddleContourExponentPolynomial_eval]

theorem saddlePolynomialWeightedData_integrable
    {D : ℝ → ℂ}
    (hD : ∀ j : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ j * D t))
    (P : Polynomial ℂ) :
    Integrable (fun t : ℝ =>
      P.eval (t : ℂ) * D t) := by
  have hsum :
      Integrable (fun t : ℝ =>
        ∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * ((t : ℂ) ^ j * D t)) := by
    apply integrable_finsetSum
    intro j _
    exact (hD j).const_mul (P.coeff j)
  exact hsum.congr
    (Filter.Eventually.of_forall (fun t : ℝ => by
      change
        (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * ((t : ℂ) ^ j * D t)) =
            P.eval (t : ℂ) * D t
      rw [Polynomial.eval_eq_sum_range]
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring))

def saddlePositiveContourMoment
    (a : ℝ) (j : ℕ) (D : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ,
    saddlePositiveCpow
        (saddleContourExponent a t - (j : ℂ)) u *
      ((saddleContourFallingPolynomial a j).eval
        (t : ℂ) * D t)

@[simp] theorem saddleContourExponent_sub_nat_re
    (a t : ℝ) (j : ℕ) :
    (saddleContourExponent a t - (j : ℂ)).re =
      -a / 2 - (j : ℝ) := by
  simp [saddleContourExponent_re]

theorem saddlePositiveCpow_norm_le_one
    {z : ℂ} (hz : 0 < z.re)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖saddlePositiveCpow z u‖ ≤ 1 := by
  have hbase : 0 ≤ max u 0 := le_max_right _ _
  have hbaseone : max u 0 ≤ 1 :=
    max_le hu.2.le (by norm_num)
  unfold saddlePositiveCpow
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg
    hbase (ne_of_gt hz)]
  exact Real.rpow_le_one hbase hbaseone hz.le

theorem saddlePositiveContourPower_frequency_continuous
    {a : ℝ} (j : ℕ)
    (ha : (j : ℝ) < -a / 2) (u : ℝ) :
    Continuous (fun t : ℝ =>
      saddlePositiveCpow
        (saddleContourExponent a t - (j : ℂ)) u) := by
  have hfrequency :
      Continuous (fun t : ℝ =>
        saddleContourExponent a t - (j : ℂ)) := by
    unfold saddleContourExponent
    fun_prop
  unfold saddlePositiveCpow
  apply hfrequency.const_cpow
  right
  intro t
  apply ne_of_apply_ne Complex.re
  have hpositive :
      0 < (saddleContourExponent a t - (j : ℂ)).re := by
    rw [saddleContourExponent_sub_nat_re]
    linarith
  simpa using! hpositive.ne'

theorem saddlePositiveContourMoment_hasDerivAt
    {D : ℝ → ℂ}
    (hD : ∀ k : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ k * D t))
    {a : ℝ} (j : ℕ)
    (ha : (j : ℝ) + 1 < -a / 2)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (saddlePositiveContourMoment a j D)
      (saddlePositiveContourMoment a (j + 1) D u) u := by
  let W : ℕ → ℝ → ℂ :=
    fun k t =>
      (saddleContourFallingPolynomial a k).eval
          (t : ℂ) * D t
  have hW (k : ℕ) : Integrable (W k) := by
    try dsimp [W]
    exact saddlePolynomialWeightedData_integrable hD
      (saddleContourFallingPolynomial a k)
  have hjpos : (j : ℝ) < -a / 2 := by
    linarith
  have hsuccpos : ((j + 1 : ℕ) : ℝ) < -a / 2 := by
    push_cast
    linarith
  have hkernel (k : ℕ) (hk : (k : ℝ) < -a / 2)
      (v : ℝ) :
      AEStronglyMeasurable
        (fun t : ℝ =>
          saddlePositiveCpow
              (saddleContourExponent a t - (k : ℂ)) v *
            W k t) :=
    (saddlePositiveContourPower_frequency_continuous
      k hk v).aestronglyMeasurable.mul
        (hW k).aestronglyMeasurable
  have hpoint (v : ℝ)
      (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
      Integrable
        (fun t : ℝ =>
          saddlePositiveCpow
              (saddleContourExponent a t - (j : ℂ)) v *
            W j t) := by
    apply (hW j).norm.mono'
      (hkernel j hjpos v)
    filter_upwards [] with t
    rw [norm_mul]
    calc
      ‖saddlePositiveCpow
            (saddleContourExponent a t - (j : ℂ)) v‖ *
          ‖W j t‖ ≤ 1 * ‖W j t‖ := by
        gcongr
        apply saddlePositiveCpow_norm_le_one
        · rw [saddleContourExponent_sub_nat_re]
          linarith
        · exact hv
      _ = ‖W j t‖ := one_mul _
  have hdiff (t v : ℝ)
      (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
      HasDerivAt
        (fun x : ℝ =>
          saddlePositiveCpow
              (saddleContourExponent a t - (j : ℂ)) x *
            W j t)
        (saddlePositiveCpow
            (saddleContourExponent a t - ((j + 1 : ℕ) : ℂ)) v *
          W (j + 1) t) v := by
    have hreal :
        1 < (saddleContourExponent a t - (j : ℂ)).re := by
      rw [saddleContourExponent_sub_nat_re]
      linarith
    have hderiv :=
      (saddlePositiveCpow_hasDerivAt hreal v).mul_const
        (W j t)
    have harg :
        saddleContourExponent a t - ((j + 1 : ℕ) : ℂ) =
          saddleContourExponent a t - (j : ℂ) - 1 := by
      push_cast
      ring
    have hfall :
        W (j + 1) t =
          W j t * (saddleContourExponent a t - (j : ℂ)) := by
      try dsimp [W]
      rw [saddleContourFallingPolynomial_eval_succ]
      ring
    rw [harg, hfall]
    convert! hderiv using 1
    all_goals ring
  have hresult :=
    _root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume)
      (F := fun (v : ℝ) (t : ℝ) =>
        saddlePositiveCpow
            (saddleContourExponent a t - (j : ℂ)) v *
          W j t)
      (F' := fun (v : ℝ) (t : ℝ) =>
        saddlePositiveCpow
            (saddleContourExponent a t - ((j + 1 : ℕ) : ℂ)) v *
          W (j + 1) t)
      (bound := fun t : ℝ => ‖W (j + 1) t‖)
      (isOpen_Ioo.mem_nhds hu)
      (Filter.Eventually.of_forall
        (fun v => hkernel j hjpos v))
      (hpoint u hu)
      (hkernel (j + 1) hsuccpos u)
      (Filter.Eventually.of_forall (fun t => by
        intro v hv
        rw [norm_mul]
        calc
          ‖saddlePositiveCpow
                (saddleContourExponent a t -
                  ((j + 1 : ℕ) : ℂ)) v‖ *
              ‖W (j + 1) t‖ ≤
            1 * ‖W (j + 1) t‖ := by
              gcongr
              apply saddlePositiveCpow_norm_le_one
              · rw [saddleContourExponent_sub_nat_re]
                exact sub_pos.mpr hsuccpos
              · exact hv
          _ = ‖W (j + 1) t‖ := one_mul _))
      ((hW (j + 1)).norm)
      (Filter.Eventually.of_forall (fun t => by
        intro v hv
        exact hdiff t v hv))
  change
    HasDerivAt
      (fun v : ℝ =>
        ∫ t : ℝ,
          saddlePositiveCpow
              (saddleContourExponent a t - (j : ℂ)) v *
            W j t)
      (∫ t : ℝ,
        saddlePositiveCpow
            (saddleContourExponent a t - ((j + 1 : ℕ) : ℂ)) u *
          W (j + 1) t) u
  exact hresult.2

theorem saddlePositiveContourMoment_contDiffOn
    {D : ℝ → ℂ}
    (hD : ∀ k : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ k * D t))
    {a : ℝ} (n j : ℕ)
    (ha : (n : ℝ) + (j : ℝ) + 1 < -a / 2) :
    ContDiffOn ℝ n
      (saddlePositiveContourMoment a j D)
      (Set.Ioo (-1 : ℝ) 1) := by
  induction n generalizing j with
  | zero =>
      change ContDiffOn ℝ 0
        (saddlePositiveContourMoment a j D)
        (Set.Ioo (-1 : ℝ) 1)
      rw [contDiffOn_zero]
      intro u hu
      have hj : (j : ℝ) + 1 < -a / 2 := by
        simpa using! ha
      exact
        (saddlePositiveContourMoment_hasDerivAt
          hD j hj hu).continuousAt.continuousWithinAt
  | succ n ih =>
      have hj : (j : ℝ) + 1 < -a / 2 := by
        push_cast at ha
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hnext :
          (n : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 < -a / 2 := by
        push_cast at ha ⊢
        linarith
      rw [show (↑(n + 1) : WithTop ℕ∞) =
          (↑n : WithTop ℕ∞) + 1 by simp,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        exact
          (saddlePositiveContourMoment_hasDerivAt
            hD j hj hu).differentiableAt.differentiableWithinAt
      · simp
      · exact (ih (j + 1) hnext).congr
          (fun u hu =>
            (saddlePositiveContourMoment_hasDerivAt
              hD j hj hu).deriv)

theorem saddleMellinInversePower_eq_squaredPositiveCpow
    {r : ℝ} (hr : 0 < r) (z : ℂ) :
    saddleMellinInversePower r z =
      saddlePositiveCpow (-z / 2) (r ^ 2) := by
  unfold saddleMellinInversePower
  calc
    (r : ℂ) ^ (-z) =
      (r : ℂ) ^ (((2 : ℝ) : ℂ) * (-z / 2)) := by
        congr 1
        push_cast
        ring
    _ = (((r ^ (2 : ℝ) : ℝ) : ℂ)) ^ (-z / 2) :=
      Complex.cpow_mul_ofReal_nonneg hr.le 2 (-z / 2)
    _ = saddlePositiveCpow (-z / 2) (r ^ 2) := by
      simp [saddlePositiveCpow,
        max_eq_left (sq_nonneg r)]

@[simp] theorem saddlePositiveContourMoment_zero
    {a : ℝ} (j : ℕ)
    (ha : (j : ℝ) < -a / 2) (D : ℝ → ℂ) :
    saddlePositiveContourMoment a j D 0 = 0 := by
  unfold saddlePositiveContourMoment
  have hzero :
      (fun t : ℝ =>
        saddlePositiveCpow
            (saddleContourExponent a t - (j : ℂ)) 0 *
          ((saddleContourFallingPolynomial a j).eval
              (t : ℂ) * D t)) =
        fun _ : ℝ => (0 : ℂ) := by
    funext t
    have hexp :
        saddleContourExponent a t - (j : ℂ) ≠ 0 := by
      apply ne_of_apply_ne Complex.re
      have hpositive :
          0 < (saddleContourExponent a t - (j : ℂ)).re := by
        rw [saddleContourExponent_sub_nat_re]
        linarith
      simpa using! hpositive.ne'
    simp [saddlePositiveCpow, Complex.zero_cpow hexp]
  rw [hzero, integral_zero]

def plusSaddleSquaredRemainder
    (ε ℓ : ℝ) (N : ℕ) (u : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    saddlePositiveContourMoment (saddleTaylorContour N) 0
      (fun t : ℝ =>
        plusSaddleMellinData ε ℓ
          ((saddleTaylorContour N : ℂ) +
            (t : ℂ) * Complex.I)) u

def minusSaddleSquaredRemainder
    (ε ℓ : ℝ) (N : ℕ) (u : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    saddlePositiveContourMoment (saddleTaylorContour N) 0
      (fun t : ℝ =>
        minusSaddleMellinData ε ℓ
          ((saddleTaylorContour N : ℂ) +
            (t : ℂ) * Complex.I)) u

theorem plusSaddleTaylorRemainder_eq_squared
    (ε ℓ : ℝ) (N : ℕ)
    {r : ℝ} (hr : 0 < r) :
    plusSaddleTaylorRemainder ε ℓ N r =
      plusSaddleSquaredRemainder ε ℓ N (r ^ 2) := by
  unfold plusSaddleTaylorRemainder
    plusSaddleSquaredRemainder
    saddlePositiveContourMoment
  apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  rw [saddleMellinInversePower_eq_squaredPositiveCpow
    hr ((saddleTaylorContour N : ℂ) +
      (t : ℂ) * Complex.I)]
  have hq :
      -((saddleTaylorContour N : ℂ) +
          (t : ℂ) * Complex.I) / 2 =
        saddleContourExponent (saddleTaylorContour N) t := by
    unfold saddleContourExponent
    ring
  rw [hq]
  simp [saddleContourFallingPolynomial]

theorem minusSaddleTaylorRemainder_eq_squared
    (ε ℓ : ℝ) (N : ℕ)
    {r : ℝ} (hr : 0 < r) :
    minusSaddleTaylorRemainder ε ℓ N r =
      minusSaddleSquaredRemainder ε ℓ N (r ^ 2) := by
  unfold minusSaddleTaylorRemainder
    minusSaddleSquaredRemainder
    saddlePositiveContourMoment
  apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  rw [saddleMellinInversePower_eq_squaredPositiveCpow
    hr ((saddleTaylorContour N : ℂ) +
      (t : ℂ) * Complex.I)]
  have hq :
      -((saddleTaylorContour N : ℂ) +
          (t : ℂ) * Complex.I) / 2 =
        saddleContourExponent (saddleTaylorContour N) t := by
    unfold saddleContourExponent
    ring
  rw [hq]
  simp [saddleContourFallingPolynomial]

theorem plusSaddleSquaredRemainder_contDiffOn
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (n N : ℕ)
    (hshift : (n : ℝ) + 1 <
      -(saddleTaylorContour N) / 2) :
    ContDiffOn ℝ n
      (plusSaddleSquaredRemainder ε ℓ N)
      (Set.Ioo (-1 : ℝ) 1) := by
  have hmoment :
      ∀ k : ℕ,
        Integrable (fun t : ℝ =>
          (t : ℂ) ^ k *
            plusSaddleMellinData ε ℓ
              ((saddleTaylorContour N : ℂ) +
                (t : ℂ) * Complex.I)) := by
    intro k
    exact plusSaddleMellinData_shiftedLine_moment_integrable
      hε hℓ horder
      (fun j : ℕ => saddleTaylorContour_ne_pole N j) k
  have hsmooth :=
    saddlePositiveContourMoment_contDiffOn hmoment
      n 0 (by simpa using! hshift)
  exact (contDiff_const.contDiffOn.mul hsmooth)

theorem minusSaddleSquaredRemainder_contDiffOn
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (n N : ℕ)
    (hshift : (n : ℝ) + 1 <
      -(saddleTaylorContour N) / 2) :
    ContDiffOn ℝ n
      (minusSaddleSquaredRemainder ε ℓ N)
      (Set.Ioo (-1 : ℝ) 1) := by
  have hmoment :
      ∀ k : ℕ,
        Integrable (fun t : ℝ =>
          (t : ℂ) ^ k *
            minusSaddleMellinData ε ℓ
              ((saddleTaylorContour N : ℂ) +
                (t : ℂ) * Complex.I)) := by
    intro k
    exact minusSaddleMellinData_shiftedLine_moment_integrable
      hε hℓ horder
      (fun j : ℕ => saddleTaylorContour_ne_pole N j) k
  have hsmooth :=
    saddlePositiveContourMoment_contDiffOn hmoment
      n 0 (by simpa using! hshift)
  exact (contDiff_const.contDiffOn.mul hsmooth)

def saddleSquaredResiduePolynomial
    (c : ℕ → ℂ) (N : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1),
    c j * ((u : ℂ) ^ j)

theorem saddleTaylorContour_negativeHalf_pos (N : ℕ) :
    0 < -(saddleTaylorContour N) / 2 := by
  simp only [saddleTaylorContour, neg_neg]
  positivity

@[simp] theorem saddleSquaredResiduePolynomial_zero
    (c : ℕ → ℂ) (N : ℕ) :
    saddleSquaredResiduePolynomial c N 0 = c 0 := by
  classical
  unfold saddleSquaredResiduePolynomial
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

theorem saddleSquaredResiduePolynomial_contDiff
    (c : ℕ → ℂ) (N n : ℕ) :
    ContDiff ℝ n (saddleSquaredResiduePolynomial c N) := by
  unfold saddleSquaredResiduePolynomial
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul
    (Complex.ofRealCLM.contDiff.pow j)

@[simp] theorem plusSaddleSquaredRemainder_zero
    (ε ℓ : ℝ) (N : ℕ) :
    plusSaddleSquaredRemainder ε ℓ N 0 = 0 := by
  unfold plusSaddleSquaredRemainder
  rw [saddlePositiveContourMoment_zero 0
    (by simpa using! saddleTaylorContour_negativeHalf_pos N)]
  simp

@[simp] theorem minusSaddleSquaredRemainder_zero
    (ε ℓ : ℝ) (N : ℕ) :
    minusSaddleSquaredRemainder ε ℓ N 0 = 0 := by
  unfold minusSaddleSquaredRemainder
  rw [saddlePositiveContourMoment_zero 0
    (by simpa using! saddleTaylorContour_negativeHalf_pos N)]
  simp

theorem plusSaddleProfile_eq_squaredTaylor
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    plusSaddleProfile ε ℓ r =
      saddleSquaredResiduePolynomial
        (plusSaddlePoleResidue ε ℓ) N (r ^ 2) +
      plusSaddleSquaredRemainder ε ℓ N (r ^ 2) := by
  rcases hr.eq_or_lt with hzero | hpositive
  · subst r
    simp [plusSaddleProfile,
      plusSaddlePoleResidue_zero hℓ]
  · rw [plusSaddleProfile_eq_residue_sum_add_remainder
      hε hℓ horder hpositive N,
      plusSaddleTaylorRemainder_eq_squared
        ε ℓ N hpositive]
    congr 1
    unfold saddleSquaredResiduePolynomial
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    push_cast
    rw [← pow_mul]

theorem minusSaddleProfile_eq_squaredTaylor
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    minusSaddleProfile ε ℓ r =
      saddleSquaredResiduePolynomial
        (minusSaddlePoleResidue ε ℓ) N (r ^ 2) +
      minusSaddleSquaredRemainder ε ℓ N (r ^ 2) := by
  rcases hr.eq_or_lt with hzero | hpositive
  · subst r
    simp [minusSaddleProfile,
      minusSaddlePoleResidue_zero hℓ]
  · rw [minusSaddleProfile_eq_residue_sum_add_remainder
      hε hℓ horder hpositive N,
      minusSaddleTaylorRemainder_eq_squared
        ε ℓ N hpositive]
    congr 1
    unfold saddleSquaredResiduePolynomial
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    push_cast
    rw [← pow_mul]

theorem saddleTaylorContour_smoothShift (n : ℕ) :
    (n : ℝ) + 1 <
      -(saddleTaylorContour (n + 2)) / 2 := by
  simp only [saddleTaylorContour, neg_neg]
  push_cast
  linarith

theorem plusSaddleFunction_contDiff_nat
    {ε : ℝ} (hε : 0 < ε)
    {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (n : ℕ) :
    ContDiff ℝ n (plusSaddleFunction ε d) := by
  have hdimension : 0 < (d : ℝ) / 2 :=
    div_pos (by exact_mod_cast hd) (by norm_num)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    let N : ℕ := n + 2
    have hshift :
        (n : ℝ) + 1 <
          -(saddleTaylorContour N) / 2 := by
      exact saddleTaylorContour_smoothShift n
    have hremScalar :
        ContDiffAt ℝ n
          (plusSaddleSquaredRemainder
            ε ((d : ℝ) / 2) N)
          (‖(0 : Euclidean d)‖ ^ 2) := by
      simpa using!
        (plusSaddleSquaredRemainder_contDiffOn
          hε hdimension horder n N hshift).contDiffAt
            (isOpen_Ioo.mem_nhds
              (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by
                constructor <;> norm_num))
    have hrem :
        ContDiffAt ℝ n
          (fun y : Euclidean d =>
            plusSaddleSquaredRemainder
              ε ((d : ℝ) / 2) N (‖y‖ ^ 2))
          (0 : Euclidean d) :=
      hremScalar.fun_comp
        (f := fun y : Euclidean d => ‖y‖ ^ 2)
        (0 : Euclidean d)
        (contDiff_norm_sq ℝ).contDiffAt
    have hpoly :
        ContDiffAt ℝ n
          (fun y : Euclidean d =>
            saddleSquaredResiduePolynomial
              (plusSaddlePoleResidue
                ε ((d : ℝ) / 2)) N (‖y‖ ^ 2))
          (0 : Euclidean d) :=
      (saddleSquaredResiduePolynomial_contDiff
        (plusSaddlePoleResidue ε ((d : ℝ) / 2))
          N n).contDiffAt.fun_comp
            (f := fun y : Euclidean d => ‖y‖ ^ 2)
            (0 : Euclidean d)
            (contDiff_norm_sq ℝ).contDiffAt
    refine (hpoly.add hrem).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y : Euclidean d => ?_))
    exact plusSaddleProfile_eq_squaredTaylor
      hε hdimension horder N (norm_nonneg y)
  · exact
      ((plusSaddleFunction_contDiffOn hε hd horder).contDiffAt
          ((isOpen_compl_singleton
            (x := (0 : Euclidean d))).mem_nhds
              (by simpa using! hx))).of_le
                (mod_cast le_top)

theorem minusSaddleFunction_contDiff_nat
    {ε : ℝ} (hε : 0 < ε)
    {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (n : ℕ) :
    ContDiff ℝ n (minusSaddleFunction ε d) := by
  have hdimension : 0 < (d : ℝ) / 2 :=
    div_pos (by exact_mod_cast hd) (by norm_num)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    let N : ℕ := n + 2
    have hshift :
        (n : ℝ) + 1 <
          -(saddleTaylorContour N) / 2 := by
      exact saddleTaylorContour_smoothShift n
    have hremScalar :
        ContDiffAt ℝ n
          (minusSaddleSquaredRemainder
            ε ((d : ℝ) / 2) N)
          (‖(0 : Euclidean d)‖ ^ 2) := by
      simpa using!
        (minusSaddleSquaredRemainder_contDiffOn
          hε hdimension horder n N hshift).contDiffAt
            (isOpen_Ioo.mem_nhds
              (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by
                constructor <;> norm_num))
    have hrem :
        ContDiffAt ℝ n
          (fun y : Euclidean d =>
            minusSaddleSquaredRemainder
              ε ((d : ℝ) / 2) N (‖y‖ ^ 2))
          (0 : Euclidean d) :=
      hremScalar.fun_comp
        (f := fun y : Euclidean d => ‖y‖ ^ 2)
        (0 : Euclidean d)
        (contDiff_norm_sq ℝ).contDiffAt
    have hpoly :
        ContDiffAt ℝ n
          (fun y : Euclidean d =>
            saddleSquaredResiduePolynomial
              (minusSaddlePoleResidue
                ε ((d : ℝ) / 2)) N (‖y‖ ^ 2))
          (0 : Euclidean d) :=
      (saddleSquaredResiduePolynomial_contDiff
        (minusSaddlePoleResidue ε ((d : ℝ) / 2))
          N n).contDiffAt.fun_comp
            (f := fun y : Euclidean d => ‖y‖ ^ 2)
            (0 : Euclidean d)
            (contDiff_norm_sq ℝ).contDiffAt
    refine (hpoly.add hrem).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y : Euclidean d => ?_))
    exact minusSaddleProfile_eq_squaredTaylor
      hε hdimension horder N (norm_nonneg y)
  · exact
      ((minusSaddleFunction_contDiffOn hε hd horder).contDiffAt
          ((isOpen_compl_singleton
            (x := (0 : Euclidean d))).mem_nhds
              (by simpa using! hx))).of_le
                (mod_cast le_top)

theorem plusSaddleFunction_contDiff
    {ε : ℝ} (hε : 0 < ε)
    {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiff ℝ ∞ (plusSaddleFunction ε d) := by
  exact contDiff_infty.mpr
    (fun n => plusSaddleFunction_contDiff_nat
      hε hd horder n)

theorem minusSaddleFunction_contDiff
    {ε : ℝ} (hε : 0 < ε)
    {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiff ℝ ∞ (minusSaddleFunction ε d) := by
  exact contDiff_infty.mpr
    (fun n => minusSaddleFunction_contDiff_nat
      hε hd horder n)

#print axioms minusSaddleFunction_contDiff

end

end CohnElkies

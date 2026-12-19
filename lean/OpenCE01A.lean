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
import OpenCE00
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.RemovableSingularity

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace Topology

def shellOscillation (B T : ℝ) : ℝ :=
  ∫ a in B..B + 1, (1 - Real.cos (a * T))

theorem shellOscillation_eq_sinc (B T : ℝ) :
    shellOscillation B T =
      1 - Real.sinc (T / 2) * Real.cos ((B + 1 / 2) * T) := by
  unfold shellOscillation
  by_cases hT : T = 0
  · simp [hT]
  · have hhalf : T / 2 ≠ 0 := by exact div_ne_zero hT (by norm_num)
    have hderiv (a : ℝ) :
        HasDerivAt (fun y : ℝ => y - Real.sin (y * T) / T)
          (1 - Real.cos (a * T)) a := by
      convert! (hasDerivAt_id a).sub
        (((Real.hasDerivAt_sin (a * T)).comp a
          ((hasDerivAt_id a).mul_const T)).div_const T) using 1
      field_simp
    have hint : IntervalIntegrable
        (fun a : ℝ => 1 - Real.cos (a * T)) volume B (B + 1) := by
      have hc : Continuous (fun a : ℝ => 1 - Real.cos (a * T)) := by
        fun_prop
      exact hc.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun a _ => hderiv a) hint, Real.sinc_of_ne_zero hhalf]
    have hsin :
        Real.sin ((B + 1) * T) - Real.sin (B * T) =
          2 * Real.sin (T / 2) * Real.cos ((B + 1 / 2) * T) := by
      rw [Real.sin_sub_sin]
      rw [show ((B + 1) * T - B*T)/2 = T/2 by ring,
        show ((B + 1)*T+B*T)/2 = (B+1/2)*T by ring]
    field_simp
    ring_nf at hsin ⊢
    linarith

theorem cos_le_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96 : ℝ) := by
  have hbound := Real.cos_bound (show |x| ≤ 1 by simpa [abs_of_nonneg hx0] using! hx1)
  rw [abs_of_nonneg hx0] at hbound
  linarith [(le_abs_self (Real.cos x - (1 - x ^ 2 / 2)))]

theorem sin_le_quintic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 96 := by
  have hpoly : Continuous
      (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 * (5 / 96 : ℝ)) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hx0
    (Real.continuous_cos.intervalIntegrable 0 x)
    (hpoly.intervalIntegrable 0 x)
    (fun t ht => cos_le_quartic ht.1 (ht.2.trans hx1))
  simp only [integral_cos, Real.sin_zero, sub_zero] at hmono
  have hderiv (t : ℝ) :
      HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 96)
        (1 - t ^ 2 / 2 + t ^ 4 * (5 / 96 : ℝ)) t := by
    convert! ((hasDerivAt_id t).sub
      (((hasDerivAt_id t).pow 3).div_const 6)).add
      (((hasDerivAt_id t).pow 5).div_const 96) using 1; simp [id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hpoly.intervalIntegrable 0 x)] at hmono
  norm_num at hmono
  exact hmono

theorem sin_le_linear_sub_cubic {x : ℝ}
    (hx0 : 0 ≤ x) (hxhalf : x ≤ (1 / 2 : ℝ)) :
    Real.sin x ≤ x - (4 / 25 : ℝ) * x ^ 3 := by
  have hx1 : x ≤ (1 : ℝ) := by linarith
  have hsin := sin_le_quintic hx0 hx1
  have hsq : x ^ 2 ≤ (1 / 4 : ℝ) := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxhalf)]
  have hcub : 0 ≤ x ^ 3 := pow_nonneg hx0 _
  have hfifth : x ^ 5 ≤ x ^ 3 / 4 := by
    have hprod := mul_nonneg hcub (sub_nonneg.mpr hsq)
    nlinarith [show x ^ 5 = x ^ 3 * x ^ 2 by ring]
  nlinarith

theorem sinc_abs (x : ℝ) : Real.sinc |x| = Real.sinc x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.sinc_neg]

theorem sinc_quadratic_gap_nonneg {x : ℝ}
    (hx0 : 0 ≤ x) (hxhalf : x ≤ (1 / 2 : ℝ)) :
    (4 / 25 : ℝ) * x ^ 2 ≤ 1 - |Real.sinc x| := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · norm_num
  have hxpi : x ≤ Real.pi := by
    linarith [Real.pi_gt_three]
  have hsin0 : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hxpos.le hxpi
  rw [Real.sinc_of_ne_zero hxpos.ne',
    abs_of_nonneg (div_nonneg hsin0 hxpos.le)]
  have hsin := sin_le_linear_sub_cubic hxpos.le hxhalf
  have hfrac : Real.sin x / x ≤ 1 - (4 / 25 : ℝ) * x ^ 2 := by
    apply (div_le_iff₀ hxpos).2
    nlinarith
  linarith

theorem abs_sinc_le_twentyfour_twentyfive {x : ℝ}
    (hx : (1 / 2 : ℝ) ≤ x) :
    |Real.sinc x| ≤ (24 / 25 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hhalf : Real.sin (1 / 2 : ℝ) ≤ (12 / 25 : ℝ) := by
    have h := sin_le_quintic (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  by_cases hxpi : x ≤ Real.pi
  · have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi hxpos.le hxpi
    rw [Real.sinc_of_ne_zero hxpos.ne',
      abs_of_nonneg (div_nonneg hsin0 hxpos.le)]
    have hend :
        Real.sin (1 / 2 : ℝ) / (1 / 2 : ℝ) ≤ (24 / 25 : ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).2
      nlinarith
    rcases hx.eq_or_lt with heq | hlt
    · subst x
      exact hend
    · have hslope := strictConcaveOn_sin_Icc.secant_strict_mono
        (a := (0 : ℝ)) (x := (1 / 2 : ℝ)) (y := x)
        ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        ⟨hxpos.le, hxpi⟩
        (by norm_num) hxpos.ne' hlt
      simp only [Real.sin_zero, sub_zero] at hslope
      exact hslope.le.trans hend
  · have hbig : Real.pi ≤ x := le_of_not_ge hxpi
    rw [Real.sinc_of_ne_zero hxpos.ne', abs_div,
      abs_of_nonneg hxpos.le]
    apply (div_le_iff₀ hxpos).2
    have hsin := Real.abs_sin_le_one x
    nlinarith [Real.pi_gt_three]

theorem sinc_explicit (T : ℝ) :
    (1 / 25 : ℝ) * min (T ^ 2) 1 ≤
      1 - |Real.sinc (T / 2)| := by
  have hsinc : Real.sinc (T / 2) = Real.sinc (|T| / 2) := by
    rw [← sinc_abs (T / 2)]
    simp [abs_div]
  by_cases hsmall : |T| ≤ 1
  · have hxhalf : |T| / 2 ≤ (1 / 2 : ℝ) := by linarith
    have hgap := sinc_quadratic_gap_nonneg
      (x := |T| / 2) (by positivity) hxhalf
    have hsq : T ^ 2 ≤ (1 : ℝ) := by
      have habsq : |T| ^ 2 ≤ (1 : ℝ) := by
        nlinarith [mul_nonneg (abs_nonneg T) (sub_nonneg.mpr hsmall)]
      simpa only [sq_abs] using! habsq
    have hscaled :
        (4 / 25 : ℝ) * (|T| / 2) ^ 2 =
          (1 / 25 : ℝ) * T ^ 2 := by
      rw [div_pow, sq_abs]
      ring
    rw [min_eq_left hsq, hsinc]
    rwa [← hscaled]
  · have hlarge : 1 ≤ |T| := le_of_not_ge hsmall
    have hsq : (1 : ℝ) ≤ T ^ 2 := by
      have habsq : (1 : ℝ) ≤ |T| ^ 2 := by
        nlinarith [sq_nonneg (|T| - 1)]
      simpa only [sq_abs] using! habsq
    have hgap := abs_sinc_le_twentyfour_twentyfive
      (x := |T| / 2) (by linarith)
    rw [min_eq_right hsq, hsinc]
    linarith

theorem shellOscillation_lower_bound (B T : ℝ) :
    (1 / 25 : ℝ) * min (T ^ 2) 1 ≤ shellOscillation B T := by
  rw [shellOscillation_eq_sinc]
  have hcos := Real.abs_cos_le_one ((B + 1 / 2) * T)
  have hprod :
      Real.sinc (T / 2) * Real.cos ((B + 1 / 2) * T) ≤
        |Real.sinc (T / 2)| := by
    calc
      _ ≤ |Real.sinc (T / 2) * Real.cos ((B + 1 / 2) * T)| :=
        le_abs_self _
      _ = |Real.sinc (T / 2)| * |Real.cos ((B + 1 / 2) * T)| :=
        abs_mul _ _
      _ ≤ |Real.sinc (T / 2)| := by
        nlinarith [abs_nonneg (Real.sinc (T / 2))]
  linarith [sinc_explicit T]

theorem cosh_ratio_lower {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Real.exp (δ * a) / 2 ≤
      Real.cosh ((1 + δ) * a) / Real.cosh a := by
  apply (le_div_iff₀ (Real.cosh_pos a)).2
  rw [show (1 + δ) * a = a + δ * a by ring, Real.cosh_add]
  have hq : Real.exp (δ * a) / 2 ≤ Real.cosh (δ * a) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(δ * a))]
  calc
    Real.exp (δ * a) / 2 * Real.cosh a =
        Real.cosh a * (Real.exp (δ * a) / 2) := by ring
    _ ≤ Real.cosh a * Real.cosh (δ * a) := by
      exact mul_le_mul_of_nonneg_left hq (Real.cosh_pos a).le
    _ ≤ Real.cosh a * Real.cosh (δ * a) +
          Real.sinh a * Real.sinh (δ * a) := by
      apply le_add_of_nonneg_right
      exact mul_nonneg (Real.sinh_nonneg_iff.mpr ha)
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hδ ha))

theorem cosh_ratio_upper {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Real.cosh ((1 + δ) * a) / Real.cosh a ≤ Real.exp (δ * a) := by
  apply (div_le_iff₀ (Real.cosh_pos a)).2
  rw [show (1 + δ) * a = a + δ * a by ring, Real.cosh_add]
  have hs : Real.sinh a ≤ Real.cosh a :=
    (Real.sinh_lt_cosh (x := a)).le
  have hq : 0 ≤ Real.sinh (δ * a) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hδ ha)
  calc
    Real.cosh a * Real.cosh (δ * a) +
        Real.sinh a * Real.sinh (δ * a)
      ≤ Real.cosh a * Real.cosh (δ * a) +
          Real.cosh a * Real.sinh (δ * a) := by gcongr
    _ = Real.cosh a *
          (Real.cosh (δ * a) + Real.sinh (δ * a)) := by ring
    _ = Real.exp (δ * a) * Real.cosh a := by
      rw [Real.cosh_eq (δ * a), Real.sinh_eq (δ * a)]
      ring

def positiveShellDensity (ε a : ℝ) : ℝ :=
  shellWeight ε / Real.cosh a

def positiveShellDamping (ε ℓ δ T : ℝ) : ℝ :=
  ℓ * ∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * Real.cosh ((1 + δ) * a) *
      (1 - Real.cos (a * T))

theorem positiveShellDamping_lower_bound {ε ℓ δ T : ℝ}
    (hε : 0 < ε) (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) :
    ℓ / 50 * shellWeight ε *
        Real.exp (δ * shellLocation ε) * min (T ^ 2) 1 ≤
      positiveShellDamping ε ℓ δ T := by
  let B : ℝ := shellLocation ε
  let C : ℝ := shellWeight ε * Real.exp (δ * B) / 2
  have hB : 0 ≤ B := by
    try dsimp [B, shellLocation]
    positivity
  have hQ : 0 < shellWeight ε := shellWeight_pos ε
  have hC : 0 ≤ C := by
    try dsimp [C]
    positivity
  have hden : Continuous (fun a : ℝ => positiveShellDensity ε a) := by
    unfold positiveShellDensity
    exact continuous_const.div Real.continuous_cosh
      (fun a => (Real.cosh_pos a).ne')
  have hosc : Continuous (fun a : ℝ => 1 - Real.cos (a * T)) := by
    fun_prop
  have hleft : Continuous
      (fun a : ℝ => C * (1 - Real.cos (a * T))) :=
    continuous_const.mul hosc
  have hcosh : Continuous (fun a : ℝ => Real.cosh ((1 + δ) * a)) := by
    fun_prop
  have hright : Continuous
      (fun a : ℝ => positiveShellDensity ε a *
        Real.cosh ((1 + δ) * a) * (1 - Real.cos (a * T))) :=
    (hden.mul hcosh).mul hosc
  have hpoint : ∀ a ∈ Set.Icc B (B + 1),
      C * (1 - Real.cos (a * T)) ≤
        positiveShellDensity ε a * Real.cosh ((1 + δ) * a) *
          (1 - Real.cos (a * T)) := by
    intro a ha
    have ha0 : 0 ≤ a := hB.trans ha.1
    have he := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ha.1 hδ)
    have hratio := cosh_ratio_lower ha0 hδ
    have hbase :
        C ≤ positiveShellDensity ε a * Real.cosh ((1 + δ) * a) := by
      try dsimp [C, positiveShellDensity]
      calc
        shellWeight ε * Real.exp (δ * B) / 2
          ≤ shellWeight ε * Real.exp (δ * a) / 2 := by gcongr
        _ ≤ shellWeight ε *
            (Real.cosh ((1 + δ) * a) / Real.cosh a) := by
          calc
            shellWeight ε * Real.exp (δ * a) / 2 =
              shellWeight ε * (Real.exp (δ * a) / 2) := by ring
            _ ≤ shellWeight ε *
              (Real.cosh ((1 + δ) * a) / Real.cosh a) := by
                exact mul_le_mul_of_nonneg_left hratio hQ.le
        _ = shellWeight ε / Real.cosh a *
              Real.cosh ((1 + δ) * a) := by ring
    exact mul_le_mul_of_nonneg_right hbase
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hmono := intervalIntegral.integral_mono_on
    (μ := volume) (show B ≤ B + 1 by linarith)
    (hleft.intervalIntegrable _ _)
    (hright.intervalIntegrable _ _) hpoint
  have hleftIntegral :
      (∫ a in B..B + 1, C * (1 - Real.cos (a * T))) =
        C * shellOscillation B T := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [hleftIntegral] at hmono
  change ℓ / 50 * shellWeight ε * Real.exp (δ * B) *
      min (T ^ 2) 1 ≤
    ℓ * ∫ a in B..B + 1,
      positiveShellDensity ε a * Real.cosh ((1 + δ) * a) *
        (1 - Real.cos (a * T))
  calc
    ℓ / 50 * shellWeight ε * Real.exp (δ * B) * min (T ^ 2) 1 =
      ℓ * (C * ((1 / 25 : ℝ) * min (T ^ 2) 1)) := by
        try dsimp [C]
        ring
    _ ≤ ℓ * (C * shellOscillation B T) := by
      gcongr
      exact shellOscillation_lower_bound B T
    _ ≤ ℓ * ∫ a in B..B + 1,
        positiveShellDensity ε a * Real.cosh ((1 + δ) * a) *
          (1 - Real.cos (a * T)) := by
      gcongr

def positiveShellRadiusContribution (ε : ℝ) : ℝ :=
  ∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * a *
      Real.sinh ((1 + ε / 4) * a)

theorem positiveShellRadiusContribution_bounds {ε : ℝ} (hε : 0 < ε) :
    0 ≤ positiveShellRadiusContribution ε ∧
      positiveShellRadiusContribution ε ≤
        (shellLocation ε + 1) * shellWeight ε *
          Real.exp ((ε / 4) * (shellLocation ε + 1)) := by
  let B : ℝ := shellLocation ε
  let δ : ℝ := ε / 4
  let K : ℝ := (B + 1) * shellWeight ε * Real.exp (δ * (B + 1))
  have hB : 0 ≤ B := by
    try dsimp [B, shellLocation]
    positivity
  have hδ : 0 ≤ δ := by
    try dsimp [δ]
    positivity
  have hQ : 0 < shellWeight ε := shellWeight_pos ε
  have hden : Continuous (fun a : ℝ => positiveShellDensity ε a) := by
    unfold positiveShellDensity
    exact continuous_const.div Real.continuous_cosh
      (fun a => (Real.cosh_pos a).ne')
  have hright : Continuous
      (fun a : ℝ => positiveShellDensity ε a * a *
        Real.sinh ((1 + δ) * a)) := by
    have hsinh : Continuous (fun a : ℝ => Real.sinh ((1 + δ) * a)) := by
      fun_prop
    exact (hden.mul continuous_id).mul hsinh
  have hnonneg : ∀ a ∈ Set.Icc B (B + 1),
      0 ≤ positiveShellDensity ε a * a *
        Real.sinh ((1 + δ) * a) := by
    intro a ha
    have ha0 : 0 ≤ a := hB.trans ha.1
    have hden0 : 0 ≤ positiveShellDensity ε a := by
      unfold positiveShellDensity
      exact (div_pos hQ (Real.cosh_pos a)).le
    exact mul_nonneg (mul_nonneg hden0 ha0)
      (Real.sinh_nonneg_iff.mpr
        (mul_nonneg (by linarith : 0 ≤ 1 + δ) ha0))
  have hpoint : ∀ a ∈ Set.Icc B (B + 1),
      positiveShellDensity ε a * a * Real.sinh ((1 + δ) * a) ≤ K := by
    intro a ha
    have ha0 : 0 ≤ a := hB.trans ha.1
    have hden0 : 0 ≤ positiveShellDensity ε a := by
      unfold positiveShellDensity
      exact (div_pos hQ (Real.cosh_pos a)).le
    have hratio := cosh_ratio_upper ha0 hδ
    have he := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ha.2 hδ)
    calc
      positiveShellDensity ε a * a * Real.sinh ((1 + δ) * a)
        ≤ positiveShellDensity ε a * a *
          Real.cosh ((1 + δ) * a) := by
            gcongr
            exact (Real.sinh_lt_cosh (x := (1 + δ) * a)).le
      _ = shellWeight ε * a *
          (Real.cosh ((1 + δ) * a) / Real.cosh a) := by
            unfold positiveShellDensity
            ring
      _ ≤ shellWeight ε * (B + 1) *
          Real.exp (δ * (B + 1)) := by
            gcongr
            · exact ha.2
            · exact hratio.trans he
      _ = K := by
            try dsimp [K]
            ring
  constructor
  · change 0 ≤ ∫ a in B..B + 1,
        positiveShellDensity ε a * a * Real.sinh ((1 + δ) * a)
    exact intervalIntegral.integral_nonneg (by linarith) hnonneg
  · change (∫ a in B..B + 1,
        positiveShellDensity ε a * a * Real.sinh ((1 + δ) * a)) ≤ K
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (show B ≤ B + 1 by linarith)
      (hright.intervalIntegrable _ _)
      ((continuous_const : Continuous (fun _ : ℝ => K)).intervalIntegrable _ _)
      hpoint
    simpa using! hmono

def shortShellDensity (ε a : ℝ) : ℝ :=
  -(shortMargin ε a * Real.exp (-2 * a) /
    (2 * a ^ 2 * Real.cosh a))

def mellinShellPhase (ε : ℝ) (z : ℂ) : ℂ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    (shortShellDensity ε a : ℂ) *
      (Complex.cos ((a : ℂ) * z) - 1)) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    (positiveShellDensity ε a : ℂ) *
      (Complex.cos ((a : ℂ) * z) - 1))

theorem mellinShellPhase_neg (ε : ℝ) (z : ℂ) :
    mellinShellPhase ε (-z) = mellinShellPhase ε z := by
  unfold mellinShellPhase
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    intro a _
    simp
  · apply intervalIntegral.integral_congr
    intro a _
    simp

def realOscillatoryShellPhase (ε t : ℝ) : ℝ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    shortShellDensity ε a * (Real.cos (a * t) - 1)) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * (Real.cos (a * t) - 1))

def realHyperbolicShellPhase (ε u : ℝ) : ℝ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    shortShellDensity ε a * (Real.cosh (a * u) - 1)) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * (Real.cosh (a * u) - 1))

theorem mellinShellPhase_ofReal (ε t : ℝ) :
    mellinShellPhase ε (t : ℂ) =
      (realOscillatoryShellPhase ε t : ℂ) := by
  unfold mellinShellPhase realOscillatoryShellPhase
  push_cast
  congr 1
  · calc
      (∫ a in shortCutoff ε..shortEndpoint ε,
        (shortShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * (t : ℂ)) - 1)) =
          ∫ a in shortCutoff ε..shortEndpoint ε,
            (↑(shortShellDensity ε a *
              (Real.cos (a * t) - 1)) : ℂ) := by
              apply intervalIntegral.integral_congr
              intro a _
              try dsimp
              rw [show (a : ℂ) * (t : ℂ) =
                ((a * t : ℝ) : ℂ) by
                  push_cast
                  rfl,
                ← Complex.ofReal_cos]
              push_cast
              rfl
      _ = (↑(∫ a in shortCutoff ε..shortEndpoint ε,
            shortShellDensity ε a * (Real.cos (a * t) - 1)) : ℂ) :=
          intervalIntegral.integral_ofReal
  · calc
      (∫ a in shellLocation ε..shellLocation ε + 1,
        (positiveShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * (t : ℂ)) - 1)) =
          ∫ a in shellLocation ε..shellLocation ε + 1,
            (↑(positiveShellDensity ε a *
              (Real.cos (a * t) - 1)) : ℂ) := by
              apply intervalIntegral.integral_congr
              intro a _
              try dsimp
              rw [show (a : ℂ) * (t : ℂ) =
                ((a * t : ℝ) : ℂ) by
                  push_cast
                  rfl,
                ← Complex.ofReal_cos]
              push_cast
              rfl
      _ = (↑(∫ a in shellLocation ε..shellLocation ε + 1,
            positiveShellDensity ε a * (Real.cos (a * t) - 1)) : ℂ) :=
          intervalIntegral.integral_ofReal

theorem mellinShellPhase_imaginary (ε u : ℝ) :
    mellinShellPhase ε (Complex.I * (u : ℂ)) =
      (realHyperbolicShellPhase ε u : ℂ) := by
  unfold mellinShellPhase realHyperbolicShellPhase
  push_cast
  congr 1
  · calc
      (∫ a in shortCutoff ε..shortEndpoint ε,
        (shortShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * (Complex.I * (u : ℂ))) - 1)) =
          ∫ a in shortCutoff ε..shortEndpoint ε,
            (↑(shortShellDensity ε a *
              (Real.cosh (a * u) - 1)) : ℂ) := by
              apply intervalIntegral.integral_congr
              intro a _
              try dsimp
              rw [show (a : ℂ) * (Complex.I * (u : ℂ)) =
                ((a * u : ℝ) : ℂ) * Complex.I by
                  push_cast
                  ring,
                Complex.cos_mul_I, ← Complex.ofReal_cosh]
              push_cast
              rfl
      _ = (↑(∫ a in shortCutoff ε..shortEndpoint ε,
            shortShellDensity ε a * (Real.cosh (a * u) - 1)) : ℂ) :=
          intervalIntegral.integral_ofReal
  · calc
      (∫ a in shellLocation ε..shellLocation ε + 1,
        (positiveShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * (Complex.I * (u : ℂ))) - 1)) =
          ∫ a in shellLocation ε..shellLocation ε + 1,
            (↑(positiveShellDensity ε a *
              (Real.cosh (a * u) - 1)) : ℂ) := by
              apply intervalIntegral.integral_congr
              intro a _
              try dsimp
              rw [show (a : ℂ) * (Complex.I * (u : ℂ)) =
                ((a * u : ℝ) : ℂ) * Complex.I by
                  push_cast
                  ring,
                Complex.cos_mul_I, ← Complex.ofReal_cosh]
              push_cast
              rfl
      _ = (↑(∫ a in shellLocation ε..shellLocation ε + 1,
            positiveShellDensity ε a * (Real.cosh (a * u) - 1)) : ℂ) :=
          intervalIntegral.integral_ofReal

theorem realHyperbolicShellPhase_neg (ε u : ℝ) :
    realHyperbolicShellPhase ε (-u) =
      realHyperbolicShellPhase ε u := by
  unfold realHyperbolicShellPhase
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    intro a _
    change
      shortShellDensity ε a * (Real.cosh (a * (-u)) - 1) =
        shortShellDensity ε a * (Real.cosh (a * u) - 1)
    rw [mul_neg, Real.cosh_neg]
  · apply intervalIntegral.integral_congr
    intro a _
    change
      positiveShellDensity ε a * (Real.cosh (a * (-u)) - 1) =
        positiveShellDensity ε a * (Real.cosh (a * u) - 1)
    rw [mul_neg, Real.cosh_neg]

theorem positiveShellDensity_continuous (ε : ℝ) :
    Continuous (positiveShellDensity ε) := by
  unfold positiveShellDensity
  exact continuous_const.div Real.continuous_cosh
    (fun a => (Real.cosh_pos a).ne')

theorem shortShellDensity_intervalIntegrable {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    IntervalIntegrable (shortShellDensity ε) volume
      (shortCutoff ε) (shortEndpoint ε) := by
  have hn : Continuous (fun a : ℝ =>
      shortMargin ε a * Real.exp (-2 * a)) := by
    unfold shortMargin
    fun_prop
  have hd : Continuous (fun a : ℝ =>
      2 * a ^ 2 * Real.cosh a) := by
    fun_prop
  apply ContinuousOn.intervalIntegrable_of_Icc horder
  unfold shortShellDensity
  apply (hn.continuousOn.div hd.continuousOn ?_).neg
  intro a ha
  have hcutoff : 0 < shortCutoff ε := by
    unfold shortCutoff
    positivity
  have ha0 : 0 < a := hcutoff.trans_le ha.1
  positivity

theorem shortShellOscillatoryIntegral_continuous {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (fun t : ℝ =>
      ∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * (Real.cos (a * t) - 1)) := by
  have hcutoff : 0 < shortCutoff ε := by
    unfold shortCutoff
    positivity
  let w : ℝ → ℝ := fun a =>
    shortShellDensity ε (max a (shortCutoff ε))
  have hmax (a : ℝ) : 0 < max a (shortCutoff ε) :=
    hcutoff.trans_le (le_max_right _ _)
  have hw : Continuous w := by
    have hn : Continuous (fun a : ℝ =>
        shortMargin ε (max a (shortCutoff ε)) *
          Real.exp (-2 * max a (shortCutoff ε))) := by
      unfold shortMargin
      fun_prop
    have hd : Continuous (fun a : ℝ =>
        2 * (max a (shortCutoff ε)) ^ 2 *
          Real.cosh (max a (shortCutoff ε))) := by
      fun_prop
    try dsimp [w]
    unfold shortShellDensity
    exact (hn.div hd (fun a => by positivity [hmax a])).neg
  let F : ℝ → ℝ → ℝ := fun t a =>
    w a * (Real.cos (a * t) - 1)
  have hF : Continuous (Function.uncurry F) := by
    try dsimp [F, Function.uncurry]
    exact (hw.comp continuous_snd).mul (by fun_prop)
  have hparam : Continuous (fun t : ℝ =>
      ∫ a in Set.Icc (shortCutoff ε) (shortEndpoint ε), F t a) :=
    continuous_parametric_integral_of_continuous
      (μ := volume) hF isCompact_Icc
  have hident (t : ℝ) :
      (∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * (Real.cos (a * t) - 1)) =
      (∫ a in Set.Icc (shortCutoff ε) (shortEndpoint ε), F t a) := by
    rw [intervalIntegral.integral_of_le horder,
      ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro a ha
    try dsimp [F, w]
    rw [max_eq_left ha.1]
  exact hparam.congr (fun t => (hident t).symm)

theorem positiveShellOscillatoryIntegral_continuous (ε : ℝ) :
    Continuous (fun t : ℝ =>
      ∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * (Real.cos (a * t) - 1)) := by
  let F : ℝ → ℝ → ℝ := fun t a =>
    positiveShellDensity ε a * (Real.cos (a * t) - 1)
  have hF : Continuous (Function.uncurry F) := by
    try dsimp [F, Function.uncurry]
    exact ((positiveShellDensity_continuous ε).comp continuous_snd).mul
      (by fun_prop)
  have hparam : Continuous (fun t : ℝ =>
      ∫ a in Set.Icc (shellLocation ε) (shellLocation ε + 1), F t a) :=
    continuous_parametric_integral_of_continuous
      (μ := volume) hF isCompact_Icc
  have horder : shellLocation ε ≤ shellLocation ε + 1 := by
    linarith
  have hident (t : ℝ) :
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * (Real.cos (a * t) - 1)) =
      (∫ a in Set.Icc (shellLocation ε) (shellLocation ε + 1),
        F t a) := by
    rw [intervalIntegral.integral_of_le horder,
      ← integral_Icc_eq_integral_Ioc]
  exact hparam.congr (fun t => (hident t).symm)

theorem realOscillatoryShellPhase_continuous {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (realOscillatoryShellPhase ε) := by
  unfold realOscillatoryShellPhase
  exact (shortShellOscillatoryIntegral_continuous hε horder).add
    (positiveShellOscillatoryIntegral_continuous ε)

theorem complexShellInterval_continuous
    (w : ℝ → ℝ) (hw : Continuous w)
    {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun z : ℂ =>
      ∫ x in a..b,
        (w x : ℂ) * (Complex.cos ((x : ℂ) * z) - 1)) := by
  let F : ℂ → ℝ → ℂ := fun z x =>
    (w x : ℂ) * (Complex.cos ((x : ℂ) * z) - 1)
  have hF : Continuous (Function.uncurry F) := by
    try dsimp [F, Function.uncurry]
    exact (Complex.continuous_ofReal.comp
      (hw.comp continuous_snd)).mul (by fun_prop)
  have hparam : Continuous
      (fun z : ℂ => ∫ x in Set.Icc a b, F z x) :=
    continuous_parametric_integral_of_continuous
      (μ := volume) hF isCompact_Icc
  have hident (z : ℂ) :
      (∫ x in a..b,
        (w x : ℂ) * (Complex.cos ((x : ℂ) * z) - 1)) =
        (∫ x in Set.Icc a b, F z x) := by
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  exact hparam.congr (fun z => (hident z).symm)

theorem complexShellInterval_differentiable
    (w : ℝ → ℝ) (hw : Continuous w)
    {a b : ℝ} (hab : a ≤ b) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ x in a..b,
        (w x : ℂ) * (Complex.cos ((x : ℂ) * z) - 1)) := by
  let F : ℂ → ℝ → ℂ := fun z x =>
    (w x : ℂ) * (Complex.cos ((x : ℂ) * z) - 1)
  let F' : ℂ → ℝ → ℂ := fun z x =>
    (w x : ℂ) * (-(Complex.sin ((x : ℂ) * z)) * (x : ℂ))
  have hF (z : ℂ) : Continuous (F z) := by
    try dsimp [F]
    exact (Complex.continuous_ofReal.comp hw).mul (by fun_prop)
  have hF' (z : ℂ) : Continuous (F' z) := by
    try dsimp [F']
    exact (Complex.continuous_ofReal.comp hw).mul (by fun_prop)
  have hF'joint : Continuous (Function.uncurry F') := by
    try dsimp [F', Function.uncurry]
    exact (Complex.continuous_ofReal.comp
      (hw.comp continuous_snd)).mul (by fun_prop)
  have hderiv (x : ℝ) (z : ℂ) :
      HasDerivAt (fun u : ℂ => F u x) (F' z x) z := by
    have hlinear : HasDerivAt
        (fun u : ℂ => (x : ℂ) * u) (x : ℂ) z := by
      simpa using! (hasDerivAt_id z).const_mul (x : ℂ)
    have hcos := (Complex.hasDerivAt_cos
      ((x : ℂ) * z)).comp z hlinear
    simpa [F, F', mul_assoc] using!
      (hcos.sub_const (1 : ℂ)).const_mul (w x : ℂ)
  have hrewrite :
      (fun z : ℂ =>
        ∫ x in a..b,
          (w x : ℂ) * (Complex.cos ((x : ℂ) * z) - 1)) =
        (fun z : ℂ => ∫ x in Set.Icc a b, F z x) := by
    funext z
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  rw [hrewrite]
  intro z₀
  have hcompact :
      IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.Icc a b) :=
    (isCompact_closedBall z₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ :=
    hcompact.bddAbove_image hF'joint.norm.continuousOn
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    intro z hz
    have hpair :
        (z, x) ∈ Metric.closedBall z₀ 1 ×ˢ Set.Icc a b :=
      ⟨Metric.ball_subset_closedBall hz, hx⟩
    exact hC ⟨(z,x),hpair,rfl⟩
  have hmeas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z)
        (volume.restrict (Set.Icc a b)) :=
    Eventually.of_forall (fun z => (hF z).aestronglyMeasurable)
  have hint : Integrable (F z₀)
      (volume.restrict (Set.Icc a b)) :=
    (hF z₀).integrableOn_Icc
  have hderivmeas : AEStronglyMeasurable (F' z₀)
      (volume.restrict (Set.Icc a b)) :=
    (hF' z₀).aestronglyMeasurable
  have hconstant : Integrable (fun _ : ℝ => C)
      (volume.restrict (Set.Icc a b)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hdifferentiable : ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun u : ℂ => F u x) (F' z x) z :=
    Eventually.of_forall (fun x z _ => hderiv x z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Icc a b))
    (s := Metric.ball z₀ 1) (bound := fun _ : ℝ => C)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    hmeas hint hderivmeas hbound hconstant
    hdifferentiable).2.differentiableAt

theorem mellinShellPhase_continuous {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (mellinShellPhase ε) := by
  have hcutoff : 0 < shortCutoff ε := by
    unfold shortCutoff
    positivity
  let w : ℝ → ℝ := fun a =>
    shortShellDensity ε (max a (shortCutoff ε))
  have hmax (a : ℝ) : 0 < max a (shortCutoff ε) :=
    hcutoff.trans_le (le_max_right _ _)
  have hw : Continuous w := by
    have hn : Continuous (fun a : ℝ =>
        shortMargin ε (max a (shortCutoff ε)) *
          Real.exp (-2 * max a (shortCutoff ε))) := by
      unfold shortMargin
      fun_prop
    have hd : Continuous (fun a : ℝ =>
        2 * (max a (shortCutoff ε)) ^ 2 *
          Real.cosh (max a (shortCutoff ε))) := by
      fun_prop
    try dsimp [w]
    unfold shortShellDensity
    exact (hn.div hd (fun a => by positivity [hmax a])).neg
  have hshort : Continuous (fun z : ℂ =>
      ∫ a in shortCutoff ε..shortEndpoint ε,
        (shortShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * z) - 1)) := by
    apply (complexShellInterval_continuous w hw horder).congr
    intro z
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le horder] at ha
    try dsimp [w]
    rw [max_eq_left ha.1]
  have hremote : shellLocation ε ≤ shellLocation ε + 1 := by
    linarith
  have hpositive : Continuous (fun z : ℂ =>
      ∫ a in shellLocation ε..shellLocation ε + 1,
        (positiveShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * z) - 1)) :=
    complexShellInterval_continuous (positiveShellDensity ε)
      (positiveShellDensity_continuous ε) hremote
  exact hshort.add hpositive

theorem mellinShellPhase_differentiable {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Differentiable ℂ (mellinShellPhase ε) := by
  have hcutoff : 0 < shortCutoff ε := by
    unfold shortCutoff
    positivity
  let w : ℝ → ℝ := fun a =>
    shortShellDensity ε (max a (shortCutoff ε))
  have hmax (a : ℝ) : 0 < max a (shortCutoff ε) :=
    hcutoff.trans_le (le_max_right _ _)
  have hw : Continuous w := by
    have hn : Continuous (fun a : ℝ =>
        shortMargin ε (max a (shortCutoff ε)) *
          Real.exp (-2 * max a (shortCutoff ε))) := by
      unfold shortMargin
      fun_prop
    have hd : Continuous (fun a : ℝ =>
        2 * (max a (shortCutoff ε)) ^ 2 *
          Real.cosh (max a (shortCutoff ε))) := by
      fun_prop
    try dsimp [w]
    unfold shortShellDensity
    exact (hn.div hd (fun a => by positivity [hmax a])).neg
  have hshort_eq :
      (fun z : ℂ =>
        ∫ a in shortCutoff ε..shortEndpoint ε,
          (shortShellDensity ε a : ℂ) *
            (Complex.cos ((a : ℂ) * z) - 1)) =
      (fun z : ℂ =>
        ∫ a in shortCutoff ε..shortEndpoint ε,
          (w a : ℂ) *
            (Complex.cos ((a : ℂ) * z) - 1)) := by
    funext z
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le horder] at ha
    try dsimp [w]
    rw [max_eq_left ha.1]
  have hshort : Differentiable ℂ (fun z : ℂ =>
      ∫ a in shortCutoff ε..shortEndpoint ε,
        (shortShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * z) - 1)) := by
    rw [hshort_eq]
    exact complexShellInterval_differentiable w hw horder
  have hremote : shellLocation ε ≤ shellLocation ε + 1 := by
    linarith
  have hpositive : Differentiable ℂ (fun z : ℂ =>
      ∫ a in shellLocation ε..shellLocation ε + 1,
        (positiveShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) * z) - 1)) :=
    complexShellInterval_differentiable
      (positiveShellDensity ε)
      (positiveShellDensity_continuous ε) hremote
  exact hshort.add hpositive

theorem mellinShellPhase_analyticOnNhd {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    AnalyticOnNhd ℂ (mellinShellPhase ε) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (mellinShellPhase_differentiable hε horder)

def saddleShellTotalVariation (ε : ℝ) : ℝ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    |shortShellDensity ε a|) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    |positiveShellDensity ε a|)

theorem abs_realOscillatoryShellPhase_le {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (t : ℝ) :
    |realOscillatoryShellPhase ε t| ≤
      2 * saddleShellTotalVariation ε := by
  have hcos (a : ℝ) : |Real.cos (a * t) - 1| ≤ 2 := by
    apply (abs_le).2
    constructor
    · linarith [Real.neg_one_le_cos (a * t)]
    · linarith [Real.cos_le_one (a * t)]
  have hosc : Continuous (fun a : ℝ => Real.cos (a * t) - 1) := by
    fun_prop
  have hs := shortShellDensity_intervalIntegrable hε horder
  have hp : IntervalIntegrable (positiveShellDensity ε) volume
      (shellLocation ε) (shellLocation ε + 1) :=
    (positiveShellDensity_continuous ε).intervalIntegrable
      (shellLocation ε) (shellLocation ε + 1)
  have hshort :
      |∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * (Real.cos (a * t) - 1)| ≤
          2 * ∫ a in shortCutoff ε..shortEndpoint ε,
            |shortShellDensity ε a| := by
    calc
      |∫ a in shortCutoff ε..shortEndpoint ε,
          shortShellDensity ε a * (Real.cos (a * t) - 1)|
        ≤ ∫ a in shortCutoff ε..shortEndpoint ε,
            |shortShellDensity ε a * (Real.cos (a * t) - 1)| :=
              intervalIntegral.abs_integral_le_integral_abs horder
      _ ≤ ∫ a in shortCutoff ε..shortEndpoint ε,
            2 * |shortShellDensity ε a| := by
              apply intervalIntegral.integral_mono_on horder
                (hs.mul_continuousOn hosc.continuousOn).abs
                (hs.abs.const_mul 2)
              intro a _
              rw [abs_mul]
              calc
                |shortShellDensity ε a| *
                    |Real.cos (a * t) - 1|
                  ≤ |shortShellDensity ε a| * 2 := by
                      gcongr
                      exact hcos a
                _ = 2 * |shortShellDensity ε a| := by ring
      _ = 2 * ∫ a in shortCutoff ε..shortEndpoint ε,
            |shortShellDensity ε a| := by
              rw [intervalIntegral.integral_const_mul]
  have hpositive :
      |∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * (Real.cos (a * t) - 1)| ≤
          2 * ∫ a in shellLocation ε..shellLocation ε + 1,
            |positiveShellDensity ε a| := by
    have hB : shellLocation ε ≤ shellLocation ε + 1 := by
      linarith
    calc
      |∫ a in shellLocation ε..shellLocation ε + 1,
          positiveShellDensity ε a * (Real.cos (a * t) - 1)|
        ≤ ∫ a in shellLocation ε..shellLocation ε + 1,
            |positiveShellDensity ε a * (Real.cos (a * t) - 1)| :=
              intervalIntegral.abs_integral_le_integral_abs hB
      _ ≤ ∫ a in shellLocation ε..shellLocation ε + 1,
            2 * |positiveShellDensity ε a| := by
              apply intervalIntegral.integral_mono_on hB
                (hp.mul_continuousOn hosc.continuousOn).abs
                (hp.abs.const_mul 2)
              intro a _
              rw [abs_mul]
              calc
                |positiveShellDensity ε a| *
                    |Real.cos (a * t) - 1|
                  ≤ |positiveShellDensity ε a| * 2 := by
                      gcongr
                      exact hcos a
                _ = 2 * |positiveShellDensity ε a| := by ring
      _ = 2 * ∫ a in shellLocation ε..shellLocation ε + 1,
            |positiveShellDensity ε a| := by
              rw [intervalIntegral.integral_const_mul]
  unfold realOscillatoryShellPhase saddleShellTotalVariation
  calc
    |(∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * (Real.cos (a * t) - 1)) +
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * (Real.cos (a * t) - 1))|
      ≤ |∫ a in shortCutoff ε..shortEndpoint ε,
          shortShellDensity ε a * (Real.cos (a * t) - 1)| +
        |∫ a in shellLocation ε..shellLocation ε + 1,
          positiveShellDensity ε a * (Real.cos (a * t) - 1)| :=
          abs_add_le _ _
    _ ≤ 2 * (∫ a in shortCutoff ε..shortEndpoint ε,
          |shortShellDensity ε a|) +
        2 * (∫ a in shellLocation ε..shellLocation ε + 1,
          |positiveShellDensity ε a|) :=
          add_le_add hshort hpositive
    _ = 2 * ((∫ a in shortCutoff ε..shortEndpoint ε,
          |shortShellDensity ε a|) +
        (∫ a in shellLocation ε..shellLocation ε + 1,
          |positiveShellDensity ε a|)) := by ring

theorem mellinShellPhase_real_conj (ε t : ℝ) :
    starRingEnd ℂ (mellinShellPhase ε (t : ℂ)) =
      mellinShellPhase ε (t : ℂ) := by
  rw [mellinShellPhase_ofReal]
  exact Complex.conj_ofReal _

def saddleEnvelope (ε ℓ t : ℝ) : ℂ :=
  Complex.exp
      (Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ) / 2) *
    Complex.Gamma (((ℓ : ℂ) - Complex.I * (t : ℂ)) / 2) *
    Complex.exp ((ℓ : ℂ) *
      mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ)))

def plusSaddleSpectrum (ε ℓ t : ℝ) : ℂ :=
  saddleEnvelope ε ℓ t *
    plusPolynomial ε ((t : ℂ) / (ℓ : ℂ))

def minusSaddleSpectrum (ε ℓ t : ℝ) : ℂ :=
  saddleEnvelope ε ℓ t *
    minusPolynomial ε ((t : ℂ) / (ℓ : ℂ))

theorem saddleVerticalGamma_continuous {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (fun t : ℝ =>
      Complex.Gamma (((ℓ : ℂ) - Complex.I * (t : ℂ)) / 2)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let z : ℂ := ((ℓ : ℂ) - Complex.I * (t : ℂ)) / 2
  have hz : 0 < z.re := by
    try dsimp [z]
    simpa using! half_pos hℓ
  have hpoles : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    norm_num at hre
    have hmnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have harg : ContinuousAt
      (fun u : ℝ => ((ℓ : ℂ) - Complex.I * (u : ℂ)) / 2) t := by
    fun_prop
  simpa [Function.comp_def] using!
    (Complex.continuousAt_Gamma z hpoles).comp_of_eq harg (by rfl)

theorem saddleShellPhase_continuous {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    Continuous (fun t : ℝ =>
      mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ))) := by
  have hreal : Continuous (fun t : ℝ =>
      realOscillatoryShellPhase ε (t / ℓ)) :=
    (realOscillatoryShellPhase_continuous hε horder).comp
      (by fun_prop)
  have hcomplex : Continuous (fun t : ℝ =>
      (realOscillatoryShellPhase ε (t / ℓ) : ℂ)) :=
    Complex.continuous_ofReal.comp hreal
  apply hcomplex.congr
  intro t
  rw [show (t : ℂ) / (ℓ : ℂ) = ((t / ℓ : ℝ) : ℂ) by
    push_cast
    rfl, mellinShellPhase_ofReal]

theorem saddleEnvelope_continuous {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (saddleEnvelope ε ℓ) := by
  have hunit : Continuous (fun t : ℝ =>
      Complex.exp
        (Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ) / 2)) := by
    fun_prop
  have hgamma := saddleVerticalGamma_continuous hℓ
  have hphase : Continuous (fun t : ℝ =>
      Complex.exp ((ℓ : ℂ) *
        mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ)))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (saddleShellPhase_continuous
        hε horder ℓ))
  exact (hunit.mul hgamma).mul hphase

theorem plusSaddleSpectrum_continuous {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (plusSaddleSpectrum ε ℓ) := by
  have hp : Continuous (fun t : ℝ =>
      plusPolynomial ε ((t : ℂ) / (ℓ : ℂ))) := by
    unfold plusPolynomial
    fun_prop
  exact (saddleEnvelope_continuous hε hℓ horder).mul hp

theorem minusSaddleSpectrum_continuous {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (minusSaddleSpectrum ε ℓ) := by
  have hp : Continuous (fun t : ℝ =>
      minusPolynomial ε ((t : ℂ) / (ℓ : ℂ))) := by
    unfold minusPolynomial
    fun_prop
  exact (saddleEnvelope_continuous hε hℓ horder).mul hp

def saddleOriginValue (ε ℓ : ℝ) : ℝ :=
  2 * Real.pi ^ (ℓ / 2) *
    Real.exp (ℓ * realHyperbolicShellPhase ε 1) * beta ε

theorem saddleOriginValue_pos {ε : ℝ} (hε : 0 < ε) (ℓ : ℝ) :
    0 < saddleOriginValue ε ℓ := by
  unfold saddleOriginValue
  positivity [beta_pos hε, Real.pi_pos]

def saddleMellinEnvelope (ε ℓ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp
      (((ℓ : ℂ) - z) * (Real.log Real.pi : ℂ) / 2) *
    Complex.Gamma (z / 2) *
    Complex.exp ((ℓ : ℂ) *
      mellinShellPhase ε
        (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)))

def plusSaddleMellinData (ε ℓ : ℝ) (z : ℂ) : ℂ :=
  saddleMellinEnvelope ε ℓ z *
    plusPolynomial ε
      (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ))

def minusSaddleMellinData (ε ℓ : ℝ) (z : ℂ) : ℂ :=
  saddleMellinEnvelope ε ℓ z *
    minusPolynomial ε
      (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ))

def saddleRegularMellinFactor (ε ℓ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp
      (((ℓ : ℂ) - z) * (Real.log Real.pi : ℂ) / 2) *
    Complex.exp ((ℓ : ℂ) *
      mellinShellPhase ε
        (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)))

def plusSaddleRegularMellinFactor (ε ℓ : ℝ) (z : ℂ) : ℂ :=
  saddleRegularMellinFactor ε ℓ z *
    plusPolynomial ε
      (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ))

def minusSaddleRegularMellinFactor (ε ℓ : ℝ) (z : ℂ) : ℂ :=
  saddleRegularMellinFactor ε ℓ z *
    minusPolynomial ε
      (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ))

theorem plusSaddleMellinData_eq_gamma_mul_regular
    (ε ℓ : ℝ) (z : ℂ) :
    plusSaddleMellinData ε ℓ z =
      Complex.Gamma (z / 2) *
        plusSaddleRegularMellinFactor ε ℓ z := by
  unfold plusSaddleMellinData saddleMellinEnvelope
    plusSaddleRegularMellinFactor saddleRegularMellinFactor
  ring

theorem minusSaddleMellinData_eq_gamma_mul_regular
    (ε ℓ : ℝ) (z : ℂ) :
    minusSaddleMellinData ε ℓ z =
      Complex.Gamma (z / 2) *
        minusSaddleRegularMellinFactor ε ℓ z := by
  unfold minusSaddleMellinData saddleMellinEnvelope
    minusSaddleRegularMellinFactor saddleRegularMellinFactor
  ring

theorem saddleRegularMellinFactor_continuous {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    Continuous (saddleRegularMellinFactor ε ℓ) := by
  have hpi : Continuous (fun z : ℂ =>
      Complex.exp
        (((ℓ : ℂ) - z) * (Real.log Real.pi : ℂ) / 2)) := by
    fun_prop
  have harg : Continuous (fun z : ℂ =>
      Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)) := by
    fun_prop
  have hphase : Continuous (fun z : ℂ =>
      Complex.exp ((ℓ : ℂ) *
        mellinShellPhase ε
          (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul
        ((mellinShellPhase_continuous hε horder).comp harg))
  exact hpi.mul hphase

theorem saddleRegularMellinFactor_differentiable {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    Differentiable ℂ (saddleRegularMellinFactor ε ℓ) := by
  have hpi : Differentiable ℂ (fun z : ℂ =>
      Complex.exp
        (((ℓ : ℂ) - z) * (Real.log Real.pi : ℂ) / 2)) := by
    fun_prop
  have harg : Differentiable ℂ (fun z : ℂ =>
      Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)) := by
    fun_prop
  have hphase : Differentiable ℂ (fun z : ℂ =>
      Complex.exp ((ℓ : ℂ) *
        mellinShellPhase ε
          (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)))) :=
    Complex.differentiable_exp.comp
      (((mellinShellPhase_differentiable hε horder).comp
        harg).const_mul (ℓ : ℂ))
  exact hpi.mul hphase

theorem plusSaddleRegularMellinFactor_differentiable {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    Differentiable ℂ (plusSaddleRegularMellinFactor ε ℓ) := by
  have hp : Differentiable ℂ (fun z : ℂ =>
      plusPolynomial ε
        (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ))) := by
    unfold plusPolynomial
    fun_prop
  exact (saddleRegularMellinFactor_differentiable
    hε horder ℓ).mul hp

theorem minusSaddleRegularMellinFactor_differentiable {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    Differentiable ℂ (minusSaddleRegularMellinFactor ε ℓ) := by
  have hp : Differentiable ℂ (fun z : ℂ =>
      minusPolynomial ε
        (Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ))) := by
    unfold minusPolynomial
    fun_prop
  exact (saddleRegularMellinFactor_differentiable
    hε horder ℓ).mul hp

theorem plusSaddleRegularMellinFactor_analyticOnNhd {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    AnalyticOnNhd ℂ (plusSaddleRegularMellinFactor ε ℓ) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (plusSaddleRegularMellinFactor_differentiable hε horder ℓ)

theorem minusSaddleRegularMellinFactor_analyticOnNhd {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    AnalyticOnNhd ℂ (minusSaddleRegularMellinFactor ε ℓ) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (minusSaddleRegularMellinFactor_differentiable hε horder ℓ)

#print axioms minusSaddleRegularMellinFactor_analyticOnNhd

end

end CohnElkies

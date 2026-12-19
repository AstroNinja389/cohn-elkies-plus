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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 7968–13638.
import OpenCE02B1
import Mathlib.Analysis.Calculus.Taylor

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology
set_option maxHeartbeats 1800000 in
theorem radial_fourier_mellin_antifourier_boundary {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0)
    (hanti : (𝓕 f : TestFunction d) = -f)
    (y : ℝ) (hy : y ≠ 0) :
    Complex.Gamma
        (((d : ℝ) / 2 : ℝ) + Complex.I * (y : ℂ) / 2) *
        mellin (radialProfile hd f) (-(Complex.I * (y : ℂ))) =
      -((Real.pi : ℂ) ^
          (((d : ℂ) / 2) + Complex.I * (y : ℂ)) *
        Complex.Gamma (-(Complex.I * (y : ℂ)) / 2) *
        mellin (radialProfile hd f)
          ((d : ℂ) + Complex.I * (y : ℂ))) := by
  let s : ℂ := -(Complex.I * (y : ℂ))
  have hhatZero :
      (𝓕 f : TestFunction d) (0 : Euclidean d) = 0 := by
    rw [hanti]
    simpa using! congrArg Neg.neg hzero
  have hs : 0 ≤ s.re := by
    try dsimp [s]
    norm_num
  have hsd : s.re ≤ (d : ℝ) := by
    try dsimp [s]
    norm_num
  have hnum : Complex.Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n hn
    have him := congrArg Complex.im hn
    try dsimp [s] at him
    norm_num at him
    apply hy
    linarith
  have hden : Complex.Gamma (((d : ℂ) - s) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    try dsimp [s]
    norm_num
    exact Nat.cast_pos.mpr hd
  have heq := radial_fourier_mellin_regularized_closed
    hd f hf hzero hhatZero s hs hsd
  have hprofile :
      mellin (radialProfile hd (𝓕 f : TestFunction d)) s =
        -(mellin (radialProfile hd f) s) := by
    rw [hanti]
    simp [radialProfile, mellin, integral_neg]
  rw [hprofile] at heq
  have hcross :
      Complex.Gamma (((d : ℂ) - s) / 2) *
          mellin (radialProfile hd f) s =
        -((Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
          Complex.Gamma (s / 2) *
          mellin (radialProfile hd f) ((d : ℂ) - s)) := by
    have aux (a b x y p : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
        (hh : -x * a⁻¹ = p * (y * b⁻¹)) : b*x = -(p*a*y) := by
      field_simp [ha,hb] at hh
      linear_combination -hh
    exact aux _ _ _ _ _ hnum hden heq
  have he₁ : ((d:ℂ)-s)/2 = (((d : ℝ) / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ) / 2 := by
    unfold s
    push_cast
    ring
  have he₂ : (d:ℂ)/2-s = (d:ℂ)/2 + Complex.I * (y:ℂ) := by unfold s; ring
  have he₃ : (d:ℂ)-s = (d:ℂ) + Complex.I * (y:ℂ) := by unfold s; ring
  rw [he₁,he₂,he₃] at hcross
  exact hcross

set_option maxHeartbeats 1800000 in
theorem radial_fourier_mellin_antifourier_boundary_norm {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0)
    (hanti : (𝓕 f : TestFunction d) = -f)
    (y : ℝ) (hy : y ≠ 0) :
    ‖mellin (radialProfile hd f) (-(Complex.I * (y : ℂ)))‖ =
      Real.pi ^ ((d : ℝ) / 2) *
        (‖Complex.Gamma (-(Complex.I * (y : ℂ)) / 2)‖ /
          ‖Complex.Gamma
            (((d : ℝ) / 2 : ℝ) + Complex.I * (y : ℂ) / 2)‖) *
          ‖mellin (radialProfile hd f)
            ((d : ℂ) + Complex.I * (y : ℂ))‖ := by
  have hdenGamma :
      Complex.Gamma
        (((d : ℝ) / 2 : ℝ) + Complex.I * (y : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    norm_num
    exact Nat.cast_pos.mpr hd
  have hden :
      ‖Complex.Gamma
        (((d : ℝ) / 2 : ℝ) + Complex.I * (y : ℂ) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hdenGamma
  have hnorm := congrArg norm
    (radial_fourier_mellin_antifourier_boundary
      hd f hf hzero hanti y hy)
  simp only [norm_mul, norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos] at hnorm
  norm_num at hnorm
  calc
    ‖mellin (radialProfile hd f) (-(Complex.I * (y : ℂ)))‖ =
        (Real.pi ^ ((d : ℝ) / 2) *
          ‖Complex.Gamma (-(Complex.I * (y : ℂ)) / 2)‖ *
          ‖mellin (radialProfile hd f)
            ((d : ℂ) + Complex.I * (y : ℂ))‖) /
          ‖Complex.Gamma
            (((d : ℝ) / 2 : ℝ) + Complex.I * (y : ℂ) / 2)‖ := by
      apply (eq_div_iff hden).2
      push_cast
      convert! hnorm using 1; ring
    _ = Real.pi ^ ((d : ℝ) / 2) *
        (‖Complex.Gamma (-(Complex.I * (y : ℂ)) / 2)‖ /
          ‖Complex.Gamma
            (((d : ℝ) / 2 : ℝ) + Complex.I * (y : ℂ) / 2)‖) *
          ‖mellin (radialProfile hd f)
            ((d : ℂ) + Complex.I * (y : ℂ))‖ := by
      ring

theorem normalizedRadialMellinStrip_top_norm_eq {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hnonzero : f ≠ 0)
    (R : ℝ) (y : ℝ) :
    ‖normalizedRadialMellinStrip hd f R
        ((y : ℂ) +
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ =
      (radialSurfaceArea d / radialL1Mass f) *
        ‖mellin (radialProfile hd f)
          ((d : ℂ) - Complex.I * (y : ℂ))‖ := by
  let z : ℂ :=
    (y : ℂ) + Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ)
  have hmass : 0 < radialL1Mass f :=
    radialL1Mass_pos f hnonzero
  have hsurface : 0 < radialSurfaceArea d :=
    radialSurfaceArea_pos hd
  have hmellin :
      (d : ℂ) / 2 - Complex.I * z =
        (d : ℂ) - Complex.I * (y : ℂ) := by
    try dsimp [z]
    push_cast
    simp [mul_add, ← mul_assoc, Complex.I_mul_I]; ring
  have hphase :
      ((((d : ℂ) / 2 + Complex.I * z) *
        (Real.log R : ℂ))).re = 0 := by
    try dsimp [z]
    push_cast
    norm_num
  change ‖normalizedRadialMellinStrip hd f R z‖ = _
  unfold normalizedRadialMellinStrip radialMellinStrip
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (div_pos hsurface hmass),
    Complex.norm_exp, hphase, Real.exp_zero, hmellin]
  ring

theorem normalizedRadialMellinStrip_bottom_norm_eq {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hnonzero : f ≠ 0)
    (R : ℝ) (y : ℝ) :
    ‖normalizedRadialMellinStrip hd f R
        ((y : ℂ) -
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ =
      (radialSurfaceArea d / radialL1Mass f) *
        Real.exp ((d : ℝ) * Real.log R) *
        ‖mellin (radialProfile hd f)
          (-(Complex.I * (y : ℂ)))‖ := by
  let z : ℂ :=
    (y : ℂ) - Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ)
  have hmass : 0 < radialL1Mass f :=
    radialL1Mass_pos f hnonzero
  have hsurface : 0 < radialSurfaceArea d :=
    radialSurfaceArea_pos hd
  have hmellin :
      (d : ℂ) / 2 - Complex.I * z =
        -(Complex.I * (y : ℂ)) := by
    try dsimp [z]
    push_cast
    simp [mul_sub, ← mul_assoc, Complex.I_mul_I]
  have hphase :
      ((((d : ℂ) / 2 + Complex.I * z) *
        (Real.log R : ℂ))).re =
          (d : ℝ) * Real.log R := by
    try dsimp [z]
    push_cast
    norm_num
  change ‖normalizedRadialMellinStrip hd f R z‖ = _
  unfold normalizedRadialMellinStrip radialMellinStrip
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (div_pos hsurface hmass),
    Complex.norm_exp, hphase, hmellin]

theorem radialGammaBoundaryExponent_exp
    (d : ℕ) (R A B : ℝ)
    (hR : 0 < R) (hA : 0 < A) (hB : 0 < B) :
    Real.exp
        (((d : ℝ) / 2) * Real.log (Real.pi * R ^ 2) +
          Real.log A - Real.log B) =
      Real.exp ((d : ℝ) * Real.log R) *
        Real.pi ^ ((d : ℝ) / 2) * (A / B) := by
  have hlog :
      Real.log (Real.pi * R ^ 2) =
        Real.log Real.pi + 2 * Real.log R := by
    rw [Real.log_mul Real.pi_ne_zero
      (pow_ne_zero 2 hR.ne'), Real.log_pow]
    norm_num
  have hscale :
      Real.exp (((d : ℝ) / 2) *
        Real.log (Real.pi * R ^ 2)) =
      Real.exp ((d : ℝ) * Real.log R) *
        Real.pi ^ ((d : ℝ) / 2) := by
    rw [hlog, mul_add, Real.exp_add,
      Real.rpow_def_of_pos Real.pi_pos]
    have hdouble :
        ((d : ℝ) / 2) * (2 * Real.log R) =
          (d : ℝ) * Real.log R := by
      ring
    rw [hdouble]
    rw [show ((d : ℝ) / 2) * Real.log Real.pi =
      Real.log Real.pi * ((d : ℝ) / 2) by ring]
    ring
  rw [Real.exp_sub, Real.exp_add,
    Real.exp_log hA, Real.exp_log hB, hscale]
  ring

theorem normalizedRadialMellinStrip_bottom_norm_le_gamma {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0)
    (hanti : (𝓕 f : TestFunction d) = -f)
    (hnonzero : f ≠ 0)
    (R : ℝ) (hR : 0 < R) (y : ℝ) (hy : y ≠ 0) :
    ‖normalizedRadialMellinStrip hd f R
        ((y : ℂ) -
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ ≤
      Real.exp
        (((d : ℝ) / 2) * Real.log (Real.pi * R ^ 2) +
          Real.log
            ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ -
          Real.log
            ‖Complex.Gamma
              (((d : ℝ) / 2 : ℝ) +
                Complex.I * (y : ℂ) / 2)‖) := by
  have hnumGamma :
      Complex.Gamma (-Complex.I * (y : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n hn
    have him := congrArg Complex.im hn
    norm_num at him
    apply hy
    linarith
  have hdenGamma :
      Complex.Gamma
        (((d : ℝ) / 2 : ℝ) +
          Complex.I * (y : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    norm_num
    exact Nat.cast_pos.mpr hd
  have hnum :
      0 < ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ :=
    norm_pos_iff.mpr hnumGamma
  have hden :
      0 < ‖Complex.Gamma
        (((d : ℝ) / 2 : ℝ) +
          Complex.I * (y : ℂ) / 2)‖ :=
    norm_pos_iff.mpr hdenGamma
  have htop :=
    normalizedRadialMellinStrip_top_norm_le_one
      hd f hf hnonzero R (-y)
  rw [normalizedRadialMellinStrip_top_norm_eq
    hd f hnonzero R (-y)] at htop
  have hdual :
      (radialSurfaceArea d / radialL1Mass f) *
        ‖mellin (radialProfile hd f)
          ((d : ℂ) + Complex.I * (y : ℂ))‖ ≤ 1 := by
    simpa using! htop
  have hboundary :=
    radial_fourier_mellin_antifourier_boundary_norm
      hd f hf hzero hanti y hy
  have harg :
      -(Complex.I * (y : ℂ)) / 2 =
        -Complex.I * (y : ℂ) / 2 := by
    ring
  rw [harg] at hboundary
  have hfactor :
      0 ≤ Real.exp ((d : ℝ) * Real.log R) *
        Real.pi ^ ((d : ℝ) / 2) *
        (‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ /
          ‖Complex.Gamma
            (((d : ℝ) / 2 : ℝ) +
              Complex.I * (y : ℂ) / 2)‖) := by
    positivity
  calc
    ‖normalizedRadialMellinStrip hd f R
        ((y : ℂ) -
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ =
        (radialSurfaceArea d / radialL1Mass f) *
          Real.exp ((d : ℝ) * Real.log R) *
          ‖mellin (radialProfile hd f)
            (-(Complex.I * (y : ℂ)))‖ :=
      normalizedRadialMellinStrip_bottom_norm_eq
        hd f hnonzero R y
    _ = (Real.exp ((d : ℝ) * Real.log R) *
          Real.pi ^ ((d : ℝ) / 2) *
          (‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ /
            ‖Complex.Gamma
              (((d : ℝ) / 2 : ℝ) +
                Complex.I * (y : ℂ) / 2)‖)) *
          ((radialSurfaceArea d / radialL1Mass f) *
            ‖mellin (radialProfile hd f)
              ((d : ℂ) + Complex.I * (y : ℂ))‖) := by
      rw [hboundary]
      ring
    _ ≤ (Real.exp ((d : ℝ) * Real.log R) *
          Real.pi ^ ((d : ℝ) / 2) *
          (‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ /
            ‖Complex.Gamma
              (((d : ℝ) / 2 : ℝ) +
                Complex.I * (y : ℂ) / 2)‖)) * 1 :=
      mul_le_mul_of_nonneg_left hdual hfactor
    _ = Real.exp
        (((d : ℝ) / 2) * Real.log (Real.pi * R ^ 2) +
          Real.log
            ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖ -
          Real.log
            ‖Complex.Gamma
              (((d : ℝ) / 2 : ℝ) +
                Complex.I * (y : ℂ) / 2)‖) := by
      rw [mul_one]
      exact
        (radialGammaBoundaryExponent_exp d R
          ‖Complex.Gamma (-Complex.I * (y : ℂ) / 2)‖
          ‖Complex.Gamma
            (((d : ℝ) / 2 : ℝ) +
              Complex.I * (y : ℂ) / 2)‖
          hR hnum hden).symm

theorem radialProfile_mellin_uniform_strip_bound {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, 0 ≤ s.re → s.re ≤ (d : ℝ) →
        ‖mellin (radialProfile hd f) s‖ ≤ C := by
  have hmeas :
      AEStronglyMeasurable (radialProfile hd f)
        (volume.restrict (Ioi (0 : ℝ))) :=
    (radialProfile_continuous hd f).aestronglyMeasurable
  have hzeroWeight : IntegrableOn
      (fun r : ℝ => r ^ (-(1 : ℝ)) *
        ‖radialProfile hd f r‖) (Ioi (0 : ℝ)) := by
    have hconv := radialProfile_mellinConvergent
      hd f hf hzero (0 : ℂ) (by norm_num)
    simpa using!
      (mellin_convergent_iff_norm
        (T := Ioi (0 : ℝ)) Subset.rfl
        measurableSet_Ioi hmeas).mp hconv
  have hdimensionWeight : IntegrableOn
      (fun r : ℝ => r ^ ((d : ℝ) - 1) *
        ‖radialProfile hd f r‖) (Ioi (0 : ℝ)) := by
    have hre : -2 < ((d : ℂ).re) := by
      norm_num
      linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
    have hconv := radialProfile_mellinConvergent
      hd f hf hzero (d : ℂ) hre
    simpa using!
      (mellin_convergent_iff_norm
        (T := Ioi (0 : ℝ)) Subset.rfl
        measurableSet_Ioi hmeas).mp hconv
  have hmajor : IntegrableOn
      (fun r : ℝ =>
        (r ^ (-(1 : ℝ)) + r ^ ((d : ℝ) - 1)) *
          ‖radialProfile hd f r‖) (Ioi (0 : ℝ)) := by
    simpa [Pi.add_apply, add_mul] using!
      hzeroWeight.add hdimensionWeight
  let B : ℝ :=
    ∫ r : ℝ in Ioi (0 : ℝ),
      (r ^ (-(1 : ℝ)) + r ^ ((d : ℝ) - 1)) *
        ‖radialProfile hd f r‖
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro s hs hsd
  have hconv : MellinConvergent (radialProfile hd f) s :=
    radialProfile_mellinConvergent hd f hf hzero s (by linarith)
  have hbound : ‖mellin (radialProfile hd f) s‖ ≤ B := by
    calc
      ‖mellin (radialProfile hd f) s‖ ≤
          ∫ r : ℝ in Ioi (0 : ℝ),
            ‖(r : ℂ) ^ (s - 1) • radialProfile hd f r‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ r : ℝ in Ioi (0 : ℝ),
          (r ^ (-(1 : ℝ)) + r ^ ((d : ℝ) - 1)) *
            ‖radialProfile hd f r‖ := by
        apply integral_mono_ae hconv.norm hmajor
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        change 0 < r at hr
        rw [norm_smul,
          Complex.norm_cpow_eq_rpow_re_of_pos hr]
        norm_num
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        by_cases hone : r ≤ 1
        · calc
            r ^ (s.re - 1) ≤ r ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hr hone
                (by linarith)
            _ ≤ r ^ (-(1 : ℝ)) + r ^ ((d : ℝ) - 1) := by
              exact le_add_of_nonneg_right
                (Real.rpow_nonneg hr.le _)
        · have hlarge : 1 ≤ r := le_of_not_ge hone
          calc
            r ^ (s.re - 1) ≤ r ^ ((d : ℝ) - 1) :=
              Real.rpow_le_rpow_of_exponent_le hlarge
                (by linarith)
            _ ≤ r ^ (-(1 : ℝ)) + r ^ ((d : ℝ) - 1) := by
              exact le_add_of_nonneg_left
                (Real.rpow_nonneg hr.le _)
      _ = B := rfl
  exact hbound.trans (le_max_right _ _)

theorem normalizedRadialMellinStrip_uniform_bound {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ,
        -((d : ℝ) / 2) ≤ z.im →
        z.im ≤ (d : ℝ) / 2 →
          ‖normalizedRadialMellinStrip hd f R z‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    radialProfile_mellin_uniform_strip_bound hd f hf hzero
  let B : ℝ :=
    |radialSurfaceArea d / radialL1Mass f| *
      Real.exp ((d : ℝ) * |Real.log R|) * C
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro z hzlower hzupper
  have hsnonneg :
      0 ≤ (((d : ℂ) / 2 - Complex.I * z).re) := by
    norm_num
    linarith
  have hsupper :
      (((d : ℂ) / 2 - Complex.I * z).re) ≤ (d : ℝ) := by
    norm_num
    linarith
  have hphase :
      ((((d : ℂ) / 2 + Complex.I * z) *
        (Real.log R : ℂ))).re ≤
        (d : ℝ) * |Real.log R| := by
    norm_num
    have hcoefnonneg :
        0 ≤ (d : ℝ) / 2 - z.im := by
      linarith
    have hcoefupper :
        (d : ℝ) / 2 - z.im ≤ (d : ℝ) := by
      linarith
    calc
      ((d : ℝ) / 2 - z.im) * Real.log R ≤
          ((d : ℝ) / 2 - z.im) * |Real.log R| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hcoefnonneg
      _ ≤ (d : ℝ) * |Real.log R| :=
        mul_le_mul_of_nonneg_right hcoefupper (abs_nonneg _)
  change ‖normalizedRadialMellinStrip hd f R z‖ ≤ B
  calc
    ‖normalizedRadialMellinStrip hd f R z‖ =
        |radialSurfaceArea d / radialL1Mass f| *
          Real.exp
            ((((d : ℂ) / 2 + Complex.I * z) *
              (Real.log R : ℂ))).re *
          ‖mellin (radialProfile hd f)
            ((d : ℂ) / 2 - Complex.I * z)‖ := by
      unfold normalizedRadialMellinStrip radialMellinStrip
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp]
    _ ≤ |radialSurfaceArea d / radialL1Mass f| *
          Real.exp ((d : ℝ) * |Real.log R|) * C := by
      gcongr
      exact hbound _ hsnonneg hsupper
    _ = B := rfl

theorem normalizedRadialLogProfile_ofReal {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hreal : IsRealValued f)
    (R v : ℝ) :
    (normalizedRadialLogProfile hd f R v : ℂ) =
      ((radialSurfaceArea d / radialL1Mass f : ℝ) : ℂ) *
        (((R * Real.exp v) ^ d : ℝ) : ℂ) *
        radialProfile hd f (R * Real.exp v) := by
  have hvalue :
      radialProfile hd f (R * Real.exp v) =
        (((radialProfile hd f (R * Real.exp v)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using! radialProfile_real hd f hreal (R * Real.exp v)
  unfold normalizedRadialLogProfile
  rw [hvalue]
  simp only [Complex.ofReal_re]
  push_cast
  ring

theorem normalizedRadialLogProfile_weighted_ofReal {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hreal : IsRealValued f)
    (R a v : ℝ) :
    (Real.exp (-a * v) : ℂ) *
        (normalizedRadialLogProfile hd f R v : ℂ) =
      ((radialSurfaceArea d / radialL1Mass f * R ^ d : ℝ) : ℂ) *
        (Real.exp (((d : ℝ) - a) * v) : ℂ) *
        radialProfile hd f (R * Real.exp v) := by
  have hexp :
      Real.exp (-a * v) * (R * Real.exp v) ^ d =
        R ^ d * Real.exp (((d : ℝ) - a) * v) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc
      Real.exp (-a * v) *
          (R ^ d * Real.exp ((d : ℝ) * v)) =
        R ^ d *
          (Real.exp (-a * v) * Real.exp ((d : ℝ) * v)) := by
        ring
      _ = R ^ d * Real.exp (-a * v + (d : ℝ) * v) := by
        rw [← Real.exp_add]
      _ = R ^ d * Real.exp (((d : ℝ) - a) * v) := by
        congr 1
        ring_nf
  rw [normalizedRadialLogProfile_ofReal hd f hreal R v]
  have hcomplex := congrArg (fun x : ℝ => (x : ℂ)) hexp
  push_cast at hcomplex ⊢
  linear_combination
    (((radialSurfaceArea d : ℝ) : ℂ) /
      ((radialL1Mass f : ℝ) : ℂ) *
      radialProfile hd f (R * Real.exp v)) * hcomplex

theorem normalizedRadialMellinStrip_shifted_eq_fourier {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hreal : IsRealValued f)
    (R : ℝ) (hR : 0 < R) (a t : ℝ) :
    normalizedRadialMellinStrip hd f R
        ((t : ℂ) + Complex.I *
          ((((d : ℝ) / 2 - a : ℝ) : ℂ))) =
      (𝓕 (fun v : ℝ =>
        (Real.exp (-a * v) : ℂ) *
          (normalizedRadialLogProfile hd f R v : ℂ)) :
          ℝ → ℂ) (t / (2 * Real.pi)) := by
  let s : ℂ := (((d : ℝ) - a : ℝ) : ℂ) -
    Complex.I * (t : ℂ)
  let g : ℝ → ℂ := fun u =>
    Real.exp (-((d : ℝ) - a) * u) •
      radialProfile hd f (R * Real.exp (-u))
  let c : ℂ :=
    ((radialSurfaceArea d / radialL1Mass f * R ^ d : ℝ) : ℂ)
  have hweight :
      (fun v : ℝ =>
        (Real.exp (-a * v) : ℂ) *
          (normalizedRadialLogProfile hd f R v : ℂ)) =
        c • (fun v : ℝ => g (-v)) := by
    funext v
    have hv :=
      normalizedRadialLogProfile_weighted_ofReal
        hd f hreal R a v
    change _ = c * g (-v)
    calc
      (Real.exp (-a * v) : ℂ) *
          (normalizedRadialLogProfile hd f R v : ℂ) =
          ((radialSurfaceArea d / radialL1Mass f * R ^ d : ℝ) : ℂ) *
            (Real.exp (((d : ℝ) - a) * v) : ℂ) *
            radialProfile hd f (R * Real.exp v) := hv
      _ = c * g (-v) := by
        simp [c, g, Complex.real_smul, mul_neg]
        ring_nf
  have hmellin :
      mellin (fun r : ℝ => radialProfile hd f (R * r)) s =
        (𝓕 g : ℝ → ℂ) (-(t / (2 * Real.pi))) := by
    simpa [s, g, neg_div] using!
      (mellin_eq_fourier
        (fun r : ℝ => radialProfile hd f (R * r))
        (s := s))
  have hscalar (F : ℝ → ℂ) (x : ℝ) :
      (𝓕 (c • F) : ℝ → ℂ) x =
        c * (𝓕 F : ℝ → ℂ) x := by
    rw [Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  have hfourier :
      (𝓕 (fun v : ℝ =>
        (Real.exp (-a * v) : ℂ) *
          (normalizedRadialLogProfile hd f R v : ℂ)) :
          ℝ → ℂ) (t / (2 * Real.pi)) =
        c * mellin (fun r : ℝ =>
          radialProfile hd f (R * r)) s := by
    calc
      (𝓕 (fun v : ℝ =>
        (Real.exp (-a * v) : ℂ) *
          (normalizedRadialLogProfile hd f R v : ℂ)) :
          ℝ → ℂ) (t / (2 * Real.pi)) =
          c * (𝓕 (fun v : ℝ => g (-v)) :
            ℝ → ℂ) (t / (2 * Real.pi)) := by
        rw [hweight,
          hscalar (fun v : ℝ => g (-v))]
      _ = c * (𝓕 g : ℝ → ℂ)
            (-(t / (2 * Real.pi))) := by
        apply congrArg (c * ·)
        rw [← Real.fourierInv_eq_fourier_comp_neg g,
          Real.fourierInv_eq_fourier_neg]
      _ = c * mellin (fun r : ℝ =>
          radialProfile hd f (R * r)) s := by
        rw [hmellin]
  have hRcomplex : (R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hR.ne'
  have hRpow :
      ((R ^ d : ℝ) : ℂ) = (R : ℂ) ^ (d : ℂ) := by
    push_cast
    rw [Complex.cpow_natCast]
  have hpower :
      ((R ^ d : ℝ) : ℂ) * (R : ℂ) ^ (-s) =
        Complex.exp
          ((((a : ℂ) + Complex.I * (t : ℂ)) *
            (Real.log R : ℂ))) := by
    rw [hRpow, ← Complex.cpow_add _ _ hRcomplex,
      Complex.cpow_def_of_ne_zero hRcomplex,
      ← Complex.ofReal_log hR.le]
    congr 1
    try dsimp [s]
    push_cast
    ring
  have hscale :
      c * mellin (fun r : ℝ =>
        radialProfile hd f (R * r)) s =
      ((radialSurfaceArea d / radialL1Mass f : ℝ) : ℂ) *
        Complex.exp
          ((((a : ℂ) + Complex.I * (t : ℂ)) *
            (Real.log R : ℂ))) *
        mellin (radialProfile hd f) s := by
    rw [mellin_comp_mul_left
      (radialProfile hd f) s hR]
    simp only [smul_eq_mul]
    try dsimp [c]
    push_cast
    have hc := hpower
    push_cast at hc
    linear_combination
      (((radialSurfaceArea d : ℝ) : ℂ) /
        ((radialL1Mass f : ℝ) : ℂ) *
          mellin (radialProfile hd f) s) * hc
  have harg :
      (d : ℂ) / 2 - Complex.I *
        ((t : ℂ) + Complex.I *
          ((((d : ℝ) / 2 - a : ℝ) : ℂ))) = s := by
    try dsimp [s]
    push_cast
    simp [mul_add, ← mul_assoc, Complex.I_mul_I]; ring
  have hphase :
      (d : ℂ) / 2 + Complex.I *
        ((t : ℂ) + Complex.I *
          ((((d : ℝ) / 2 - a : ℝ) : ℂ))) =
        (a : ℂ) + Complex.I * (t : ℂ) := by
    push_cast
    simp [mul_add, ← mul_assoc, Complex.I_mul_I]; ring
  unfold normalizedRadialMellinStrip radialMellinStrip
  rw [harg, hphase]
  exact hscale.symm.trans hfourier.symm

theorem normalizedRadialLogProfile_weighted_integrable {d : ℕ}
    (hd : 0 < d) (f : TestFunction d)
    (hf : IsRadial f) (hreal : IsRealValued f)
    (hzero : f (0 : Euclidean d) = 0)
    {R : ℝ} (hR : 0 < R) {a : ℝ}
    (ha : a < (d : ℝ) + 2) :
    Integrable (fun v : ℝ =>
      (Real.exp (-a * v) : ℂ) *
        (normalizedRadialLogProfile hd f R v : ℂ)) := by
  let κ : ℝ := (d : ℝ) - a
  have hκ : -2 < κ := by
    try dsimp [κ]
    linarith
  have hconv : MellinConvergent
      (radialProfile hd f) (κ : ℂ) := by
    apply radialProfile_mellinConvergent hd f hf hzero
    simpa using! hκ
  have hscaled : MellinConvergent
      (fun r : ℝ => radialProfile hd f (R * r)) (κ : ℂ) :=
    (MellinConvergent.comp_mul_left hR).mpr hconv
  have hchange : Integrable (fun v : ℝ =>
      (1 * Real.exp v) •
        (((1 * Real.exp v : ℝ) : ℂ) ^
          ((κ : ℂ) - 1) •
            radialProfile hd f (R * (1 * Real.exp v)))) := by
    apply (integrable_scaled_exp_change_Ioi
      (R := (1 : ℝ)) (by norm_num)
      (fun r : ℝ =>
        (r : ℂ) ^ ((κ : ℂ) - 1) •
          radialProfile hd f (R * r))).mp
    exact hscaled
  have hpower (v : ℝ) :
      (Real.exp v : ℂ) *
        (Real.exp v : ℂ) ^ ((κ : ℂ) - 1) =
          (Real.exp (κ * v) : ℂ) := by
    have hbase : (Real.exp v : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)
    calc
      (Real.exp v : ℂ) *
          (Real.exp v : ℂ) ^ ((κ : ℂ) - 1) =
        (Real.exp v : ℂ) ^ (1 : ℂ) *
          (Real.exp v : ℂ) ^ ((κ : ℂ) - 1) := by
        rw [Complex.cpow_one]
      _ = (Real.exp v : ℂ) ^
          ((1 : ℂ) + ((κ : ℂ) - 1)) := by
        rw [Complex.cpow_add _ _ hbase]
      _ =
        (Real.exp v : ℂ) ^ (κ : ℂ) := by
        congr 1
        ring
      _ = (Real.exp (κ * v) : ℂ) := by
        rw [Complex.cpow_def_of_ne_zero hbase,
          ← Complex.ofReal_log (Real.exp_pos v).le,
          Real.log_exp, Complex.ofReal_exp]
        congr 1
        push_cast
        ring
  have hplus : Integrable (fun v : ℝ =>
      (Real.exp (κ * v) : ℂ) *
        radialProfile hd f (R * Real.exp v)) := by
    apply hchange.congr
    filter_upwards [] with v
    simp only [one_mul, smul_eq_mul, Complex.real_smul]
    rw [← mul_assoc, hpower]
  have hfactor :=
    hplus.const_mul
      ((radialSurfaceArea d / radialL1Mass f * R ^ d : ℝ) : ℂ)
  apply hfactor.congr
  filter_upwards [] with v
  rw [normalizedRadialLogProfile_weighted_ofReal
    hd f hreal R a v]
  try dsimp [κ]
  ring

theorem integrable_fourier_of_integrable_two_derivatives
    (g : ℝ → ℂ) (hg : Integrable g)
    (hgdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g))
    (hg'diff : Differentiable ℝ (deriv g))
    (hg'' : Integrable (deriv (deriv g))) :
    Integrable (𝓕 g : ℝ → ℂ) := by
  let A : ℝ := ∫ v : ℝ, ‖g v‖
  let D : ℝ := ∫ v : ℝ, ‖deriv (deriv g) v‖
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by
    try dsimp [p]
    positivity
  have hA : 0 ≤ A := by
    try dsimp [A]
    exact integral_nonneg (fun v => norm_nonneg _)
  have hD : 0 ≤ D := by
    try dsimp [D]
    exact integral_nonneg (fun v => norm_nonneg _)
  have hcont : Continuous (𝓕 g : ℝ → ℂ) := by
    exact VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  have hzero (t : ℝ) :
      ‖(𝓕 g : ℝ → ℂ) t‖ ≤ A := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) g t
  have hident (t : ℝ) :
      (𝓕 (deriv (deriv g)) : ℝ → ℂ) t =
        (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ 2 *
          (𝓕 g : ℝ → ℂ) t := by
    rw [congrFun
      (Real.fourier_deriv hg' hg'diff hg'') t,
      congrFun (Real.fourier_deriv hg hgdiff hg') t]
    simp only [smul_eq_mul]
    ring
  have hcoef (t : ℝ) :
      ‖(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ 2‖ =
        p ^ 2 * t ^ 2 := by
    try dsimp [p]
    simp [norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [mul_pow, sq_abs]
  have hsecond (t : ℝ) :
      p ^ 2 * t ^ 2 * ‖(𝓕 g : ℝ → ℂ) t‖ ≤ D := by
    calc
      p ^ 2 * t ^ 2 * ‖(𝓕 g : ℝ → ℂ) t‖ =
        ‖(𝓕 (deriv (deriv g)) : ℝ → ℂ) t‖ := by
        rw [hident, norm_mul, hcoef]
      _ ≤ D :=
        VectorFourier.norm_fourierIntegral_le_integral_norm
          Real.fourierChar volume (innerₗ ℝ)
          (deriv (deriv g)) t
  have hquadratic (t : ℝ) :
      t ^ 2 * ‖(𝓕 g : ℝ → ℂ) t‖ ≤ D / p ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    nlinarith [hsecond t]
  have hmajor : Integrable
      (fun t : ℝ => (A + D / p ^ 2) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (A + D / p ^ 2)
  apply hmajor.mono' hcont.aestronglyMeasurable
  filter_upwards [] with t
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hconstant : 0 ≤ A + D / p ^ 2 := by positivity
  change ‖(𝓕 g : ℝ → ℂ) t‖ ≤
    (A + D / p ^ 2) / (1 + t ^ 2)
  apply (le_div_iff₀ hden).2
  nlinarith [hzero t, hquadratic t,
    norm_nonneg ((𝓕 g : ℝ → ℂ) t)]

theorem schwartzRealLine_mellinConvergent_of_re_pos
    (g : 𝓢(ℝ, ℂ)) (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (g : ℝ → ℂ) s := by
  have hlocal : LocallyIntegrableOn
      (g : ℝ → ℂ) (Ioi (0 : ℝ)) :=
    g.continuous.locallyIntegrable.locallyIntegrableOn _
  have htop :
      (g : ℝ → ℂ) =O[atTop]
        (fun r : ℝ => r ^ (-(s.re + 1))) := by
    have h :=
      (g.isBigO_cocompact_rpow (-(s.re + 1))).mono
        atTop_le_cocompact
    refine h.congr' (Eventually.of_forall (fun _ => rfl)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp [Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨C, _hC, hdecay⟩ := g.decay 0 0
  have hbounded (r : ℝ) : ‖g r‖ ≤ C := by
    simpa using! hdecay r
  have hzero :
      (g : ℝ → ℂ) =O[𝓝[>] (0 : ℝ)]
        (fun r : ℝ => r ^ (-(0 : ℝ))) := by
    apply IsBigO.of_bound C
    filter_upwards [] with r
    simpa using! hbounded r
  exact mellinConvergent_of_isBigO_rpow
    (a := s.re + 1) (b := (0 : ℝ)) hlocal htop
    (by linarith) hzero hs

def schwartzExponentialTilt
    (g : 𝓢(ℝ, ℂ)) (κ R v : ℝ) : ℂ :=
  (Real.exp (κ * v) : ℂ) * g (R * Real.exp v)

theorem schwartzExponentialTilt_integrable
    (g : 𝓢(ℝ, ℂ)) {κ R : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) :
    Integrable (schwartzExponentialTilt g κ R) := by
  have hconv : MellinConvergent
      (g : ℝ → ℂ) (κ : ℂ) := by
    apply schwartzRealLine_mellinConvergent_of_re_pos
    simpa using! hκ
  have hscaled : MellinConvergent
      (fun r : ℝ => g (R * r)) (κ : ℂ) :=
    (MellinConvergent.comp_mul_left hR).mpr hconv
  have hchange : Integrable (fun v : ℝ =>
      (1 * Real.exp v) •
        (((1 * Real.exp v : ℝ) : ℂ) ^
          ((κ : ℂ) - 1) •
            g (R * (1 * Real.exp v)))) := by
    apply (integrable_scaled_exp_change_Ioi
      (R := (1 : ℝ)) (by norm_num)
      (fun r : ℝ =>
        (r : ℂ) ^ ((κ : ℂ) - 1) • g (R * r))).mp
    exact hscaled
  have hpower (v : ℝ) :
      (Real.exp v : ℂ) *
        (Real.exp v : ℂ) ^ ((κ : ℂ) - 1) =
          (Real.exp (κ * v) : ℂ) := by
    have hbase : (Real.exp v : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)
    calc
      (Real.exp v : ℂ) *
          (Real.exp v : ℂ) ^ ((κ : ℂ) - 1) =
        (Real.exp v : ℂ) ^ (1 : ℂ) *
          (Real.exp v : ℂ) ^ ((κ : ℂ) - 1) := by
        rw [Complex.cpow_one]
      _ = (Real.exp v : ℂ) ^
          ((1 : ℂ) + ((κ : ℂ) - 1)) := by
        rw [Complex.cpow_add _ _ hbase]
      _ = (Real.exp v : ℂ) ^ (κ : ℂ) := by
        congr 1
        ring
      _ = (Real.exp (κ * v) : ℂ) := by
        rw [Complex.cpow_def_of_ne_zero hbase,
          ← Complex.ofReal_log (Real.exp_pos v).le,
          Real.log_exp, Complex.ofReal_exp]
        congr 1
        push_cast
        ring
  apply hchange.congr
  filter_upwards [] with v
  simp only [one_mul, smul_eq_mul, Complex.real_smul,
    schwartzExponentialTilt]
  rw [← mul_assoc, hpower]

theorem schwartzExponentialTilt_differentiable
    (g : 𝓢(ℝ, ℂ)) (κ R : ℝ) :
    Differentiable ℝ (schwartzExponentialTilt g κ R) := by
  unfold schwartzExponentialTilt
  have hexpreal :
      Differentiable ℝ (fun v : ℝ => Real.exp (κ * v)) := by
    fun_prop
  have hexp :
      Differentiable ℝ (fun v : ℝ =>
        (Real.exp (κ * v) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hexpreal
  have hg : Differentiable ℝ (g : ℝ → ℂ) :=
    (g.smooth 1).differentiable (by norm_num)
  have hradius :
      Differentiable ℝ (fun v : ℝ => R * Real.exp v) := by
    fun_prop
  exact hexp.mul (hg.comp hradius)

theorem schwartzExponentialTilt_deriv
    (g : 𝓢(ℝ, ℂ)) (κ R v : ℝ) :
    deriv (schwartzExponentialTilt g κ R) v =
      (κ : ℂ) * schwartzExponentialTilt g κ R v +
        (R : ℂ) *
          schwartzExponentialTilt
            ((SchwartzMap.derivCLM ℂ ℂ) g)
            (κ + 1) R v := by
  have hlinear :
      HasDerivAt (fun u : ℝ => κ * u) κ v := by
    simpa using! (hasDerivAt_id v).const_mul κ
  have hexpreal :
      HasDerivAt (fun u : ℝ => Real.exp (κ * u))
        (κ * Real.exp (κ * v)) v := by
    convert! (Real.hasDerivAt_exp (κ * v)).comp v hlinear
      using 1; simp [mul_comm]
  have hexp :
      HasDerivAt (fun u : ℝ =>
        (Real.exp (κ * u) : ℂ))
        ((κ * Real.exp (κ * v) : ℝ) : ℂ) v :=
    hexpreal.ofReal_comp
  have hradius :
      HasDerivAt (fun u : ℝ => R * Real.exp u)
        (R * Real.exp v) v :=
    (Real.hasDerivAt_exp v).const_mul R
  have hprofile :
      HasDerivAt (fun u : ℝ => g (R * Real.exp u))
        ((R * Real.exp v) •
          deriv (g : ℝ → ℂ) (R * Real.exp v)) v := by
    simpa [Function.comp_def] using!
      (g.hasDerivAt (R * Real.exp v)).scomp v hradius
  have hder := (hexp.mul hprofile).deriv
  change deriv
      ((fun u : ℝ => (Real.exp (κ * u) : ℂ)) *
        (fun u : ℝ => g (R * Real.exp u))) v = _
  rw [hder]
  have hexpadd :
      Real.exp ((κ + 1) * v) =
        Real.exp (κ * v) * Real.exp v := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp [schwartzExponentialTilt, SchwartzMap.derivCLM_apply,
    Complex.real_smul, hexpadd]
  ring

theorem schwartzExponentialTilt_deriv_integrable
    (g : 𝓢(ℝ, ℂ)) {κ R : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) :
    Integrable (deriv (schwartzExponentialTilt g κ R)) := by
  let g' : 𝓢(ℝ, ℂ) :=
    (SchwartzMap.derivCLM ℂ ℂ) g
  have hzero := schwartzExponentialTilt_integrable g hκ hR
  have hone := schwartzExponentialTilt_integrable
    g' (show 0 < κ + 1 by linarith) hR
  have hsum :=
    (hzero.const_mul (κ : ℂ)).add
      (hone.const_mul (R : ℂ))
  apply hsum.congr
  filter_upwards [] with v
  exact (schwartzExponentialTilt_deriv g κ R v).symm

theorem schwartzExponentialTilt_deriv_deriv
    (g : 𝓢(ℝ, ℂ)) (κ R v : ℝ) :
    deriv (deriv (schwartzExponentialTilt g κ R)) v =
      (κ : ℂ) * deriv (schwartzExponentialTilt g κ R) v +
        (R : ℂ) * deriv
          (schwartzExponentialTilt
            ((SchwartzMap.derivCLM ℂ ℂ) g)
            (κ + 1) R) v := by
  let g' : 𝓢(ℝ, ℂ) :=
    (SchwartzMap.derivCLM ℂ ℂ) g
  have hderivfun :
      deriv (schwartzExponentialTilt g κ R) =
        (fun u : ℝ =>
          (κ : ℂ) * schwartzExponentialTilt g κ R u +
            (R : ℂ) *
              schwartzExponentialTilt g' (κ + 1) R u) := by
    funext u
    exact schwartzExponentialTilt_deriv g κ R u
  conv_lhs => rw [hderivfun]
  have hfirst :
      Differentiable ℝ
        (fun u : ℝ =>
          (κ : ℂ) * schwartzExponentialTilt g κ R u) :=
    (schwartzExponentialTilt_differentiable g κ R).const_mul
      (κ : ℂ)
  have hsecond :
      Differentiable ℝ
        (fun u : ℝ =>
          (R : ℂ) *
            schwartzExponentialTilt g' (κ + 1) R u) :=
    (schwartzExponentialTilt_differentiable
      g' (κ + 1) R).const_mul (R : ℂ)
  change deriv
      ((fun u : ℝ =>
        (κ : ℂ) * schwartzExponentialTilt g κ R u) +
        (fun u : ℝ =>
          (R : ℂ) *
            schwartzExponentialTilt g' (κ + 1) R u)) v = _
  rw [deriv_add hfirst.differentiableAt
    hsecond.differentiableAt,
    deriv_const_mul_field (κ : ℂ),
    deriv_const_mul_field (R : ℂ)]

theorem schwartzExponentialTilt_deriv_deriv_integrable
    (g : 𝓢(ℝ, ℂ)) {κ R : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) :
    Integrable (deriv (deriv (schwartzExponentialTilt g κ R))) := by
  let g' : 𝓢(ℝ, ℂ) :=
    (SchwartzMap.derivCLM ℂ ℂ) g
  have hzero :=
    schwartzExponentialTilt_deriv_integrable g hκ hR
  have hone :=
    schwartzExponentialTilt_deriv_integrable
      g' (show 0 < κ + 1 by linarith) hR
  have hsum :=
    (hzero.const_mul (κ : ℂ)).add
      (hone.const_mul (R : ℂ))
  apply hsum.congr
  filter_upwards [] with v
  exact (schwartzExponentialTilt_deriv_deriv g κ R v).symm

theorem schwartzExponentialTilt_deriv_differentiable
    (g : 𝓢(ℝ, ℂ)) (κ R : ℝ) :
    Differentiable ℝ
      (deriv (schwartzExponentialTilt g κ R)) := by
  let g' : 𝓢(ℝ, ℂ) :=
    (SchwartzMap.derivCLM ℂ ℂ) g
  have hderivfun :
      deriv (schwartzExponentialTilt g κ R) =
        (fun u : ℝ =>
          (κ : ℂ) * schwartzExponentialTilt g κ R u +
            (R : ℂ) *
              schwartzExponentialTilt g' (κ + 1) R u) := by
    funext u
    exact schwartzExponentialTilt_deriv g κ R u
  rw [hderivfun]
  exact
    ((schwartzExponentialTilt_differentiable
      g κ R).const_mul (κ : ℂ)).add
      ((schwartzExponentialTilt_differentiable
        g' (κ + 1) R).const_mul (R : ℂ))

theorem schwartzExponentialTilt_fourier_integrable
    (g : 𝓢(ℝ, ℂ)) {κ R : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) :
    Integrable (𝓕 (schwartzExponentialTilt g κ R) : ℝ → ℂ) :=
  integrable_fourier_of_integrable_two_derivatives
    (schwartzExponentialTilt g κ R)
    (schwartzExponentialTilt_integrable g hκ hR)
    (schwartzExponentialTilt_differentiable g κ R)
    (schwartzExponentialTilt_deriv_integrable g hκ hR)
    (schwartzExponentialTilt_deriv_differentiable g κ R)
    (schwartzExponentialTilt_deriv_deriv_integrable g hκ hR)

theorem normalizedRadialLogProfile_weighted_fourier_integrable
    {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hreal : IsRealValued f)
    {R : ℝ} (hR : 0 < R) {a : ℝ}
    (ha : a < (d : ℝ)) :
    Integrable
      (𝓕 (fun v : ℝ =>
        (Real.exp (-a * v) : ℂ) *
          (normalizedRadialLogProfile hd f R v : ℂ)) :
        ℝ → ℂ) := by
  let κ : ℝ := (d : ℝ) - a
  let g : 𝓢(ℝ, ℂ) := radialSchwartzProfile hd f
  let c : ℂ :=
    ((radialSurfaceArea d / radialL1Mass f * R ^ d : ℝ) : ℂ)
  have hκ : 0 < κ := by
    try dsimp [κ]
    linarith
  have hweight :
      (fun v : ℝ =>
        (Real.exp (-a * v) : ℂ) *
          (normalizedRadialLogProfile hd f R v : ℂ)) =
        (fun v : ℝ =>
          c * schwartzExponentialTilt g κ R v) := by
    funext v
    rw [normalizedRadialLogProfile_weighted_ofReal
      hd f hreal R a v]
    simp [c, g, κ, schwartzExponentialTilt]
    ring
  have hfourier :=
    (schwartzExponentialTilt_fourier_integrable
      g hκ hR).const_mul c
  have hscalar (t : ℝ) :
      (𝓕 (fun v : ℝ =>
        c * schwartzExponentialTilt g κ R v) :
        ℝ → ℂ) t =
        c *
          (𝓕 (schwartzExponentialTilt g κ R) :
            ℝ → ℂ) t := by
    rw [Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  apply hfourier.congr
  filter_upwards [] with t
  rw [hweight]
  exact (hscalar t).symm

theorem normalizedRadialMellinStrip_shifted_integrable
    {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hreal : IsRealValued f)
    {R : ℝ} (hR : 0 < R) {a : ℝ}
    (ha : a < (d : ℝ)) :
    Integrable (fun t : ℝ =>
      normalizedRadialMellinStrip hd f R
        ((t : ℂ) + Complex.I *
          ((((d : ℝ) / 2 - a : ℝ) : ℂ)))) := by
  have hfourier :=
    normalizedRadialLogProfile_weighted_fourier_integrable
      hd f hreal hR ha
  have hscale : (2 * Real.pi)⁻¹ ≠ 0 := by
    exact inv_ne_zero
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hscaled := hfourier.comp_mul_right' hscale
  apply hscaled.congr
  filter_upwards [] with t
  simpa [div_eq_mul_inv] using!
    (normalizedRadialMellinStrip_shifted_eq_fourier
      hd f hreal R hR a t).symm

theorem normalizedRadialMellinStrip_shifted_fourier_inversion
    {d : ℕ} (hd : 0 < d) (f : TestFunction d)
    (hf : IsRadial f) (hreal : IsRealValued f)
    (hzero : f (0 : Euclidean d) = 0)
    {R : ℝ} (hR : 0 < R) {a : ℝ}
    (ha : a < (d : ℝ)) (v : ℝ) :
    (normalizedRadialLogProfile hd f R v : ℂ) =
      (Real.exp (a * v) : ℂ) *
        ((𝓕⁻ (fun ξ : ℝ =>
          normalizedRadialMellinStrip hd f R
            (((2 * Real.pi * ξ : ℝ) : ℂ) +
              Complex.I *
                ((((d : ℝ) / 2 - a : ℝ) : ℂ)))) :
            ℝ → ℂ) v) := by
  let W : ℝ → ℂ := fun u =>
    (Real.exp (-a * u) : ℂ) *
      (normalizedRadialLogProfile hd f R u : ℂ)
  let κ : ℝ := (d : ℝ) - a
  let g : 𝓢(ℝ, ℂ) := radialSchwartzProfile hd f
  let c : ℂ :=
    ((radialSurfaceArea d / radialL1Mass f * R ^ d : ℝ) : ℂ)
  have hW : Integrable W := by
    try dsimp [W]
    apply normalizedRadialLogProfile_weighted_integrable
      hd f hf hreal hzero hR
    linarith
  have hFW : Integrable (𝓕 W : ℝ → ℂ) := by
    try dsimp [W]
    exact normalizedRadialLogProfile_weighted_fourier_integrable
      hd f hreal hR ha
  have hweight :
      W = (fun u : ℝ =>
        c * schwartzExponentialTilt g κ R u) := by
    funext u
    try dsimp [W]
    rw [normalizedRadialLogProfile_weighted_ofReal
      hd f hreal R a u]
    simp [c, g, κ, schwartzExponentialTilt]
    ring
  have hcontinuous : Continuous W := by
    rw [hweight]
    exact
      (schwartzExponentialTilt_differentiable
        g κ R).continuous.const_mul c
  have hfrequency :
      (fun ξ : ℝ =>
        normalizedRadialMellinStrip hd f R
          (((2 * Real.pi * ξ : ℝ) : ℂ) +
            Complex.I *
              ((((d : ℝ) / 2 - a : ℝ) : ℂ)))) =
        (𝓕 W : ℝ → ℂ) := by
    funext ξ
    rw [normalizedRadialMellinStrip_shifted_eq_fourier
      hd f hreal R hR a (2 * Real.pi * ξ)]
    change
      (𝓕 W : ℝ → ℂ)
          ((2 * Real.pi * ξ) / (2 * Real.pi)) =
        (𝓕 W : ℝ → ℂ) ξ
    field_simp [Real.pi_ne_zero]
  have hinversion :
      (𝓕⁻ (𝓕 W : ℝ → ℂ) : ℝ → ℂ) v = W v :=
    hW.fourierInv_fourier_eq hFW hcontinuous.continuousAt
  have hcancel :
      (Real.exp (a * v) : ℂ) * W v =
        (normalizedRadialLogProfile hd f R v : ℂ) := by
    try dsimp [W]
    rw [← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    have hsum : a * v + -a * v = 0 := by ring
    rw [hsum, Real.exp_zero]
    norm_num
  calc
    (normalizedRadialLogProfile hd f R v : ℂ) =
        (Real.exp (a * v) : ℂ) * W v := hcancel.symm
    _ = (Real.exp (a * v) : ℂ) *
        ((𝓕⁻ (fun ξ : ℝ =>
          normalizedRadialMellinStrip hd f R
            (((2 * Real.pi * ξ : ℝ) : ℂ) +
              Complex.I *
                ((((d : ℝ) / 2 - a : ℝ) : ℂ)))) :
            ℝ → ℂ) v) := by
      rw [hfrequency, hinversion]

#print axioms normalizedRadialMellinStrip_shifted_fourier_inversion

end


end CohnElkies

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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 18918–23371.
import OpenCE03

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

theorem saddle_one_add_abs_cube_le (T : ℝ) :
    (1 + |T|) ^ 3 ≤ 4 * (1 + |T| ^ 3) := by
  have hfactor : 0 ≤
      (|T| - 1) ^ 2 * (|T| + 1) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith

theorem plusPolynomial_imaginary_norm_ge_beta
    {ε u : ℝ} (hε : 0 < ε) (hu : -1 ≤ u) :
    beta ε ≤ ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ := by
  have hb : 0 < beta ε := beta_pos hε
  have hterm : 0 ≤ (1 - u) ^ 2 * (1 + u) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hvalue : 0 < beta ε + (1 - u) ^ 2 * (1 + u) :=
    add_pos_of_pos_of_nonneg hb hterm
  rw [plusPolynomial_imaginary, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hvalue]
  linarith

theorem plusPolynomial_imaginary_cubic_growth_le
    {ε u : ℝ} (hε : 0 < ε) (hu : -1 ≤ u) :
    (1 + |u|) ^ 3 ≤
      (27 / beta ε + 9) *
        ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ := by
  have hb : 0 < beta ε := beta_pos hε
  have hnorm :
      beta ε ≤ ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ :=
    plusPolynomial_imaginary_norm_ge_beta hε hu
  by_cases hbounded : u ≤ 2
  · have habs : |u| ≤ 2 := by
      exact (abs_le).mpr ⟨by linarith, hbounded⟩
    have hcube : (1 + |u|) ^ 3 ≤ 27 := by
      have hbase : 1 + |u| ≤ (3 : ℝ) := by linarith
      have hpow := pow_le_pow_left₀
        (show 0 ≤ 1 + |u| by positivity) hbase 3
      norm_num at hpow ⊢
      exact hpow
    calc
      (1 + |u|) ^ 3 ≤ 27 := hcube
      _ = (27 / beta ε) * beta ε := by
        field_simp [hb.ne']
      _ ≤ (27 / beta ε) *
          ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ (27 / beta ε + 9) *
          ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ := by
        have hnonnegative :=
          norm_nonneg (plusPolynomial ε (Complex.I * (u : ℂ)))
        nlinarith
  · have hlarge : 2 < u := lt_of_not_ge hbounded
    have habs : |u| = u := abs_of_pos (by linarith)
    have hvalue :
        ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ =
          beta ε + (1 - u) ^ 2 * (1 + u) := by
      rw [plusPolynomial_imaginary, Complex.norm_real,
        Real.norm_eq_abs]
      apply abs_of_pos
      exact add_pos_of_pos_of_nonneg hb
        (mul_nonneg (sq_nonneg _) (by linarith))
    have hsq :
        (1 + u) ^ 2 ≤ 9 * (1 - u) ^ 2 := by
      have hfactor : 0 ≤ (2 * u - 1) * (u - 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hcube :
        (1 + u) ^ 3 ≤
          9 * ((1 - u) ^ 2 * (1 + u)) := by
      have hproduct := mul_le_mul_of_nonneg_right
        hsq (show 0 ≤ 1 + u by linarith)
      nlinarith
    rw [habs]
    calc
      (1 + u) ^ 3 ≤
          9 * ((1 - u) ^ 2 * (1 + u)) := hcube
      _ ≤ 9 * ‖plusPolynomial ε
          (Complex.I * (u : ℂ))‖ := by
        rw [hvalue]
        nlinarith
      _ ≤ (27 / beta ε + 9) *
          ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ := by
        have hnonnegative :=
          norm_nonneg (plusPolynomial ε (Complex.I * (u : ℂ)))
        have hcoefficient : 0 ≤ 27 / beta ε := by
          positivity
        nlinarith [mul_nonneg hcoefficient hnonnegative]

theorem minusPolynomial_imaginary_norm_ge_three_beta
    {ε u : ℝ} (hε : 0 < ε)
    (hu : 1 + ε / 4 ≤ u) :
    3 * beta ε ≤
      ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ := by
  have hb : 0 < beta ε := beta_pos hε
  have hone : 1 ≤ u := by linarith
  have hbeta : beta ε ≤ u - 1 := by
    unfold beta
    linarith
  have hsquare : (4 : ℝ) ≤ (1 + u) ^ 2 := by
    nlinarith [sq_nonneg (u - 1)]
  have hproduct :
      4 * beta ε ≤ (u - 1) * (1 + u) ^ 2 := by
    calc
      4 * beta ε = beta ε * 4 := by ring
      _ ≤ (u - 1) * (1 + u) ^ 2 :=
        mul_le_mul hbeta hsquare (by norm_num) (by linarith)
  have hnegative := minusPolynomial_imaginary_re_neg hε hu
  rw [minusPolynomial_imaginary, Complex.norm_real,
    Real.norm_eq_abs]
  have harg : beta ε + (1 - u) * (1 + u) ^ 2 < 0 := by
    rw [minusPolynomial_imaginary, Complex.ofReal_re]
      at hnegative
    exact hnegative
  rw [abs_of_neg harg]
  nlinarith

theorem minusPolynomial_imaginary_cubic_growth_le
    {ε u : ℝ} (hε : 0 < ε)
    (hu : 1 + ε / 4 ≤ u) :
    (1 + |u|) ^ 3 ≤
      (9 / beta ε + 6) *
        ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ := by
  have hb : 0 < beta ε := beta_pos hε
  have hone : 1 ≤ u := by linarith
  have hbeta : beta ε ≤ u - 1 := by
    unfold beta
    linarith
  have habs : |u| = u := abs_of_pos (by linarith)
  have hnorm := minusPolynomial_imaginary_norm_ge_three_beta
    hε hu
  by_cases hbounded : u ≤ 2
  · have hcube : (1 + |u|) ^ 3 ≤ 27 := by
      have hbase : 1 + |u| ≤ (3 : ℝ) := by
        rw [habs]
        linarith
      have hpow := pow_le_pow_left₀
        (show 0 ≤ 1 + |u| by positivity) hbase 3
      norm_num at hpow ⊢
      exact hpow
    calc
      (1 + |u|) ^ 3 ≤ 27 := hcube
      _ = (9 / beta ε) * (3 * beta ε) := by
        field_simp [hb.ne']; norm_num
      _ ≤ (9 / beta ε) *
          ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ (9 / beta ε + 6) *
          ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ := by
        have hnonnegative :=
          norm_nonneg (minusPolynomial ε
            (Complex.I * (u : ℂ)))
        nlinarith
  · have hlarge : 2 < u := lt_of_not_ge hbounded
    have hnegative := minusPolynomial_imaginary_re_neg hε hu
    have hvalue :
        ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ =
          (u - 1) * (1 + u) ^ 2 - beta ε := by
      rw [minusPolynomial_imaginary, Complex.norm_real,
        Real.norm_eq_abs]
      have harg : beta ε + (1 - u) * (1 + u) ^ 2 < 0 := by
        rw [minusPolynomial_imaginary, Complex.ofReal_re]
          at hnegative
        exact hnegative
      rw [abs_of_neg harg]
      ring
    have hsquare : (4 : ℝ) ≤ (1 + u) ^ 2 := by
      nlinarith [sq_nonneg (u - 1)]
    have hterm :
        2 * beta ε ≤ (u - 1) * (1 + u) ^ 2 := by
      calc
        2 * beta ε ≤ 4 * beta ε := by nlinarith
        _ = beta ε * 4 := by ring
        _ ≤ (u - 1) * (1 + u) ^ 2 :=
          mul_le_mul hbeta hsquare (by norm_num) (by linarith)
    have hlinear : 1 + u ≤ 3 * (u - 1) := by
      linarith
    have hcubic :
        (1 + u) ^ 3 ≤
          3 * ((u - 1) * (1 + u) ^ 2) := by
      have hproduct :=
        mul_le_mul_of_nonneg_right hlinear (sq_nonneg (1 + u))
      nlinarith
    rw [habs]
    calc
      (1 + u) ^ 3 ≤
          3 * ((u - 1) * (1 + u) ^ 2) := hcubic
      _ ≤ 6 * ‖minusPolynomial ε
          (Complex.I * (u : ℂ))‖ := by
        rw [hvalue]
        nlinarith
      _ ≤ (9 / beta ε + 6) *
          ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ := by
        have hnonnegative :=
          norm_nonneg (minusPolynomial ε
            (Complex.I * (u : ℂ)))
        have hcoefficient : 0 ≤ 9 / beta ε := by
          positivity
        nlinarith [mul_nonneg hcoefficient hnonnegative]

theorem saddle_complex_frequency_norm_le (T u : ℝ) :
    ‖(T : ℂ) + Complex.I * (u : ℂ)‖ ≤ |T| + |u| := by
  calc
    ‖(T : ℂ) + Complex.I * (u : ℂ)‖ ≤
        ‖(T : ℂ)‖ + ‖Complex.I * (u : ℂ)‖ :=
      norm_add_le _ _
    _ = |T| + |u| := by
      simp [Complex.norm_real, Real.norm_eq_abs]

theorem exists_plusPolynomial_uniform_norm_ratio
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ, -1 ≤ u → ∀ T : ℝ,
        ‖plusPolynomial ε
            ((T : ℂ) + Complex.I * (u : ℂ))‖ /
          ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
            C * (1 + |T| ^ 3) := by
  have hb : 0 < beta ε := beta_pos hε
  refine ⟨4 * (1 + beta ε) * (27 / beta ε + 9),
    by positivity, ?_⟩
  intro u hu T
  let z : ℂ := (T : ℂ) + Complex.I * (u : ℂ)
  let D : ℝ := ‖plusPolynomial ε (Complex.I * (u : ℂ))‖
  have hD : 0 < D :=
    lt_of_lt_of_le hb (plusPolynomial_imaginary_norm_ge_beta hε hu)
  have htriangle :
      1 + ‖z‖ ≤ (1 + |T|) * (1 + |u|) := by
    have hz := saddle_complex_frequency_norm_le T u
    change ‖z‖ ≤ |T| + |u| at hz
    nlinarith [mul_nonneg (abs_nonneg T) (abs_nonneg u)]
  have hpower :
      (1 + ‖z‖) ^ 3 ≤
        ((1 + |T|) * (1 + |u|)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) htriangle 3
  have hbase := norm_plusPolynomial_le ε z
  rw [abs_of_pos hb] at hbase
  have hfrequency := saddle_one_add_abs_cube_le T
  have hheight := plusPolynomial_imaginary_cubic_growth_le
    hε hu
  change ‖plusPolynomial ε z‖ / D ≤
    (4 * (1 + beta ε) * (27 / beta ε + 9)) *
      (1 + |T| ^ 3)
  apply (div_le_iff₀ hD).2
  calc
    ‖plusPolynomial ε z‖ ≤
        (1 + beta ε) * (1 + ‖z‖) ^ 3 := hbase
    _ ≤ (1 + beta ε) *
        ((1 + |T|) * (1 + |u|)) ^ 3 := by
      gcongr
    _ = (1 + beta ε) * (1 + |T|) ^ 3 *
        (1 + |u|) ^ 3 := by
      ring
    _ ≤ (1 + beta ε) *
        (4 * (1 + |T| ^ 3)) *
          ((27 / beta ε + 9) * D) := by
      gcongr
    _ = ((4 * (1 + beta ε) * (27 / beta ε + 9)) *
        (1 + |T| ^ 3)) * D := by
      ring

theorem exists_minusPolynomial_uniform_norm_ratio
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ, 1 + ε / 4 ≤ u → ∀ T : ℝ,
        ‖minusPolynomial ε
            ((T : ℂ) + Complex.I * (u : ℂ))‖ /
          ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
            C * (1 + |T| ^ 3) := by
  have hb : 0 < beta ε := beta_pos hε
  refine ⟨4 * (1 + beta ε) * (9 / beta ε + 6),
    by positivity, ?_⟩
  intro u hu T
  let z : ℂ := (T : ℂ) + Complex.I * (u : ℂ)
  let D : ℝ := ‖minusPolynomial ε (Complex.I * (u : ℂ))‖
  have hD : 0 < D := by
    have h := minusPolynomial_imaginary_norm_ge_three_beta
      hε hu
    change 3 * beta ε ≤ D at h
    nlinarith
  have htriangle :
      1 + ‖z‖ ≤ (1 + |T|) * (1 + |u|) := by
    have hz := saddle_complex_frequency_norm_le T u
    change ‖z‖ ≤ |T| + |u| at hz
    nlinarith [mul_nonneg (abs_nonneg T) (abs_nonneg u)]
  have hpower :
      (1 + ‖z‖) ^ 3 ≤
        ((1 + |T|) * (1 + |u|)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) htriangle 3
  have hbase := norm_minusPolynomial_le ε z
  rw [abs_of_pos hb] at hbase
  have hfrequency := saddle_one_add_abs_cube_le T
  have hheight := minusPolynomial_imaginary_cubic_growth_le
    hε hu
  change ‖minusPolynomial ε z‖ / D ≤
    (4 * (1 + beta ε) * (9 / beta ε + 6)) *
      (1 + |T| ^ 3)
  apply (div_le_iff₀ hD).2
  calc
    ‖minusPolynomial ε z‖ ≤
        (1 + beta ε) * (1 + ‖z‖) ^ 3 := hbase
    _ ≤ (1 + beta ε) *
        ((1 + |T|) * (1 + |u|)) ^ 3 := by
      gcongr
    _ = (1 + beta ε) * (1 + |T|) ^ 3 *
        (1 + |u|) ^ 3 := by
      ring
    _ ≤ (1 + beta ε) *
        (4 * (1 + |T| ^ 3)) *
          ((9 / beta ε + 6) * D) := by
      gcongr
    _ = ((4 * (1 + beta ε) * (9 / beta ε + 6)) *
        (1 + |T| ^ 3)) * D := by
      ring

theorem plusPolynomial_add_sub (ε : ℝ) (z w : ℂ) :
    plusPolynomial ε (z + w) - plusPolynomial ε z =
      w * (2 * z + Complex.I * (1 + 3 * z ^ 2)) +
        w ^ 2 * (1 + 3 * Complex.I * z) +
          Complex.I * w ^ 3 := by
  unfold plusPolynomial
  ring

theorem minusPolynomial_add_sub (ε : ℝ) (z w : ℂ) :
    minusPolynomial ε (z + w) - minusPolynomial ε z =
      w * (2 * z - Complex.I * (1 + 3 * z ^ 2)) +
        w ^ 2 * (1 - 3 * Complex.I * z) -
          Complex.I * w ^ 3 := by
  unfold minusPolynomial
  ring

theorem plusSaddleLinearCoefficient_norm_le (z : ℂ) :
    ‖2 * z + Complex.I * (1 + 3 * z ^ 2)‖ ≤
      3 * (1 + ‖z‖) ^ 2 := by
  have hinner :
      ‖(1 : ℂ) + 3 * z ^ 2‖ ≤ 1 + 3 * ‖z‖ ^ 2 := by
    calc
      ‖(1 : ℂ) + 3 * z ^ 2‖ ≤
          ‖(1 : ℂ)‖ + ‖(3 : ℂ) * z ^ 2‖ :=
        norm_add_le _ _
      _ = 1 + 3 * ‖z‖ ^ 2 := by
        simp [norm_pow]
  calc
    ‖2 * z + Complex.I * (1 + 3 * z ^ 2)‖ ≤
        ‖(2 : ℂ) * z‖ +
          ‖Complex.I * (1 + 3 * z ^ 2)‖ :=
      norm_add_le _ _
    _ = 2 * ‖z‖ + ‖(1 : ℂ) + 3 * z ^ 2‖ := by
      simp
    _ ≤ 2 * ‖z‖ + (1 + 3 * ‖z‖ ^ 2) := by
      gcongr
    _ ≤ 3 * (1 + ‖z‖) ^ 2 := by
      nlinarith [norm_nonneg z]

theorem minusSaddleLinearCoefficient_norm_le (z : ℂ) :
    ‖2 * z - Complex.I * (1 + 3 * z ^ 2)‖ ≤
      3 * (1 + ‖z‖) ^ 2 := by
  have hinner :
      ‖(1 : ℂ) + 3 * z ^ 2‖ ≤ 1 + 3 * ‖z‖ ^ 2 := by
    calc
      ‖(1 : ℂ) + 3 * z ^ 2‖ ≤
          ‖(1 : ℂ)‖ + ‖(3 : ℂ) * z ^ 2‖ :=
        norm_add_le _ _
      _ = 1 + 3 * ‖z‖ ^ 2 := by
        simp [norm_pow]
  calc
    ‖2 * z - Complex.I * (1 + 3 * z ^ 2)‖ ≤
        ‖(2 : ℂ) * z‖ +
          ‖Complex.I * (1 + 3 * z ^ 2)‖ :=
      norm_sub_le _ _
    _ = 2 * ‖z‖ + ‖(1 : ℂ) + 3 * z ^ 2‖ := by
      simp
    _ ≤ 2 * ‖z‖ + (1 + 3 * ‖z‖ ^ 2) := by
      gcongr
    _ ≤ 3 * (1 + ‖z‖) ^ 2 := by
      nlinarith [norm_nonneg z]

theorem plusSaddleQuadraticCoefficient_norm_le (z : ℂ) :
    ‖1 + 3 * Complex.I * z‖ ≤
      3 * (1 + ‖z‖) ^ 2 := by
  calc
    ‖1 + 3 * Complex.I * z‖ ≤
        ‖(1 : ℂ)‖ + ‖(3 : ℂ) * Complex.I * z‖ :=
      norm_add_le _ _
    _ = 1 + 3 * ‖z‖ := by
      simp
    _ ≤ 3 * (1 + ‖z‖) ^ 2 := by
      nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

theorem minusSaddleQuadraticCoefficient_norm_le (z : ℂ) :
    ‖1 - 3 * Complex.I * z‖ ≤
      3 * (1 + ‖z‖) ^ 2 := by
  calc
    ‖1 - 3 * Complex.I * z‖ ≤
        ‖(1 : ℂ)‖ + ‖(3 : ℂ) * Complex.I * z‖ :=
      norm_sub_le _ _
    _ = 1 + 3 * ‖z‖ := by
      simp
    _ ≤ 3 * (1 + ‖z‖) ^ 2 := by
      nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

theorem saddle_abs_sq_le_add_cube (T : ℝ) :
    |T| ^ 2 ≤ |T| + |T| ^ 3 := by
  have hfactor :
      0 ≤ |T| * (|T| - (1 / 2 : ℝ)) ^ 2 :=
    mul_nonneg (abs_nonneg T) (sq_nonneg _)
  nlinarith [abs_nonneg T]

theorem saddle_cubic_translation_norm_le
    (u T : ℝ) (A B C : ℂ)
    (hA : ‖A‖ ≤ 3 * (1 + |u|) ^ 2)
    (hB : ‖B‖ ≤ 3 * (1 + |u|) ^ 2)
    (hC : ‖C‖ ≤ 1) :
    ‖(T : ℂ) * A + (T : ℂ) ^ 2 * B +
        C * (T : ℂ) ^ 3‖ ≤
      9 * (1 + |u|) ^ 2 * (|T| + |T| ^ 3) := by
  let H : ℝ := (1 + |u|) ^ 2
  let S : ℝ := |T| + |T| ^ 3
  have hH : 1 ≤ H := by
    try dsimp [H]
    nlinarith [abs_nonneg u, sq_nonneg |u|]
  have hS : 0 ≤ S := by
    try dsimp [S]
    positivity
  have hT : |T| ≤ S := by
    try dsimp [S]
    nlinarith [pow_nonneg (abs_nonneg T) 3]
  have hT2 : |T| ^ 2 ≤ S := by
    exact saddle_abs_sq_le_add_cube T
  have hT3 : |T| ^ 3 ≤ S := by
    try dsimp [S]
    linarith [abs_nonneg T]
  have hfirst :
      ‖(T : ℂ) * A‖ ≤ |T| * (3 * H) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg T)
  have hsecond :
      ‖(T : ℂ) ^ 2 * B‖ ≤ |T| ^ 2 * (3 * H) := by
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hB
      (sq_nonneg |T|)
  have hthird :
      ‖C * (T : ℂ) ^ 3‖ ≤ |T| ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hC
      (pow_nonneg (abs_nonneg T) 3)]
  have hfirst' : |T| * (3 * H) ≤ 3 * H * S := by
    nlinarith [mul_le_mul_of_nonneg_left hT
      (show 0 ≤ 3 * H by positivity)]
  have hsecond' : |T| ^ 2 * (3 * H) ≤ 3 * H * S := by
    nlinarith [mul_le_mul_of_nonneg_left hT2
      (show 0 ≤ 3 * H by positivity)]
  have hthird' : |T| ^ 3 ≤ H * S := by
    have hraise : S ≤ H * S := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hH) hS]
    exact hT3.trans hraise
  calc
    ‖(T : ℂ) * A + (T : ℂ) ^ 2 * B +
        C * (T : ℂ) ^ 3‖ ≤
      ‖(T : ℂ) * A + (T : ℂ) ^ 2 * B‖ +
        ‖C * (T : ℂ) ^ 3‖ :=
      norm_add_le _ _
    _ ≤ (‖(T : ℂ) * A‖ + ‖(T : ℂ) ^ 2 * B‖) +
        ‖C * (T : ℂ) ^ 3‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (|T| * (3 * H) + |T| ^ 2 * (3 * H)) +
        |T| ^ 3 := by
      gcongr
    _ ≤ 9 * H * S := by
      nlinarith [mul_nonneg (show 0 ≤ H by positivity) hS]
    _ = 9 * (1 + |u|) ^ 2 * (|T| + |T| ^ 3) := by
      rfl

theorem plusPolynomial_translation_norm_le
    (ε u T : ℝ) :
    ‖plusPolynomial ε ((T : ℂ) + Complex.I * (u : ℂ)) -
        plusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
      9 * (1 + |u|) ^ 2 * (|T| + |T| ^ 3) := by
  let z : ℂ := Complex.I * (u : ℂ)
  have hz : ‖z‖ = |u| := by
    try dsimp [z]
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hA :
      ‖2 * z + Complex.I * (1 + 3 * z ^ 2)‖ ≤
        3 * (1 + |u|) ^ 2 := by
    simpa [hz] using! plusSaddleLinearCoefficient_norm_le z
  have hB :
      ‖1 + 3 * Complex.I * z‖ ≤
        3 * (1 + |u|) ^ 2 := by
    simpa [hz] using! plusSaddleQuadraticCoefficient_norm_le z
  have hidentity :
      plusPolynomial ε ((T : ℂ) + z) -
          plusPolynomial ε z =
        (T : ℂ) * (2 * z + Complex.I * (1 + 3 * z ^ 2)) +
          (T : ℂ) ^ 2 * (1 + 3 * Complex.I * z) +
            Complex.I * (T : ℂ) ^ 3 := by
    rw [add_comm (T : ℂ) z,
      plusPolynomial_add_sub]
  change
    ‖plusPolynomial ε ((T : ℂ) + z) -
        plusPolynomial ε z‖ ≤ _
  rw [hidentity]
  exact saddle_cubic_translation_norm_le u T
    (2 * z + Complex.I * (1 + 3 * z ^ 2))
    (1 + 3 * Complex.I * z) Complex.I
    hA hB (by simp)

theorem minusPolynomial_translation_norm_le
    (ε u T : ℝ) :
    ‖minusPolynomial ε ((T : ℂ) + Complex.I * (u : ℂ)) -
        minusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
      9 * (1 + |u|) ^ 2 * (|T| + |T| ^ 3) := by
  let z : ℂ := Complex.I * (u : ℂ)
  have hz : ‖z‖ = |u| := by
    try dsimp [z]
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hA :
      ‖2 * z - Complex.I * (1 + 3 * z ^ 2)‖ ≤
        3 * (1 + |u|) ^ 2 := by
    simpa [hz] using! minusSaddleLinearCoefficient_norm_le z
  have hB :
      ‖1 - 3 * Complex.I * z‖ ≤
        3 * (1 + |u|) ^ 2 := by
    simpa [hz] using! minusSaddleQuadraticCoefficient_norm_le z
  have hidentity :
      minusPolynomial ε ((T : ℂ) + z) -
          minusPolynomial ε z =
        (T : ℂ) * (2 * z - Complex.I * (1 + 3 * z ^ 2)) +
          (T : ℂ) ^ 2 * (1 - 3 * Complex.I * z) +
            (-Complex.I) * (T : ℂ) ^ 3 := by
    rw [add_comm (T : ℂ) z,
      minusPolynomial_add_sub]
    ring
  change
    ‖minusPolynomial ε ((T : ℂ) + z) -
        minusPolynomial ε z‖ ≤ _
  rw [hidentity]
  exact saddle_cubic_translation_norm_le u T
    (2 * z - Complex.I * (1 + 3 * z ^ 2))
    (1 - 3 * Complex.I * z) (-Complex.I)
    hA hB (by simp)

theorem exists_plusPolynomial_uniform_difference_ratio
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ, -1 ≤ u → ∀ T : ℝ,
        ‖plusPolynomial ε
              ((T : ℂ) + Complex.I * (u : ℂ)) -
            plusPolynomial ε (Complex.I * (u : ℂ))‖ /
          ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
            C * (|T| + |T| ^ 3) := by
  have hb : 0 < beta ε := beta_pos hε
  refine ⟨9 * (27 / beta ε + 9), by positivity, ?_⟩
  intro u hu T
  let D : ℝ := ‖plusPolynomial ε (Complex.I * (u : ℂ))‖
  let S : ℝ := |T| + |T| ^ 3
  have hD : 0 < D :=
    lt_of_lt_of_le hb (plusPolynomial_imaginary_norm_ge_beta hε hu)
  have hS : 0 ≤ S := by
    try dsimp [S]
    positivity
  have hsquare : (1 + |u|) ^ 2 ≤ (1 + |u|) ^ 3 := by
    have hfactor :
        0 ≤ |u| * (1 + |u|) ^ 2 :=
      mul_nonneg (abs_nonneg u) (sq_nonneg _)
    nlinarith
  have hgrowth := plusPolynomial_imaginary_cubic_growth_le
    hε hu
  have hquadratic :
      (1 + |u|) ^ 2 ≤ (27 / beta ε + 9) * D :=
    hsquare.trans hgrowth
  change
    ‖plusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ)) -
        plusPolynomial ε (Complex.I * (u : ℂ))‖ / D ≤
      (9 * (27 / beta ε + 9)) * S
  apply (div_le_iff₀ hD).2
  calc
    ‖plusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ)) -
        plusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
      9 * (1 + |u|) ^ 2 * S :=
        plusPolynomial_translation_norm_le ε u T
    _ ≤ 9 * ((27 / beta ε + 9) * D) * S := by
      gcongr
    _ = ((9 * (27 / beta ε + 9)) * S) * D := by
      ring

theorem exists_minusPolynomial_uniform_difference_ratio
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ, 1 + ε / 4 ≤ u → ∀ T : ℝ,
        ‖minusPolynomial ε
              ((T : ℂ) + Complex.I * (u : ℂ)) -
            minusPolynomial ε (Complex.I * (u : ℂ))‖ /
          ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
            C * (|T| + |T| ^ 3) := by
  have hb : 0 < beta ε := beta_pos hε
  refine ⟨9 * (9 / beta ε + 6), by positivity, ?_⟩
  intro u hu T
  let D : ℝ := ‖minusPolynomial ε (Complex.I * (u : ℂ))‖
  let S : ℝ := |T| + |T| ^ 3
  have hD : 0 < D := by
    have h := minusPolynomial_imaginary_norm_ge_three_beta
      hε hu
    change 3 * beta ε ≤ D at h
    nlinarith
  have hS : 0 ≤ S := by
    try dsimp [S]
    positivity
  have hsquare : (1 + |u|) ^ 2 ≤ (1 + |u|) ^ 3 := by
    have hfactor :
        0 ≤ |u| * (1 + |u|) ^ 2 :=
      mul_nonneg (abs_nonneg u) (sq_nonneg _)
    nlinarith
  have hgrowth := minusPolynomial_imaginary_cubic_growth_le
    hε hu
  have hquadratic :
      (1 + |u|) ^ 2 ≤ (9 / beta ε + 6) * D :=
    hsquare.trans hgrowth
  change
    ‖minusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ)) -
        minusPolynomial ε (Complex.I * (u : ℂ))‖ / D ≤
      (9 * (9 / beta ε + 6)) * S
  apply (div_le_iff₀ hD).2
  calc
    ‖minusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ)) -
        minusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
      9 * (1 + |u|) ^ 2 * S :=
        minusPolynomial_translation_norm_le ε u T
    _ ≤ 9 * ((9 / beta ε + 6) * D) * S := by
      gcongr
    _ = ((9 * (9 / beta ε + 6)) * S) * D := by
      ring

def upperNegativeHalfGammaArgument (N : ℕ) (s : ℝ) : ℂ :=
  -((N : ℂ) + (1 / 2 : ℂ)) -
    Complex.I * ((s / 2 : ℝ) : ℂ)

theorem upperNegativeHalfGammaArgument_ne_zero
    (N : ℕ) (s : ℝ) :
    upperNegativeHalfGammaArgument N s ≠ 0 := by
  intro hzero
  have hre := congrArg Complex.re hzero
  simp [upperNegativeHalfGammaArgument] at hre
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

theorem upperNegativeHalfGammaArgument_succ_add_one
    (N : ℕ) (s : ℝ) :
    upperNegativeHalfGammaArgument (N + 1) s + 1 =
      upperNegativeHalfGammaArgument N s := by
  unfold upperNegativeHalfGammaArgument
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem tendsto_upper_shortEndpoint_scaled :
    Tendsto (fun ε : ℝ => ε * shortEndpoint ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero
    (by norm_num : (0 : ℝ) < 1)
  simp only [Real.rpow_one] at hlog
  have hscaled := hlog.const_mul (-10 : ℝ)
  convert! hscaled using 1
  · ext ε
    unfold shortEndpoint
    rw [one_div, Real.log_inv]
    ring
  · norm_num

theorem tendsto_upper_one_add_shortEndpoint_scaled :
    Tendsto (fun ε : ℝ => ε * (1 + shortEndpoint ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hid : Tendsto (fun ε : ℝ => ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  convert! hid.add tendsto_upper_shortEndpoint_scaled using 1
  · ext ε
    ring
  · norm_num

theorem eventually_upper_shortMargin_positive :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ a ∈ Set.Icc (shortCutoff ε) (shortEndpoint ε),
        (1 / 2 : ℝ) ≤ shortMargin ε a := by
  have hscaled :
      Tendsto (fun ε : ℝ =>
        10 * (ε * (1 + shortEndpoint ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    convert! tendsto_upper_one_add_shortEndpoint_scaled.const_mul
      (10 : ℝ) using 1; norm_num
  have hsmall := hscaled.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [self_mem_nhdsWithin, hsmall]
    with ε hε hbound a ha
  change 0 < ε at hε
  unfold shortMargin
  have hcompare :
      ε * (1 + a) ≤ ε * (1 + shortEndpoint ε) :=
    mul_le_mul_of_nonneg_left (by linarith [ha.2]) hε.le
  change 10 * (ε * (1 + shortEndpoint ε)) < 1 / 2
    at hbound
  nlinarith

theorem eventually_upper_shellLocation_gt_shortEndpoint :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      shortEndpoint ε + 1 < shellLocation ε := by
  have hid : Tendsto (fun ε : ℝ => ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow :
      Tendsto (fun ε : ℝ =>
        ε ^ 2 * (ε * (1 + shortEndpoint ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using! (hid.pow 2).mul
      tendsto_upper_one_add_shortEndpoint_scaled
  have hsmall :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ε ^ 3 * (shortEndpoint ε + 1) < 1 := by
    have hevent := hpow.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hevent] with ε hε
    change ε ^ 2 * (ε * (1 + shortEndpoint ε)) < 1
      at hε
    nlinarith
  filter_upwards [self_mem_nhdsWithin, hsmall]
    with ε hε hbound
  change 0 < ε at hε
  have hcube : 0 < ε ^ 3 := pow_pos hε 3
  have hinv : ε ^ 3 * shellLocation ε = 1 := by
    unfold shellLocation
    field_simp [hε.ne']
  have hmul :
      ε ^ 3 * (shortEndpoint ε + 1) <
        ε ^ 3 * shellLocation ε := by
    rw [hinv]
    exact hbound
  nlinarith [hmul]

def upperShellShortCoefficient (ε : ℝ) : ℝ :=
  shortEndpoint ε + (shortCutoff ε)⁻¹

def upperShellMarginRatio (ε : ℝ) : ℝ :=
  5000 * upperShellShortCoefficient ε *
      Real.exp ((ε / 2) * shortEndpoint ε) /
    (shellWeight ε *
      Real.exp ((ε / 2) * shellLocation ε))

theorem upperShellMarginRatio_inv
    {x : ℝ} (hx : x ≠ 0) :
    upperShellMarginRatio x⁻¹ =
      5000 * (10 * Real.log x + x ^ 3) *
        Real.exp (-(x ^ 2) / 8) *
          Real.exp (5 * Real.log x / x) := by
  have hshort : shortEndpoint x⁻¹ = 10 * Real.log x := by
    simp [shortEndpoint]
  have hcutoff : (shortCutoff x⁻¹)⁻¹ = x ^ 3 := by
    simp [shortCutoff]
  have hlocation : shellLocation x⁻¹ = x ^ 3 := by
    simp [shellLocation]
  have hweight :
      shellWeight x⁻¹ = Real.exp (-(3 : ℝ) * x ^ 2 / 8) := by
    unfold shellWeight
    rw [hlocation]
    congr 1
    field_simp [hx]
  have hexp :
      Real.exp ((x⁻¹ / 2) * (10 * Real.log x)) /
          (Real.exp (-(3 : ℝ) * x ^ 2 / 8) *
            Real.exp ((x⁻¹ / 2) * x ^ 3)) =
        Real.exp (-(x ^ 2) / 8) *
          Real.exp (5 * Real.log x / x) := by
    rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    field_simp [hx]; ring
  unfold upperShellMarginRatio upperShellShortCoefficient
  rw [hshort, hcutoff, hlocation, hweight]
  calc
    5000 * (10 * Real.log x + x ^ 3) *
        Real.exp (x⁻¹ / 2 * (10 * Real.log x)) /
          (Real.exp (-(3 : ℝ) * x ^ 2 / 8) *
            Real.exp (x⁻¹ / 2 * x ^ 3)) =
      5000 * (10 * Real.log x + x ^ 3) *
        (Real.exp (x⁻¹ / 2 * (10 * Real.log x)) /
          (Real.exp (-(3 : ℝ) * x ^ 2 / 8) *
            Real.exp (x⁻¹ / 2 * x ^ 3))) := by ring
    _ = 5000 * (10 * Real.log x + x ^ 3) *
        (Real.exp (-(x ^ 2) / 8) *
          Real.exp (5 * Real.log x / x)) := by
      rw [hexp]
    _ = 5000 * (10 * Real.log x + x ^ 3) *
        Real.exp (-(x ^ 2) / 8) *
          Real.exp (5 * Real.log x / x) := by ring

theorem tendsto_upper_log_cubic_gaussian_atTop :
    Tendsto (fun x : ℝ =>
      (10 * Real.log x + x ^ 3) *
        Real.exp (-(x ^ 2) / 8))
      atTop (𝓝 (0 : ℝ)) := by
  have hupper :
      Tendsto (fun x : ℝ =>
        11 * ((x ^ 3 + 1) *
          Real.exp (-(x ^ 2) / 8)))
        atTop (𝓝 (0 : ℝ)) := by
    simpa using! tendsto_cubic_gaussian_atTop.const_mul (11 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have hcube : 0 ≤ x ^ 3 := by positivity
    exact mul_nonneg (by nlinarith) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlog := Real.log_le_sub_one_of_pos hxpos
    have hsquare : 0 ≤ x ^ 2 - 1 := by
      nlinarith [sq_nonneg (x - 1)]
    have hcube : x ≤ x ^ 3 := by
      nlinarith [mul_nonneg hxpos.le hsquare]
    have hfactor :
        10 * Real.log x + x ^ 3 ≤
          11 * (x ^ 3 + 1) := by
      nlinarith
    calc
      (10 * Real.log x + x ^ 3) *
          Real.exp (-(x ^ 2) / 8) ≤
        (11 * (x ^ 3 + 1)) *
          Real.exp (-(x ^ 2) / 8) :=
        mul_le_mul_of_nonneg_right hfactor
          (Real.exp_pos _).le
      _ = 11 * ((x ^ 3 + 1) *
          Real.exp (-(x ^ 2) / 8)) := by ring

theorem tendsto_upper_shell_log_correction_atTop :
    Tendsto (fun x : ℝ =>
      Real.exp (5 * Real.log x / x))
      atTop (𝓝 (1 : ℝ)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using!
      Real.tendsto_pow_log_div_mul_add_atTop
        1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hscaled : Tendsto (fun x : ℝ =>
      5 * Real.log x / x)
      atTop (𝓝 (0 : ℝ)) := by
    convert! hlog.const_mul (5 : ℝ) using 1
    · ext x
      ring
    · norm_num
  simpa using! hscaled.rexp

theorem tendsto_upperShellMarginRatio :
    Tendsto upperShellMarginRatio
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  apply tendsto_nhdsGT_zero_of_comp_inv_tendsto_atTop
  have hproduct :
      Tendsto (fun x : ℝ =>
        (5000 * ((10 * Real.log x + x ^ 3) *
          Real.exp (-(x ^ 2) / 8))) *
            Real.exp (5 * Real.log x / x))
        atTop (𝓝 (0 : ℝ)) := by
    simpa using!
      (tendsto_upper_log_cubic_gaussian_atTop.const_mul
        (5000 : ℝ)).mul
          tendsto_upper_shell_log_correction_atTop
  refine hproduct.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  rw [upperShellMarginRatio_inv hx]
  ring

theorem eventually_upper_shell_parameter_margin :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      upperShellShortCoefficient ε *
          Real.exp ((ε / 2) * shortEndpoint ε) ≤
        (1 / 5000 : ℝ) * shellWeight ε *
          Real.exp ((ε / 2) * shellLocation ε) := by
  have hratio := tendsto_upperShellMarginRatio.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hratio] with ε hε
  unfold upperShellMarginRatio at hε
  have hden :
      0 < shellWeight ε *
        Real.exp ((ε / 2) * shellLocation ε) :=
    mul_pos (shellWeight_pos ε) (Real.exp_pos _)
  have hscaled :
      5000 * upperShellShortCoefficient ε *
        Real.exp ((ε / 2) * shortEndpoint ε) <
          shellWeight ε *
            Real.exp ((ε / 2) * shellLocation ε) := by
    exact (div_lt_one hden).mp hε
  nlinarith

theorem upper_one_sub_cos_le_min (x : ℝ) :
    1 - Real.cos x ≤ min (x ^ 2 / 2) 2 := by
  apply le_min
  · nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  · nlinarith [Real.neg_one_le_cos x]

theorem upper_min_frequency_inverse_sq_le
    {a : ℝ} (ha : 0 < a) (T : ℝ) :
    min (T ^ 2) ((a ^ 2)⁻¹) ≤
      min (T ^ 2) 1 * (1 + (a ^ 2)⁻¹) := by
  have hinv : 0 ≤ (a ^ 2)⁻¹ := by positivity
  by_cases hsmall : T ^ 2 ≤ 1
  · rw [min_eq_left hsmall]
    have hmin := min_le_left (T ^ 2) ((a ^ 2)⁻¹)
    nlinarith [mul_nonneg (sq_nonneg T) hinv]
  · rw [min_eq_right (le_of_not_ge hsmall)]
    have hmin := min_le_right (T ^ 2) ((a ^ 2)⁻¹)
    nlinarith

def upperShortShellDamping (ε ℓ δ T : ℝ) : ℝ :=
  ℓ * ∫ a in shortCutoff ε..shortEndpoint ε,
    (-shortShellDensity ε a) *
      Real.cosh ((1 + δ) * a) *
        (1 - Real.cos (a * T))

theorem upper_shortShell_oscillation_div_sq_le
    {a : ℝ} (ha : 0 < a) (T : ℝ) :
    (1 - Real.cos (a * T)) / (2 * a ^ 2) ≤
      min (T ^ 2) ((a ^ 2)⁻¹) := by
  have hden : 0 < 2 * a ^ 2 := by positivity
  have hcos := upper_one_sub_cos_le_min (a * T)
  apply le_min
  · calc
      (1 - Real.cos (a * T)) / (2 * a ^ 2) ≤
          ((a * T) ^ 2 / 2) / (2 * a ^ 2) :=
        div_le_div_of_nonneg_right
          (hcos.trans (min_le_left _ _)) hden.le
      _ = T ^ 2 / 4 := by
        field_simp [ha.ne']; ring
      _ ≤ T ^ 2 := by
        nlinarith [sq_nonneg T]
  · calc
      (1 - Real.cos (a * T)) / (2 * a ^ 2) ≤
          2 / (2 * a ^ 2) :=
        div_le_div_of_nonneg_right
          (hcos.trans (min_le_right _ _)) hden.le
      _ = (a ^ 2)⁻¹ := by
        field_simp [ha.ne']

theorem upper_shortShellDensity_damping_le
    {ε δ a A : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ)
    (ha : 0 < a) (haA : a ≤ A)
    (hmargin : 0 ≤ shortMargin ε a)
    (T : ℝ) :
    (-shortShellDensity ε a) *
        Real.cosh ((1 + δ) * a) *
          (1 - Real.cos (a * T)) ≤
      Real.exp (δ * A) * min (T ^ 2) 1 *
        (1 + (a ^ 2)⁻¹) := by
  have hmarginone : shortMargin ε a ≤ 1 := by
    unfold shortMargin at hmargin ⊢
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1 + a by linarith)]
  have hnegativeexp : Real.exp (-2 * a) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hratio :
      Real.cosh ((1 + δ) * a) / Real.cosh a ≤
        Real.exp (δ * A) := by
    exact (cosh_ratio_upper ha.le hδ).trans
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left haA hδ))
  have hosc := upper_shortShell_oscillation_div_sq_le ha T
  have hosc_nonneg :
      0 ≤ (1 - Real.cos (a * T)) / (2 * a ^ 2) := by
    exact div_nonneg
      (sub_nonneg.mpr (Real.cos_le_one _))
      (by positivity)
  have hratio_scaled :
      shortMargin ε a * Real.exp (-2 * a) *
          (Real.cosh ((1 + δ) * a) / Real.cosh a) ≤
        shortMargin ε a * Real.exp (-2 * a) *
          Real.exp (δ * A) :=
    mul_le_mul_of_nonneg_left hratio
      (mul_nonneg hmargin (Real.exp_pos _).le)
  have hidentity :
      (-shortShellDensity ε a) *
          Real.cosh ((1 + δ) * a) *
            (1 - Real.cos (a * T)) =
        shortMargin ε a * Real.exp (-2 * a) *
          (Real.cosh ((1 + δ) * a) / Real.cosh a) *
            ((1 - Real.cos (a * T)) / (2 * a ^ 2)) := by
    unfold shortShellDensity
    field_simp [ha.ne', (Real.cosh_pos a).ne']
  rw [hidentity]
  calc
    shortMargin ε a * Real.exp (-2 * a) *
        (Real.cosh ((1 + δ) * a) / Real.cosh a) *
          ((1 - Real.cos (a * T)) / (2 * a ^ 2)) ≤
      (shortMargin ε a * Real.exp (-2 * a) *
        Real.exp (δ * A)) *
          ((1 - Real.cos (a * T)) / (2 * a ^ 2)) :=
      mul_le_mul_of_nonneg_right hratio_scaled hosc_nonneg
    _ ≤
      (1 : ℝ) * 1 * Real.exp (δ * A) *
        min (T ^ 2) ((a ^ 2)⁻¹) := by
      gcongr
    _ = Real.exp (δ * A) *
        min (T ^ 2) ((a ^ 2)⁻¹) := by ring
    _ ≤ Real.exp (δ * A) *
        (min (T ^ 2) 1 * (1 + (a ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (upper_min_frequency_inverse_sq_le ha T)
        (Real.exp_pos _).le
    _ = Real.exp (δ * A) * min (T ^ 2) 1 *
        (1 + (a ^ 2)⁻¹) := by ring

theorem upper_intervalIntegral_one_add_inv_sq
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1 + (x ^ 2)⁻¹) =
      b - a + a⁻¹ - b⁻¹ := by
  have hcont :
      ContinuousOn (fun x : ℝ => 1 + (x ^ 2)⁻¹)
        (Set.Icc a b) := by
    apply continuousOn_const.add
      ((continuous_id.pow 2).continuousOn.inv₀ ?_)
    intro x hx
    have hxpos : 0 < x := ha.trans_le hx.1
    exact (sq_pos_of_pos hxpos).ne'
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun y : ℝ => y - y⁻¹)
        (1 + (x ^ 2)⁻¹) x := by
    have hxpos : 0 < x := ha.trans_le hx.1
    convert! (hasDerivAt_id x).sub
      (hasDerivAt_inv hxpos.ne') using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hderiv x
      (by simpa [Set.uIcc_of_le hab] using! hx))
    (hcont.intervalIntegrable_of_Icc hab)]
  ring

theorem upperShortShellDamping_global_bound
    {ε ℓ δ T : ℝ}
    (hε : 0 < ε) (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Set.Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a) :
    upperShortShellDamping ε ℓ δ T ≤
      ℓ * upperShellShortCoefficient ε *
        Real.exp (δ * shortEndpoint ε) *
          min (T ^ 2) 1 := by
  let a₀ : ℝ := shortCutoff ε
  let A : ℝ := shortEndpoint ε
  let K : ℝ := Real.exp (δ * A) * min (T ^ 2) 1
  have ha₀ : 0 < a₀ := by
    try dsimp [a₀, shortCutoff]
    positivity
  have hA : 0 < A := ha₀.trans_le horder
  have hK : 0 ≤ K := by
    try dsimp [K]
    exact mul_nonneg (Real.exp_pos _).le
      (le_min (sq_nonneg T) (by norm_num))
  have hshort :
      ContinuousOn (shortShellDensity ε) (Set.Icc a₀ A) := by
    have hn : Continuous (fun a : ℝ =>
      shortMargin ε a * Real.exp (-2 * a)) := by
      unfold shortMargin
      fun_prop
    have hd : Continuous (fun a : ℝ =>
      2 * a ^ 2 * Real.cosh a) := by
      fun_prop
    unfold shortShellDensity
    apply (hn.continuousOn.div hd.continuousOn ?_).neg
    intro a ha
    have hapos : 0 < a := ha₀.trans_le ha.1
    exact
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hapos))
        (Real.cosh_pos a)).ne'
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh ((1 + δ) * a)) := by
    fun_prop
  have hosc : Continuous
      (fun a : ℝ => 1 - Real.cos (a * T)) := by
    fun_prop
  have hleft : ContinuousOn
      (fun a : ℝ =>
        (-shortShellDensity ε a) *
          Real.cosh ((1 + δ) * a) *
            (1 - Real.cos (a * T)))
        (Set.Icc a₀ A) :=
    (hshort.neg.mul hcosh.continuousOn).mul
      hosc.continuousOn
  have hinv : ContinuousOn
      (fun a : ℝ => (a ^ 2)⁻¹)
        (Set.Icc a₀ A) := by
    apply (continuous_id.pow 2).continuousOn.inv₀
    intro a ha
    have hapos : 0 < a := ha₀.trans_le ha.1
    exact (sq_pos_of_pos hapos).ne'
  have hright : ContinuousOn
      (fun a : ℝ => K * (1 + (a ^ 2)⁻¹))
        (Set.Icc a₀ A) :=
    continuousOn_const.mul
      (continuousOn_const.add hinv)
  have hpoint :
      ∀ a ∈ Set.Icc a₀ A,
        (-shortShellDensity ε a) *
            Real.cosh ((1 + δ) * a) *
              (1 - Real.cos (a * T)) ≤
          K * (1 + (a ^ 2)⁻¹) := by
    intro a ha
    have hapos : 0 < a := ha₀.trans_le ha.1
    exact upper_shortShellDensity_damping_le
      hε hδ hapos ha.2
      (hmargin a ha) T
  have hmono := intervalIntegral.integral_mono_on
    (μ := volume) horder
    (hleft.intervalIntegrable_of_Icc horder)
    (hright.intervalIntegrable_of_Icc horder)
    hpoint
  have hevaluate :
      (∫ a in a₀..A, K * (1 + (a ^ 2)⁻¹)) =
        K * (A - a₀ + a₀⁻¹ - A⁻¹) := by
    rw [intervalIntegral.integral_const_mul,
      upper_intervalIntegral_one_add_inv_sq ha₀ horder]
  rw [hevaluate] at hmono
  have hcoefficient :
      A - a₀ + a₀⁻¹ - A⁻¹ ≤ A + a₀⁻¹ := by
    have hAinv : 0 ≤ A⁻¹ := (inv_pos.mpr hA).le
    nlinarith
  change
    ℓ * (∫ a in a₀..A,
      (-shortShellDensity ε a) *
        Real.cosh ((1 + δ) * a) *
          (1 - Real.cos (a * T))) ≤
      ℓ * upperShellShortCoefficient ε *
        Real.exp (δ * A) * min (T ^ 2) 1
  calc
    ℓ * (∫ a in a₀..A,
        (-shortShellDensity ε a) *
          Real.cosh ((1 + δ) * a) *
            (1 - Real.cos (a * T))) ≤
        ℓ * (K * (A - a₀ + a₀⁻¹ - A⁻¹)) :=
      mul_le_mul_of_nonneg_left hmono hℓ
    _ ≤ ℓ * (K * (A + a₀⁻¹)) := by
      gcongr
    _ = ℓ * upperShellShortCoefficient ε *
        Real.exp (δ * A) * min (T ^ 2) 1 := by
      unfold upperShellShortCoefficient
      try dsimp [a₀, A, K]
      ring

theorem eventually_upper_shortCutoff_le_shortEndpoint :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      shortCutoff ε ≤ shortEndpoint ε := by
  have hlower := tendsto_shortCutoff.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hupper := tendsto_shortEndpoint.eventually_ge_atTop
    (1 : ℝ)
  filter_upwards [hlower, hupper] with ε hl hu
  linarith

theorem upper_shell_parameter_margin_propagate
    {ε δ : ℝ}
    (hδ : ε / 2 ≤ δ)
    (hseparation : shortEndpoint ε ≤ shellLocation ε)
    (hmargin :
      upperShellShortCoefficient ε *
          Real.exp ((ε / 2) * shortEndpoint ε) ≤
        (1 / 5000 : ℝ) * shellWeight ε *
          Real.exp ((ε / 2) * shellLocation ε)) :
    upperShellShortCoefficient ε *
        Real.exp (δ * shortEndpoint ε) ≤
      (1 / 5000 : ℝ) * shellWeight ε *
        Real.exp (δ * shellLocation ε) := by
  let q : ℝ := δ - ε / 2
  have hq : 0 ≤ q := by
    try dsimp [q]
    linarith
  have hexp :
      Real.exp (q * shortEndpoint ε) ≤
        Real.exp (q * shellLocation ε) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hseparation hq)
  have hfactor :
      0 ≤ (1 / 5000 : ℝ) * shellWeight ε *
        Real.exp ((ε / 2) * shellLocation ε) := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) (shellWeight_pos ε).le)
      (Real.exp_pos _).le
  calc
    upperShellShortCoefficient ε *
        Real.exp (δ * shortEndpoint ε) =
      (upperShellShortCoefficient ε *
        Real.exp ((ε / 2) * shortEndpoint ε)) *
          Real.exp (q * shortEndpoint ε) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      try dsimp [q]
      ring
    _ ≤ ((1 / 5000 : ℝ) * shellWeight ε *
        Real.exp ((ε / 2) * shellLocation ε)) *
          Real.exp (q * shortEndpoint ε) :=
      mul_le_mul_of_nonneg_right hmargin
        (Real.exp_pos _).le
    _ ≤ ((1 / 5000 : ℝ) * shellWeight ε *
        Real.exp ((ε / 2) * shellLocation ε)) *
          Real.exp (q * shellLocation ε) :=
      mul_le_mul_of_nonneg_left hexp hfactor
    _ = (1 / 5000 : ℝ) * shellWeight ε *
        Real.exp (δ * shellLocation ε) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      try dsimp [q]
      ring

theorem eventually_upper_shortShell_domination :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ ℓ : ℝ, 0 ≤ ℓ →
        ∀ δ : ℝ, ε / 2 ≤ δ →
          ∀ T : ℝ,
            upperShortShellDamping ε ℓ δ T ≤
              (1 / 100 : ℝ) *
                positiveShellDamping ε ℓ δ T := by
  filter_upwards
    [self_mem_nhdsWithin,
      eventually_upper_shortCutoff_le_shortEndpoint,
      eventually_upper_shortMargin_positive,
      eventually_upper_shellLocation_gt_shortEndpoint,
      eventually_upper_shell_parameter_margin]
    with ε hε horder hshortmargin hseparation hmargin
  change 0 < ε at hε
  intro ℓ hℓ δ hδ T
  have hδnonneg : 0 ≤ δ := by
    nlinarith
  have hshort :
      upperShortShellDamping ε ℓ δ T ≤
        ℓ * upperShellShortCoefficient ε *
          Real.exp (δ * shortEndpoint ε) *
            min (T ^ 2) 1 :=
    upperShortShellDamping_global_bound
      hε hℓ hδnonneg horder
      (fun a ha => by
        have h := hshortmargin a ha
        nlinarith)
  have hpropagate :=
    upper_shell_parameter_margin_propagate hδ
      (le_of_lt (by linarith [hseparation])) hmargin
  have hpositive :=
    positiveShellDamping_lower_bound
      (ε := ε) (ℓ := ℓ) (δ := δ) (T := T)
      hε hℓ hδnonneg
  have hfreq : 0 ≤ min (T ^ 2) 1 :=
    le_min (sq_nonneg T) (by norm_num)
  calc
    upperShortShellDamping ε ℓ δ T ≤
        ℓ * upperShellShortCoefficient ε *
          Real.exp (δ * shortEndpoint ε) *
            min (T ^ 2) 1 := hshort
    _ ≤ ℓ * ((1 / 5000 : ℝ) * shellWeight ε *
          Real.exp (δ * shellLocation ε)) *
            min (T ^ 2) 1 := by
      convert! mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpropagate hℓ)
          hfreq using 1; ring
    _ = (1 / 100 : ℝ) *
        (ℓ / 50 * shellWeight ε *
          Real.exp (δ * shellLocation ε) *
            min (T ^ 2) 1) := by
      ring
    _ ≤ (1 / 100 : ℝ) *
        positiveShellDamping ε ℓ δ T :=
      mul_le_mul_of_nonneg_left hpositive
        (by norm_num)

def upperPositiveShellVariance (ε δ : ℝ) : ℝ :=
  ∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * a ^ 2 *
      Real.cosh ((1 + δ) * a)

theorem upperPositiveShellVariance_bounds
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    (1 / 2 : ℝ) * (shellLocation ε) ^ 2 *
        shellWeight ε *
          Real.exp (δ * shellLocation ε) ≤
      upperPositiveShellVariance ε δ ∧
    upperPositiveShellVariance ε δ ≤
      (shellLocation ε + 1) ^ 2 *
        shellWeight ε *
          Real.exp (δ * (shellLocation ε + 1)) := by
  let B : ℝ := shellLocation ε
  let lo : ℝ := (1 / 2 : ℝ) * B ^ 2 *
    shellWeight ε * Real.exp (δ * B)
  let hi : ℝ := (B + 1) ^ 2 *
    shellWeight ε * Real.exp (δ * (B + 1))
  have hB : 0 ≤ B := by
    try dsimp [B, shellLocation]
    positivity
  have hQ : 0 < shellWeight ε := shellWeight_pos ε
  have horder : B ≤ B + 1 := by linarith
  have hcont : Continuous (fun a : ℝ =>
      positiveShellDensity ε a * a ^ 2 *
        Real.cosh ((1 + δ) * a)) := by
    have hdensity := positiveShellDensity_continuous ε
    fun_prop
  have hlopoint :
      ∀ a ∈ Set.Icc B (B + 1),
        lo ≤ positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + δ) * a) := by
    intro a ha
    have ha0 : 0 ≤ a := hB.trans ha.1
    have hsquare : B ^ 2 ≤ a ^ 2 := by
      exact pow_le_pow_left₀ hB ha.1 2
    have hratio :
        Real.exp (δ * B) / 2 ≤
          Real.cosh ((1 + δ) * a) /
            Real.cosh a := by
      calc
        Real.exp (δ * B) / 2 ≤
          Real.exp (δ * a) / 2 := by
            apply div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left ha.1 hδ))
              (by norm_num)
        _ ≤ Real.cosh ((1 + δ) * a) /
          Real.cosh a := cosh_ratio_lower ha0 hδ
    calc
      lo = shellWeight ε * B ^ 2 *
          (Real.exp (δ * B) / 2) := by
        try dsimp [lo]
        ring
      _ ≤ shellWeight ε * a ^ 2 *
          (Real.cosh ((1 + δ) * a) /
            Real.cosh a) := by
        gcongr
      _ = positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + δ) * a) := by
        unfold positiveShellDensity
        ring
  have hhipoint :
      ∀ a ∈ Set.Icc B (B + 1),
        positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + δ) * a) ≤ hi := by
    intro a ha
    have ha0 : 0 ≤ a := hB.trans ha.1
    have hsquare : a ^ 2 ≤ (B + 1) ^ 2 := by
      exact pow_le_pow_left₀ ha0 ha.2 2
    have hratio :
        Real.cosh ((1 + δ) * a) /
          Real.cosh a ≤
            Real.exp (δ * (B + 1)) :=
      (cosh_ratio_upper ha0 hδ).trans
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ha.2 hδ))
    calc
      positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + δ) * a) =
        shellWeight ε * a ^ 2 *
          (Real.cosh ((1 + δ) * a) /
            Real.cosh a) := by
        unfold positiveShellDensity
        ring
      _ ≤ shellWeight ε * (B + 1) ^ 2 *
          Real.exp (δ * (B + 1)) := by
        gcongr
      _ = hi := by
        try dsimp [hi]
        ring
  have hlower := intervalIntegral.integral_mono_on
    (μ := volume) horder
    ((continuous_const : Continuous
      (fun _ : ℝ => lo)).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)
    hlopoint
  have hupper := intervalIntegral.integral_mono_on
    (μ := volume) horder
    (hcont.intervalIntegrable _ _)
    ((continuous_const : Continuous
      (fun _ : ℝ => hi)).intervalIntegrable _ _)
    hhipoint
  change lo ≤ upperPositiveShellVariance ε δ ∧
    upperPositiveShellVariance ε δ ≤ hi
  constructor
  · simpa [upperPositiveShellVariance, B] using! hlower
  · simpa [upperPositiveShellVariance, B] using! hupper

def upperShortShellVariance (ε δ : ℝ) : ℝ :=
  ∫ a in shortCutoff ε..shortEndpoint ε,
    (-shortShellDensity ε a) * a ^ 2 *
      Real.cosh ((1 + δ) * a)

theorem upper_shortShellDensity_variance_le
    {ε δ a A : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ)
    (ha : 0 < a) (haA : a ≤ A) :
    (-shortShellDensity ε a) * a ^ 2 *
        Real.cosh ((1 + δ) * a) ≤
      (1 / 2 : ℝ) * Real.exp (δ * A) := by
  have hmargin : shortMargin ε a ≤ 1 := by
    unfold shortMargin
    nlinarith [mul_nonneg hε.le
      (show 0 ≤ 1 + a by linarith)]
  have hexp : Real.exp (-2 * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hratio :
      Real.cosh ((1 + δ) * a) / Real.cosh a ≤
        Real.exp (δ * A) :=
    (cosh_ratio_upper ha.le hδ).trans
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left haA hδ))
  have hidentity :
      (-shortShellDensity ε a) * a ^ 2 *
        Real.cosh ((1 + δ) * a) =
          (1 / 2 : ℝ) * shortMargin ε a *
            Real.exp (-2 * a) *
              (Real.cosh ((1 + δ) * a) /
                Real.cosh a) := by
    unfold shortShellDensity
    field_simp [ha.ne', (Real.cosh_pos a).ne']
  rw [hidentity]
  calc
    (1 / 2 : ℝ) * shortMargin ε a *
        Real.exp (-2 * a) *
          (Real.cosh ((1 + δ) * a) /
            Real.cosh a) ≤
      (1 / 2 : ℝ) * 1 * 1 *
        Real.exp (δ * A) := by
      gcongr
    _ = (1 / 2 : ℝ) * Real.exp (δ * A) := by
      ring

theorem upperShortShellVariance_global_bound
    {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    upperShortShellVariance ε δ ≤
      (1 / 2 : ℝ) * upperShellShortCoefficient ε *
        Real.exp (δ * shortEndpoint ε) := by
  let a₀ : ℝ := shortCutoff ε
  let A : ℝ := shortEndpoint ε
  let K : ℝ := (1 / 2 : ℝ) * Real.exp (δ * A)
  have ha₀ : 0 < a₀ := by
    try dsimp [a₀, shortCutoff]
    positivity
  have hA : 0 < A := ha₀.trans_le horder
  have hK : 0 ≤ K := by
    try dsimp [K]
    positivity
  have hshort :
      ContinuousOn (shortShellDensity ε) (Set.Icc a₀ A) := by
    have hn : Continuous (fun a : ℝ =>
      shortMargin ε a * Real.exp (-2 * a)) := by
      unfold shortMargin
      fun_prop
    have hd : Continuous (fun a : ℝ =>
      2 * a ^ 2 * Real.cosh a) := by
      fun_prop
    unfold shortShellDensity
    apply (hn.continuousOn.div hd.continuousOn ?_).neg
    intro a ha
    have hapos : 0 < a := ha₀.trans_le ha.1
    positivity
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh ((1 + δ) * a)) := by
    fun_prop
  have hleft : ContinuousOn
      (fun a : ℝ =>
        (-shortShellDensity ε a) * a ^ 2 *
          Real.cosh ((1 + δ) * a))
        (Set.Icc a₀ A) :=
    (hshort.neg.mul
      (continuous_id.pow 2).continuousOn).mul
        hcosh.continuousOn
  have hpoint :
      ∀ a ∈ Set.Icc a₀ A,
        (-shortShellDensity ε a) * a ^ 2 *
          Real.cosh ((1 + δ) * a) ≤ K := by
    intro a ha
    exact upper_shortShellDensity_variance_le hε hδ
      (ha₀.trans_le ha.1) ha.2
  have hmono := intervalIntegral.integral_mono_on
    (μ := volume) horder
    (hleft.intervalIntegrable_of_Icc horder)
    ((continuous_const : Continuous
      (fun _ : ℝ => K)).intervalIntegrable _ _)
    hpoint
  have hinv : 0 ≤ a₀⁻¹ := (inv_pos.mpr ha₀).le
  change
    (∫ a in a₀..A,
      (-shortShellDensity ε a) * a ^ 2 *
        Real.cosh ((1 + δ) * a)) ≤
      (1 / 2 : ℝ) * upperShellShortCoefficient ε *
        Real.exp (δ * A)
  calc
    (∫ a in a₀..A,
      (-shortShellDensity ε a) * a ^ 2 *
        Real.cosh ((1 + δ) * a)) ≤
      (A - a₀) * K := by
        simpa using! hmono
    _ ≤ (A + a₀⁻¹) * K := by
      apply mul_le_mul_of_nonneg_right _ hK
      nlinarith
    _ = (1 / 2 : ℝ) * upperShellShortCoefficient ε *
        Real.exp (δ * A) := by
      unfold upperShellShortCoefficient
      try dsimp [A, a₀, K]
      ring

theorem upperShortShellVariance_nonneg
    {ε δ : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Set.Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a) :
    0 ≤ upperShortShellVariance ε δ := by
  unfold upperShortShellVariance
  apply intervalIntegral.integral_nonneg horder
  intro a ha
  have ha₀ : 0 < shortCutoff ε := by
    unfold shortCutoff
    positivity
  have hapos : 0 < a := ha₀.trans_le ha.1
  have hdensity : 0 ≤ -shortShellDensity ε a := by
    unfold shortShellDensity
    have hn : 0 ≤ shortMargin ε a * Real.exp (-2 * a) :=
      mul_nonneg (hmargin a ha) (Real.exp_pos _).le
    have hd : 0 < 2 * a ^ 2 * Real.cosh a := by
      positivity
    simpa using! div_nonneg hn hd.le
  exact mul_nonneg
    (mul_nonneg hdensity (sq_nonneg a))
    (Real.cosh_pos _).le

theorem upper_shellLocation_one_le
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    1 ≤ shellLocation ε := by
  have hinv : 1 ≤ ε⁻¹ :=
    (one_le_inv₀ hε).mpr hεone
  unfold shellLocation
  convert! pow_le_pow_left₀
    (show (0 : ℝ) ≤ 1 by norm_num) hinv 3 using 1; norm_num

theorem eventually_upper_shortShellVariance_domination :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ δ : ℝ, ε / 2 ≤ δ →
        upperShortShellVariance ε δ ≤
          (1 / 100 : ℝ) *
            upperPositiveShellVariance ε δ := by
  have hsmall :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards
    [self_mem_nhdsWithin, hsmall,
      eventually_upper_shortCutoff_le_shortEndpoint,
      eventually_upper_shellLocation_gt_shortEndpoint,
      eventually_upper_shell_parameter_margin]
    with ε hε hεone horder hseparation hmargin
  change 0 < ε at hε
  intro δ hδ
  have hδnonneg : 0 ≤ δ := by
    nlinarith
  have hB : 1 ≤ shellLocation ε :=
    upper_shellLocation_one_le hε hεone.le
  have hBsq : 1 ≤ (shellLocation ε) ^ 2 := by
    nlinarith [sq_nonneg (shellLocation ε - 1)]
  have hpropagate :=
    upper_shell_parameter_margin_propagate
      hδ (by linarith [hseparation]) hmargin
  have hvariance :=
    upperShortShellVariance_global_bound
      hε hδnonneg horder
  have hpositive :=
    (upperPositiveShellVariance_bounds hε hδnonneg).1
  have hqexp :
      0 ≤ shellWeight ε *
        Real.exp (δ * shellLocation ε) :=
    mul_nonneg (shellWeight_pos ε).le
      (Real.exp_pos _).le
  calc
    upperShortShellVariance ε δ ≤
      (1 / 2 : ℝ) * upperShellShortCoefficient ε *
        Real.exp (δ * shortEndpoint ε) := hvariance
    _ ≤ (1 / 2 : ℝ) *
        ((1 / 5000 : ℝ) * shellWeight ε *
          Real.exp (δ * shellLocation ε)) := by
      convert! mul_le_mul_of_nonneg_left
        hpropagate (by norm_num : (0 : ℝ) ≤ 1 / 2)
        using 1; ring
    _ ≤ (1 / 100 : ℝ) *
        ((1 / 2 : ℝ) * (shellLocation ε) ^ 2 *
          shellWeight ε *
            Real.exp (δ * shellLocation ε)) := by
      have hscaled :=
        mul_le_mul_of_nonneg_right hBsq hqexp
      nlinarith
    _ ≤ (1 / 100 : ℝ) *
        upperPositiveShellVariance ε δ :=
      mul_le_mul_of_nonneg_left hpositive
        (by norm_num)

def upperNetShellVariance (ε δ : ℝ) : ℝ :=
  upperPositiveShellVariance ε δ -
    upperShortShellVariance ε δ

theorem eventually_upper_netShellVariance_bounds :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ δ : ℝ, ε / 2 ≤ δ →
        (99 / 100 : ℝ) *
            upperPositiveShellVariance ε δ ≤
          upperNetShellVariance ε δ ∧
        upperNetShellVariance ε δ ≤
          upperPositiveShellVariance ε δ := by
  filter_upwards
    [self_mem_nhdsWithin,
      eventually_upper_shortCutoff_le_shortEndpoint,
      eventually_upper_shortMargin_positive,
      eventually_upper_shortShellVariance_domination]
    with ε hε horder hmargin hdom
  change 0 < ε at hε
  intro δ hδ
  have hnonneg := upperShortShellVariance_nonneg
    (δ := δ) hε horder
    (fun a ha => by
      have h := hmargin a ha
      nlinarith)
  have hupper := hdom δ hδ
  unfold upperNetShellVariance
  constructor <;> nlinarith

def upperPositiveShellThirdMoment (ε δ : ℝ) : ℝ :=
  ∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * a ^ 3 *
      Real.cosh ((1 + δ) * a)

theorem upperPositiveShellThirdMoment_le
    {ε δ : ℝ} (hε : 0 < ε) :
    upperPositiveShellThirdMoment ε δ ≤
      (shellLocation ε + 1) *
        upperPositiveShellVariance ε δ := by
  let B : ℝ := shellLocation ε
  have hB : 0 ≤ B := by
    try dsimp [B, shellLocation]
    positivity
  have horder : B ≤ B + 1 := by
    linarith
  have hdensity := positiveShellDensity_continuous ε
  have hbase : Continuous (fun a : ℝ =>
      positiveShellDensity ε a * a ^ 2 *
        Real.cosh ((1 + δ) * a)) := by
    fun_prop
  have hthird : Continuous (fun a : ℝ =>
      positiveShellDensity ε a * a ^ 3 *
        Real.cosh ((1 + δ) * a)) := by
    fun_prop
  have hright : Continuous (fun a : ℝ =>
      (B + 1) *
        (positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + δ) * a))) :=
    continuous_const.mul hbase
  have hpoint :
      ∀ a ∈ Set.Icc B (B + 1),
        positiveShellDensity ε a * a ^ 3 *
            Real.cosh ((1 + δ) * a) ≤
          (B + 1) *
            (positiveShellDensity ε a * a ^ 2 *
              Real.cosh ((1 + δ) * a)) := by
    intro a ha
    have hdensitynonneg : 0 ≤ positiveShellDensity ε a := by
      unfold positiveShellDensity
      exact div_nonneg (shellWeight_pos ε).le
        (Real.cosh_pos a).le
    have hbasenonneg :
        0 ≤ positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + δ) * a) :=
      mul_nonneg
        (mul_nonneg hdensitynonneg (sq_nonneg a))
        (Real.cosh_pos _).le
    calc
      positiveShellDensity ε a * a ^ 3 *
          Real.cosh ((1 + δ) * a) =
        a * (positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + δ) * a)) := by
            ring
      _ ≤ (B + 1) *
          (positiveShellDensity ε a * a ^ 2 *
            Real.cosh ((1 + δ) * a)) :=
        mul_le_mul_of_nonneg_right ha.2 hbasenonneg
  have hmono := intervalIntegral.integral_mono_on
    (μ := volume) horder
    (hthird.intervalIntegrable _ _)
    (hright.intervalIntegrable _ _)
    hpoint
  simpa [upperPositiveShellThirdMoment,
    upperPositiveShellVariance, B,
    intervalIntegral.integral_const_mul] using! hmono

def upperShortShellThirdMoment (ε δ : ℝ) : ℝ :=
  ∫ a in shortCutoff ε..shortEndpoint ε,
    (-shortShellDensity ε a) * a ^ 3 *
      Real.cosh ((1 + δ) * a)

theorem upperShortShellThirdMoment_le
    {ε δ : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Set.Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a) :
    upperShortShellThirdMoment ε δ ≤
      shortEndpoint ε * upperShortShellVariance ε δ := by
  let a₀ : ℝ := shortCutoff ε
  let A : ℝ := shortEndpoint ε
  have ha₀ : 0 < a₀ := by
    try dsimp [a₀, shortCutoff]
    positivity
  have hshort :
      ContinuousOn (shortShellDensity ε) (Set.Icc a₀ A) := by
    have hn : Continuous (fun a : ℝ =>
      shortMargin ε a * Real.exp (-2 * a)) := by
      unfold shortMargin
      fun_prop
    have hd : Continuous (fun a : ℝ =>
      2 * a ^ 2 * Real.cosh a) := by
      fun_prop
    unfold shortShellDensity
    apply (hn.continuousOn.div hd.continuousOn ?_).neg
    intro a ha
    have hapos : 0 < a := ha₀.trans_le ha.1
    positivity
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh ((1 + δ) * a)) := by
    fun_prop
  have hbase : ContinuousOn (fun a : ℝ =>
      (-shortShellDensity ε a) * a ^ 2 *
        Real.cosh ((1 + δ) * a)) (Set.Icc a₀ A) :=
    (hshort.neg.mul
      (continuous_id.pow 2).continuousOn).mul
        hcosh.continuousOn
  have hthird : ContinuousOn (fun a : ℝ =>
      (-shortShellDensity ε a) * a ^ 3 *
        Real.cosh ((1 + δ) * a)) (Set.Icc a₀ A) :=
    (hshort.neg.mul
      (continuous_id.pow 3).continuousOn).mul
        hcosh.continuousOn
  have hright : ContinuousOn (fun a : ℝ =>
      A * ((-shortShellDensity ε a) * a ^ 2 *
        Real.cosh ((1 + δ) * a))) (Set.Icc a₀ A) :=
    continuousOn_const.mul hbase
  have hpoint :
      ∀ a ∈ Set.Icc a₀ A,
        (-shortShellDensity ε a) * a ^ 3 *
            Real.cosh ((1 + δ) * a) ≤
          A * ((-shortShellDensity ε a) * a ^ 2 *
            Real.cosh ((1 + δ) * a)) := by
    intro a ha
    have hapos : 0 < a := ha₀.trans_le ha.1
    have hmargin' : 0 ≤ shortMargin ε a := by
      apply hmargin
      exact ha
    have hdensity : 0 ≤ -shortShellDensity ε a := by
      unfold shortShellDensity
      have hn : 0 ≤ shortMargin ε a * Real.exp (-2 * a) :=
        mul_nonneg hmargin' (Real.exp_pos _).le
      have hd : 0 < 2 * a ^ 2 * Real.cosh a := by
        positivity
      simpa using! div_nonneg hn hd.le
    have hbasenonneg :
        0 ≤ (-shortShellDensity ε a) * a ^ 2 *
          Real.cosh ((1 + δ) * a) :=
      mul_nonneg
        (mul_nonneg hdensity (sq_nonneg a))
        (Real.cosh_pos _).le
    calc
      (-shortShellDensity ε a) * a ^ 3 *
          Real.cosh ((1 + δ) * a) =
        a * ((-shortShellDensity ε a) * a ^ 2 *
          Real.cosh ((1 + δ) * a)) := by
            ring
      _ ≤ A *
          ((-shortShellDensity ε a) * a ^ 2 *
            Real.cosh ((1 + δ) * a)) :=
        mul_le_mul_of_nonneg_right ha.2 hbasenonneg
  have hmono := intervalIntegral.integral_mono_on
    (μ := volume) horder
    (hthird.intervalIntegrable_of_Icc horder)
    (hright.intervalIntegrable_of_Icc horder)
    hpoint
  simpa [upperShortShellThirdMoment,
    upperShortShellVariance, a₀, A,
    intervalIntegral.integral_const_mul] using! hmono

theorem eventually_upper_shortShellThirdMoment_domination :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ δ : ℝ, ε / 2 ≤ δ →
        upperShortShellThirdMoment ε δ ≤
          (shortEndpoint ε / 100) *
            upperPositiveShellVariance ε δ := by
  filter_upwards
    [self_mem_nhdsWithin,
      eventually_upper_shortCutoff_le_shortEndpoint,
      eventually_upper_shortMargin_positive,
      eventually_upper_shortShellVariance_domination]
    with ε hε horder hmargin hdom
  change 0 < ε at hε
  intro δ hδ
  have ha₀ : 0 < shortCutoff ε := by
    unfold shortCutoff
    positivity
  have hA : 0 ≤ shortEndpoint ε :=
    (ha₀.trans_le horder).le
  have hthird := upperShortShellThirdMoment_le
    (δ := δ) hε horder
    (fun a ha => by
      have h := hmargin a ha
      linarith)
  calc
    upperShortShellThirdMoment ε δ ≤
      shortEndpoint ε * upperShortShellVariance ε δ := hthird
    _ ≤ shortEndpoint ε *
      ((1 / 100 : ℝ) *
        upperPositiveShellVariance ε δ) :=
      mul_le_mul_of_nonneg_left (hdom δ hδ) hA
    _ = (shortEndpoint ε / 100) *
      upperPositiveShellVariance ε δ := by
        ring

def upperNetShellThirdMoment (ε δ : ℝ) : ℝ :=
  upperPositiveShellThirdMoment ε δ +
    upperShortShellThirdMoment ε δ

theorem eventually_upper_netShellThirdMoment_bound :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ δ : ℝ, ε / 2 ≤ δ →
        upperNetShellThirdMoment ε δ ≤
          (shellLocation ε + 1 + shortEndpoint ε / 100) *
            upperPositiveShellVariance ε δ := by
  filter_upwards
    [self_mem_nhdsWithin,
      eventually_upper_shortShellThirdMoment_domination]
    with ε hε hshort
  change 0 < ε at hε
  intro δ hδ
  have hpositive := upperPositiveShellThirdMoment_le
    (δ := δ) hε
  have hnegative := hshort δ hδ
  unfold upperNetShellThirdMoment
  nlinarith

theorem upper_inv_one_sub_exp_neg_bounds
    {x : ℝ} (hx : 0 < x) :
    x⁻¹ ≤ (1 - Real.exp (-x))⁻¹ ∧
      (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have hden : 0 < 1 - Real.exp (-x) := by
    have he : Real.exp (-x) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hlower : 1 - Real.exp (-x) ≤ x := by
    nlinarith [Real.add_one_le_exp (-x)]
  have hplus : 0 < 1 + x := by
    linarith
  have hexp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos x) hplus).2
    nlinarith [Real.add_one_le_exp x]
  constructor
  · exact (inv_le_inv₀ hx hden).2 hlower
  · have hgoal :
        1 / (1 - Real.exp (-x)) ≤ 1 + x⁻¹ := by
      apply (div_le_iff₀ hden).2
      have hfactor : 0 ≤ 1 + x⁻¹ := by
        positivity
      calc
        (1 : ℝ) =
            (1 + x⁻¹) * (1 - (1 + x)⁻¹) := by
              field_simp [hx.ne', hplus.ne']; ring
        _ ≤ (1 + x⁻¹) * (1 - Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub_left hexp 1) hfactor
    simpa [one_div] using! hgoal

def upperGammaMeasureDensity (ℓ η a : ℝ) : ℝ :=
  Real.exp (-η * a) /
    (a * (1 - Real.exp (-(2 * a / ℓ))))

theorem upper_laplace_monomial_integrable
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    IntegrableOn
      (fun a : ℝ => a ^ k * Real.exp (-η * a))
      (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (k : ℝ)) (b := η)
    (by exact_mod_cast (show (-(1 : ℤ) < (k : ℤ)) by omega))
    (by norm_num) hη
  apply h.congr_fun _ measurableSet_Ioi
  intro a ha
  simp [Real.rpow_natCast]

theorem upper_laplace_monomial_integral
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    (∫ a : ℝ in Set.Ioi 0,
      a ^ k * Real.exp (-η * a)) =
        (k.factorial : ℝ) / η ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by
    positivity
  calc
    (∫ a : ℝ in Set.Ioi 0,
      a ^ k * Real.exp (-η * a)) =
        ∫ a : ℝ in Set.Ioi 0,
          a ^ ((k : ℝ) + 1 - 1) *
            Real.exp (-(η * a)) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro a ha
              change a ^ k * Real.exp (-η * a) =
                a ^ ((k : ℝ) + 1 - 1) *
                  Real.exp (-(η * a))
              rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring,
                Real.rpow_natCast]
              congr 1
              ring_nf
    _ = (1 / η) ^ ((k : ℝ) + 1) *
          Real.Gamma ((k : ℝ) + 1) :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi hk hη
    _ = (k.factorial : ℝ) / η ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by
        norm_num, Real.rpow_natCast]
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by
        push_cast; ring, Real.Gamma_nat_eq_factorial]
      simp [inv_pow, div_eq_mul_inv, mul_comm]

theorem upperGammaVarianceDensity_pointwise_bounds
    {ℓ η a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    (ℓ / 2) * Real.exp (-η * a) ≤
      a ^ 2 * upperGammaMeasureDensity ℓ η a ∧
    a ^ 2 * upperGammaMeasureDensity ℓ η a ≤
      (a + ℓ / 2) * Real.exp (-η * a) := by
  let x : ℝ := 2 * a / ℓ
  have hx : 0 < x := by
    try dsimp [x]
    positivity
  have hkernel := upper_inv_one_sub_exp_neg_bounds hx
  have hden : 0 < 1 - Real.exp (-x) := by
    have he : Real.exp (-x) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hfactor : 0 ≤ a * Real.exp (-η * a) := by
    positivity
  have hidentity :
      a ^ 2 * upperGammaMeasureDensity ℓ η a =
        a * Real.exp (-η * a) *
          (1 - Real.exp (-x))⁻¹ := by
    unfold upperGammaMeasureDensity
    try dsimp [x]
    field_simp [ha.ne', hℓ.ne', hden.ne']
  constructor
  · calc
      (ℓ / 2) * Real.exp (-η * a) =
          a * Real.exp (-η * a) * x⁻¹ := by
            try dsimp [x]
            field_simp [ha.ne', hℓ.ne']
      _ ≤ a * Real.exp (-η * a) *
          (1 - Real.exp (-x))⁻¹ :=
        mul_le_mul_of_nonneg_left hkernel.1 hfactor
      _ = a ^ 2 * upperGammaMeasureDensity ℓ η a :=
        hidentity.symm
  · calc
      a ^ 2 * upperGammaMeasureDensity ℓ η a =
          a * Real.exp (-η * a) *
            (1 - Real.exp (-x))⁻¹ := hidentity
      _ ≤ a * Real.exp (-η * a) * (1 + x⁻¹) :=
        mul_le_mul_of_nonneg_left hkernel.2 hfactor
      _ = (a + ℓ / 2) * Real.exp (-η * a) := by
        try dsimp [x]
        field_simp [ha.ne', hℓ.ne']

theorem upperGammaThirdMomentDensity_pointwise_bounds
    {ℓ η a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    (ℓ / 2) * a * Real.exp (-η * a) ≤
      a ^ 3 * upperGammaMeasureDensity ℓ η a ∧
    a ^ 3 * upperGammaMeasureDensity ℓ η a ≤
      (a ^ 2 + (ℓ / 2) * a) *
        Real.exp (-η * a) := by
  obtain ⟨hlower, hupper⟩ :=
    upperGammaVarianceDensity_pointwise_bounds
      (η := η) hℓ ha
  have hlow := mul_le_mul_of_nonneg_left hlower ha.le
  have hupp := mul_le_mul_of_nonneg_left hupper ha.le
  constructor <;> nlinarith

theorem upperGammaVarianceDensity_integrable
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    IntegrableOn
      (fun a : ℝ => a ^ 2 * upperGammaMeasureDensity ℓ η a)
      (Set.Ioi 0) := by
  have hzero := upper_laplace_monomial_integrable hη 0
  have hone := upper_laplace_monomial_integrable hη 1
  have hsum := hone.add (hzero.const_mul (ℓ / 2))
  have hmajor : IntegrableOn
      (fun a : ℝ => (a + ℓ / 2) * Real.exp (-η * a))
      (Set.Ioi 0) := by
    apply hsum.congr_fun _ measurableSet_Ioi
    intro a ha
    change a ^ 1 * Real.exp (-η * a) +
      (ℓ / 2) * (a ^ 0 * Real.exp (-η * a)) =
        (a + ℓ / 2) * Real.exp (-η * a)
    simp
    ring
  have hmeas : Measurable
      (fun a : ℝ => a ^ 2 * upperGammaMeasureDensity ℓ η a) := by
    unfold upperGammaMeasureDensity
    fun_prop
  apply hmajor.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with a ha
  have hbounds := upperGammaVarianceDensity_pointwise_bounds
    (η := η) hℓ ha
  have hpositive :
      0 ≤ a ^ 2 * upperGammaMeasureDensity ℓ η a :=
    (show 0 ≤ (ℓ / 2) * Real.exp (-η * a) by positivity).trans
      hbounds.1
  rw [Real.norm_eq_abs, abs_of_nonneg hpositive]
  exact hbounds.2

theorem upperGammaThirdMomentDensity_integrable
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    IntegrableOn
      (fun a : ℝ => a ^ 3 * upperGammaMeasureDensity ℓ η a)
      (Set.Ioi 0) := by
  have hone := upper_laplace_monomial_integrable hη 1
  have htwo := upper_laplace_monomial_integrable hη 2
  have hsum := htwo.add (hone.const_mul (ℓ / 2))
  have hmajor : IntegrableOn
      (fun a : ℝ =>
        (a ^ 2 + (ℓ / 2) * a) * Real.exp (-η * a))
      (Set.Ioi 0) := by
    apply hsum.congr_fun _ measurableSet_Ioi
    intro a ha
    change a ^ 2 * Real.exp (-η * a) +
      (ℓ / 2) * (a ^ 1 * Real.exp (-η * a)) =
        (a ^ 2 + (ℓ / 2) * a) * Real.exp (-η * a)
    simp
    ring
  have hmeas : Measurable
      (fun a : ℝ => a ^ 3 * upperGammaMeasureDensity ℓ η a) := by
    unfold upperGammaMeasureDensity
    fun_prop
  apply hmajor.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with a ha
  have hapos : 0 < a := ha
  have hbounds := upperGammaThirdMomentDensity_pointwise_bounds
    (η := η) hℓ hapos
  have hpositive :
      0 ≤ a ^ 3 * upperGammaMeasureDensity ℓ η a :=
    (show 0 ≤ (ℓ / 2) * a * Real.exp (-η * a) by
      positivity).trans hbounds.1
  rw [Real.norm_eq_abs, abs_of_nonneg hpositive]
  exact hbounds.2

def upperGammaVariance (ℓ η : ℝ) : ℝ :=
  ℓ⁻¹ * ∫ a : ℝ in Set.Ioi 0,
    a ^ 2 * upperGammaMeasureDensity ℓ η a

def upperGammaThirdMoment (ℓ η : ℝ) : ℝ :=
  ℓ⁻¹ * ∫ a : ℝ in Set.Ioi 0,
    a ^ 3 * upperGammaMeasureDensity ℓ η a

theorem upperGammaVariance_bounds
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    1 / (2 * η) ≤ upperGammaVariance ℓ η ∧
      upperGammaVariance ℓ η ≤
        1 / (2 * η) + 1 / (ℓ * η ^ 2) := by
  have hzero : IntegrableOn
      (fun a : ℝ => Real.exp (-η * a))
      (Set.Ioi 0) := by
    simpa using! upper_laplace_monomial_integrable hη 0
  have hline : IntegrableOn
      (fun a : ℝ => a * Real.exp (-η * a))
      (Set.Ioi 0) := by
    simpa using! upper_laplace_monomial_integrable hη 1
  have hconst : IntegrableOn
      (fun a : ℝ => (ℓ / 2) * Real.exp (-η * a))
      (Set.Ioi 0) :=
    hzero.const_mul (ℓ / 2)
  have hactual := upperGammaVarianceDensity_integrable hℓ hη
  have hmajor : IntegrableOn
      (fun a : ℝ => (a + ℓ / 2) * Real.exp (-η * a))
      (Set.Ioi 0) := by
    apply (hline.add hconst).congr_fun _ measurableSet_Ioi
    intro a ha
    change a * Real.exp (-η * a) +
      (ℓ / 2) * Real.exp (-η * a) =
        (a + ℓ / 2) * Real.exp (-η * a)
    ring
  have hlowerIntegral :
      (∫ a : ℝ in Set.Ioi 0,
        (ℓ / 2) * Real.exp (-η * a)) ≤
        ∫ a : ℝ in Set.Ioi 0,
          a ^ 2 * upperGammaMeasureDensity ℓ η a := by
    apply integral_mono_ae hconst hactual
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    exact (upperGammaVarianceDensity_pointwise_bounds
      (η := η) hℓ ha).1
  have hupperIntegral :
      (∫ a : ℝ in Set.Ioi 0,
        a ^ 2 * upperGammaMeasureDensity ℓ η a) ≤
        ∫ a : ℝ in Set.Ioi 0,
          (a + ℓ / 2) * Real.exp (-η * a) := by
    apply integral_mono_ae hactual hmajor
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    exact (upperGammaVarianceDensity_pointwise_bounds
      (η := η) hℓ ha).2
  have hzerovalue :
      (∫ a : ℝ in Set.Ioi 0,
        Real.exp (-η * a)) = η⁻¹ :=
    integral_laplaceKernel hη
  have hlinevalue :
      (∫ a : ℝ in Set.Ioi 0,
        a * Real.exp (-η * a)) = 1 / η ^ 2 := by
    simpa using! upper_laplace_monomial_integral hη 1
  have hconstvalue :
      (∫ a : ℝ in Set.Ioi 0,
        (ℓ / 2) * Real.exp (-η * a)) =
          (ℓ / 2) * η⁻¹ := by
    rw [integral_const_mul, hzerovalue]
  have hmajorvalue :
      (∫ a : ℝ in Set.Ioi 0,
        (a + ℓ / 2) * Real.exp (-η * a)) =
          1 / η ^ 2 + (ℓ / 2) * η⁻¹ := by
    calc
      (∫ a : ℝ in Set.Ioi 0,
        (a + ℓ / 2) * Real.exp (-η * a)) =
          ∫ a : ℝ in Set.Ioi 0,
            (a * Real.exp (-η * a) +
              (ℓ / 2) * Real.exp (-η * a)) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro a ha
              ring
      _ = (∫ a : ℝ in Set.Ioi 0,
            a * Real.exp (-η * a)) +
          ∫ a : ℝ in Set.Ioi 0,
            (ℓ / 2) * Real.exp (-η * a) :=
        integral_add hline hconst
      _ = 1 / η ^ 2 + (ℓ / 2) * η⁻¹ := by
        rw [hlinevalue, hconstvalue]
  have hℓinv : 0 ≤ ℓ⁻¹ := (inv_pos.mpr hℓ).le
  unfold upperGammaVariance
  constructor
  · calc
      1 / (2 * η) =
          ℓ⁻¹ * ((ℓ / 2) * η⁻¹) := by
            field_simp [hℓ.ne', hη.ne']
      _ = ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            (ℓ / 2) * Real.exp (-η * a)) := by
            rw [hconstvalue]
      _ ≤ ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            a ^ 2 * upperGammaMeasureDensity ℓ η a) :=
        mul_le_mul_of_nonneg_left hlowerIntegral hℓinv
  · calc
      ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            a ^ 2 * upperGammaMeasureDensity ℓ η a) ≤
        ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            (a + ℓ / 2) * Real.exp (-η * a)) :=
        mul_le_mul_of_nonneg_left hupperIntegral hℓinv
      _ = ℓ⁻¹ *
          (1 / η ^ 2 + (ℓ / 2) * η⁻¹) := by
            rw [hmajorvalue]
      _ = 1 / (2 * η) + 1 / (ℓ * η ^ 2) := by
            field_simp [hℓ.ne', hη.ne']; ring

theorem upperGammaThirdMoment_bounds
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    1 / (2 * η ^ 2) ≤ upperGammaThirdMoment ℓ η ∧
      upperGammaThirdMoment ℓ η ≤
        1 / (2 * η ^ 2) + 2 / (ℓ * η ^ 3) := by
  have hline : IntegrableOn
      (fun a : ℝ => a * Real.exp (-η * a))
      (Set.Ioi 0) := by
    simpa using! upper_laplace_monomial_integrable hη 1
  have hquadratic : IntegrableOn
      (fun a : ℝ => a ^ 2 * Real.exp (-η * a))
      (Set.Ioi 0) :=
    upper_laplace_monomial_integrable hη 2
  have hconst : IntegrableOn
      (fun a : ℝ => (ℓ / 2) * a * Real.exp (-η * a))
      (Set.Ioi 0) := by
    have h : IntegrableOn
        (fun a : ℝ =>
          (ℓ / 2) * (a * Real.exp (-η * a)))
        (Set.Ioi 0) :=
      hline.const_mul (ℓ / 2)
    apply h.congr_fun _ measurableSet_Ioi
    intro a ha
    change (ℓ / 2) *
      (a * Real.exp (-η * a)) =
        (ℓ / 2) * a * Real.exp (-η * a)
    ring
  have hactual := upperGammaThirdMomentDensity_integrable hℓ hη
  have hmajor : IntegrableOn
      (fun a : ℝ =>
        (a ^ 2 + (ℓ / 2) * a) * Real.exp (-η * a))
      (Set.Ioi 0) := by
    apply (hquadratic.add hconst).congr_fun _ measurableSet_Ioi
    intro a ha
    change a ^ 2 * Real.exp (-η * a) +
      (ℓ / 2) * a * Real.exp (-η * a) =
        (a ^ 2 + (ℓ / 2) * a) * Real.exp (-η * a)
    ring
  have hlowerIntegral :
      (∫ a : ℝ in Set.Ioi 0,
        (ℓ / 2) * a * Real.exp (-η * a)) ≤
        ∫ a : ℝ in Set.Ioi 0,
          a ^ 3 * upperGammaMeasureDensity ℓ η a := by
    apply integral_mono_ae hconst hactual
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    exact (upperGammaThirdMomentDensity_pointwise_bounds
      (η := η) hℓ ha).1
  have hupperIntegral :
      (∫ a : ℝ in Set.Ioi 0,
        a ^ 3 * upperGammaMeasureDensity ℓ η a) ≤
        ∫ a : ℝ in Set.Ioi 0,
          (a ^ 2 + (ℓ / 2) * a) *
            Real.exp (-η * a) := by
    apply integral_mono_ae hactual hmajor
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    exact (upperGammaThirdMomentDensity_pointwise_bounds
      (η := η) hℓ ha).2
  have hlinevalue :
      (∫ a : ℝ in Set.Ioi 0,
        a * Real.exp (-η * a)) = 1 / η ^ 2 := by
    simpa using! upper_laplace_monomial_integral hη 1
  have hquadraticvalue :
      (∫ a : ℝ in Set.Ioi 0,
        a ^ 2 * Real.exp (-η * a)) = 2 / η ^ 3 := by
    simpa using! upper_laplace_monomial_integral hη 2
  have hconstvalue :
      (∫ a : ℝ in Set.Ioi 0,
        (ℓ / 2) * a * Real.exp (-η * a)) =
          (ℓ / 2) * (1 / η ^ 2) := by
    calc
      (∫ a : ℝ in Set.Ioi 0,
        (ℓ / 2) * a * Real.exp (-η * a)) =
          ∫ a : ℝ in Set.Ioi 0,
            (ℓ / 2) *
              (a * Real.exp (-η * a)) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro a ha
              ring
      _ = (ℓ / 2) *
          (∫ a : ℝ in Set.Ioi 0,
            a * Real.exp (-η * a)) := by
        rw [integral_const_mul]
      _ = (ℓ / 2) * (1 / η ^ 2) := by
        rw [hlinevalue]
  have hmajorvalue :
      (∫ a : ℝ in Set.Ioi 0,
        (a ^ 2 + (ℓ / 2) * a) * Real.exp (-η * a)) =
          2 / η ^ 3 + (ℓ / 2) * (1 / η ^ 2) := by
    calc
      (∫ a : ℝ in Set.Ioi 0,
        (a ^ 2 + (ℓ / 2) * a) * Real.exp (-η * a)) =
          ∫ a : ℝ in Set.Ioi 0,
            (a ^ 2 * Real.exp (-η * a) +
              (ℓ / 2) * a * Real.exp (-η * a)) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro a ha
              ring
      _ = (∫ a : ℝ in Set.Ioi 0,
            a ^ 2 * Real.exp (-η * a)) +
          ∫ a : ℝ in Set.Ioi 0,
            (ℓ / 2) * a * Real.exp (-η * a) :=
        integral_add hquadratic hconst
      _ = 2 / η ^ 3 + (ℓ / 2) * (1 / η ^ 2) := by
        rw [hquadraticvalue, hconstvalue]
  have hℓinv : 0 ≤ ℓ⁻¹ := (inv_pos.mpr hℓ).le
  unfold upperGammaThirdMoment
  constructor
  · calc
      1 / (2 * η ^ 2) =
          ℓ⁻¹ * ((ℓ / 2) * (1 / η ^ 2)) := by
            field_simp [hℓ.ne', hη.ne']
      _ = ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            (ℓ / 2) * a * Real.exp (-η * a)) := by
            rw [hconstvalue]
      _ ≤ ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            a ^ 3 * upperGammaMeasureDensity ℓ η a) :=
        mul_le_mul_of_nonneg_left hlowerIntegral hℓinv
  · calc
      ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            a ^ 3 * upperGammaMeasureDensity ℓ η a) ≤
        ℓ⁻¹ *
          (∫ a : ℝ in Set.Ioi 0,
            (a ^ 2 + (ℓ / 2) * a) *
              Real.exp (-η * a)) :=
        mul_le_mul_of_nonneg_left hupperIntegral hℓinv
      _ = ℓ⁻¹ *
          (2 / η ^ 3 + (ℓ / 2) * (1 / η ^ 2)) := by
            rw [hmajorvalue]
      _ = 1 / (2 * η ^ 2) + 2 / (ℓ * η ^ 3) := by
            field_simp [hℓ.ne', hη.ne']; ring

theorem plusPolynomial_negative_imaginary_residue
    (ε s : ℝ) :
    plusPolynomial ε
        (Complex.I * ((-(1 + s) : ℝ) : ℂ)) =
      ((beta ε - s * (2 + s) ^ 2 : ℝ) : ℂ) := by
  rw [plusPolynomial_imaginary]
  push_cast
  ring

def saddleShellDerivativeOne (ε : ℝ) : ℝ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    shortShellDensity ε a * a * Real.sinh a) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    positiveShellDensity ε a * a * Real.sinh a)

def saddleSmallRadiusVariable (ε r : ℝ) : ℝ :=
  Real.pi * Real.exp (2 * saddleShellDerivativeOne ε) * r ^ 2

def plusSaddleSmallRadiusCoefficient
    (ε ℓ : ℝ) (n : ℕ) : ℝ :=
  Real.exp
      (ℓ *
        (realHyperbolicShellPhase ε
          (1 + 2 * (n : ℝ) / ℓ) -
            realHyperbolicShellPhase ε 1) -
        2 * (n : ℝ) * saddleShellDerivativeOne ε) *
    ((beta ε - (2 * (n : ℝ) / ℓ) *
        (2 + 2 * (n : ℝ) / ℓ) ^ 2) /
      beta ε)

theorem plusSaddlePoleResidue_explicit_real
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    plusSaddlePoleResidue ε ℓ n =
      ((2 * (-1 : ℝ) ^ n / (n.factorial : ℝ) *
        (Real.pi ^ (ℓ / 2 + (n : ℝ)) *
          Real.exp
            (ℓ * realHyperbolicShellPhase ε
              (1 + 2 * (n : ℝ) / ℓ))) *
        (beta ε - (2 * (n : ℝ) / ℓ) *
          (2 + 2 * (n : ℝ) / ℓ) ^ 2) : ℝ) : ℂ) := by
  unfold plusSaddlePoleResidue
  rw [plusSaddleRegularMellinFactor_neg_even hℓ n,
    plusPolynomial_negative_imaginary_residue]
  push_cast
  ring

theorem saddleSmallRadiusVariable_nonneg (ε r : ℝ) :
    0 ≤ saddleSmallRadiusVariable ε r := by
  unfold saddleSmallRadiusVariable
  positivity

theorem saddleSmallRadiusVariable_neg_pow
    (ε r : ℝ) (n : ℕ) :
    (-saddleSmallRadiusVariable ε r) ^ n =
      (-1 : ℝ) ^ n * Real.pi ^ n *
        Real.exp (2 * saddleShellDerivativeOne ε) ^ n *
          r ^ (2 * n) := by
  calc
    (-saddleSmallRadiusVariable ε r) ^ n =
        ((-1 : ℝ) * Real.pi *
          Real.exp (2 * saddleShellDerivativeOne ε) *
            r ^ 2) ^ n := by
              congr 1
              unfold saddleSmallRadiusVariable
              ring
    _ = (-1 : ℝ) ^ n * Real.pi ^ n *
          Real.exp (2 * saddleShellDerivativeOne ε) ^ n *
            (r ^ 2) ^ n := by
              simp only [mul_pow]
    _ = (-1 : ℝ) ^ n * Real.pi ^ n *
          Real.exp (2 * saddleShellDerivativeOne ε) ^ n *
            r ^ (2 * n) := by
              rw [← pow_mul]

theorem saddleSmallRadiusPhase_pole_factorization
    (ε ℓ : ℝ) (n : ℕ) :
    Real.exp
        (ℓ * realHyperbolicShellPhase ε
          (1 + 2 * (n : ℝ) / ℓ)) =
      Real.exp (ℓ * realHyperbolicShellPhase ε 1) *
        Real.exp (2 * saddleShellDerivativeOne ε) ^ n *
        Real.exp
          (ℓ *
            (realHyperbolicShellPhase ε
              (1 + 2 * (n : ℝ) / ℓ) -
                realHyperbolicShellPhase ε 1) -
            2 * (n : ℝ) * saddleShellDerivativeOne ε) := by
  let H : ℝ := saddleShellDerivativeOne ε
  let p : ℝ :=
    realHyperbolicShellPhase ε (1 + 2 * (n : ℝ) / ℓ)
  let p₀ : ℝ := realHyperbolicShellPhase ε 1
  have harg :
      ℓ * p =
        ℓ * p₀ + (n : ℝ) * (2 * H) +
          (ℓ * (p - p₀) - 2 * (n : ℝ) * H) := by
    ring
  change Real.exp (ℓ * p) =
    Real.exp (ℓ * p₀) * Real.exp (2 * H) ^ n *
      Real.exp (ℓ * (p - p₀) - 2 * (n : ℝ) * H)
  rw [harg, Real.exp_add, Real.exp_add,
    Real.exp_nat_mul]

theorem plusSaddlePoleResidue_mul_pow_eq_smallCoefficient
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (n : ℕ) (r : ℝ) :
    plusSaddlePoleResidue ε ℓ n *
        ((r ^ (2 * n) : ℝ) : ℂ) =
      ((saddleOriginValue ε ℓ *
        ((-saddleSmallRadiusVariable ε r) ^ n /
          (n.factorial : ℝ)) *
        plusSaddleSmallRadiusCoefficient ε ℓ n : ℝ) : ℂ) := by
  have hb : beta ε ≠ 0 := (beta_pos hε).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hpi :
      Real.pi ^ (ℓ / 2 + (n : ℝ)) =
        Real.pi ^ (ℓ / 2) * Real.pi ^ n :=
    Real.rpow_add_natCast Real.pi_ne_zero (ℓ / 2) n
  have hphase := saddleSmallRadiusPhase_pole_factorization
    ε ℓ n
  have hy := saddleSmallRadiusVariable_neg_pow ε r n
  rw [plusSaddlePoleResidue_explicit_real hℓ n,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold saddleOriginValue plusSaddleSmallRadiusCoefficient
  rw [hpi, hphase, hy]
  field_simp [hb, hfac]

theorem plusSaddleProfile_eq_small_radius_residue_series
    {ε ℓ r : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ) :
    plusSaddleProfile ε ℓ r =
      (saddleOriginValue ε ℓ : ℂ) *
        ((∑ n ∈ Finset.range (N + 1),
          (-saddleSmallRadiusVariable ε r) ^ n /
            (n.factorial : ℝ) *
              plusSaddleSmallRadiusCoefficient ε ℓ n : ℝ) : ℂ) +
      plusSaddleTaylorRemainder ε ℓ N r := by
  rw [plusSaddleProfile_eq_residue_sum_add_remainder
    hε hℓ horder hr N]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hterm :=
    plusSaddlePoleResidue_mul_pow_eq_smallCoefficient
      hε hℓ n r
  push_cast at hterm
  simpa only [mul_assoc] using! hterm

theorem plusSaddleProfile_div_origin_eq_small_radius_residue_series
    {ε ℓ r : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ) :
    plusSaddleProfile ε ℓ r /
        (saddleOriginValue ε ℓ : ℂ) =
      ((∑ n ∈ Finset.range (N + 1),
        (-saddleSmallRadiusVariable ε r) ^ n /
          (n.factorial : ℝ) *
            plusSaddleSmallRadiusCoefficient ε ℓ n : ℝ) : ℂ) +
      plusSaddleTaylorRemainder ε ℓ N r /
        (saddleOriginValue ε ℓ : ℂ) := by
  have hzero : (saddleOriginValue ε ℓ : ℂ) ≠ 0 := by
    exact_mod_cast (saddleOriginValue_pos hε ℓ).ne'
  rw [plusSaddleProfile_eq_small_radius_residue_series
    hε hℓ horder hr N]
  field_simp [hzero]

theorem realHyperbolicShellPhase_contDiff
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n (realHyperbolicShellPhase ε) := by
  have hcomplex : ContDiff ℝ n (mellinShellPhase ε) :=
    ((mellinShellPhase_analyticOnNhd hε horder).restrictScalars
      (𝕜 := ℝ)).contDiff
  have harg : ContDiff ℝ n
      (fun u : ℝ => Complex.I * (u : ℂ)) := by
    exact contDiff_const.mul Complex.ofRealCLM.contDiff
  have hphase : ContDiff ℝ n
      (fun u : ℝ =>
        mellinShellPhase ε (Complex.I * (u : ℂ))) := by
    simpa only [Function.comp_apply] using! hcomplex.comp harg
  have hre : ContDiff ℝ n
      (fun u : ℝ =>
        (mellinShellPhase ε (Complex.I * (u : ℂ))).re) := by
    simpa only [Function.comp_apply] using!
      Complex.reCLM.contDiff.comp hphase
  simpa only [mellinShellPhase_imaginary, Complex.ofReal_re] using! hre

theorem realHyperbolicShellInterval_hasDerivAt
    (w : ℝ → ℝ) (hw : Continuous w)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    HasDerivAt
      (fun v : ℝ => ∫ x in a..b,
        w x * (Real.cosh (x * v) - 1))
      (∫ x in a..b,
        w x * x * Real.sinh (x * u)) u := by
  let F : ℝ → ℝ → ℝ := fun v x =>
    w x * (Real.cosh (x * v) - 1)
  let F' : ℝ → ℝ → ℝ := fun v x =>
    w x * x * Real.sinh (x * v)
  have hF (v : ℝ) : Continuous (F v) := by
    try dsimp [F]
    exact hw.mul
      ((Real.continuous_cosh.comp
        (continuous_id.mul continuous_const)).sub continuous_const)
  have hF' (v : ℝ) : Continuous (F' v) := by
    try dsimp [F']
    exact (hw.mul continuous_id).mul
      (Real.continuous_sinh.comp
        (continuous_id.mul continuous_const))
  have hF'joint : Continuous (Function.uncurry F') := by
    try dsimp [F', Function.uncurry]
    exact ((hw.comp continuous_snd).mul continuous_snd).mul
      (Real.continuous_sinh.comp
        (continuous_snd.mul continuous_fst))
  have hderiv (x v : ℝ) :
      HasDerivAt (fun z : ℝ => F z x) (F' v x) v := by
    have hlinear : HasDerivAt
        (fun z : ℝ => x * z) x v := by
      simpa using! (hasDerivAt_id v).const_mul x
    have hcosh := (Real.hasDerivAt_cosh
      (x * v)).comp v hlinear
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using! (hcosh.sub_const (1 : ℝ)).const_mul (w x)
  have hrewrite :
      (fun v : ℝ => ∫ x in a..b,
        w x * (Real.cosh (x * v) - 1)) =
      (fun v : ℝ => ∫ x in Set.Icc a b, F v x) := by
    funext v
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  have hderivrewrite :
      (∫ x in a..b, w x * x * Real.sinh (x * u)) =
      (∫ x in Set.Icc a b, F' u x) := by
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  rw [hrewrite, hderivrewrite]
  have hcompact :
      IsCompact (Metric.closedBall u 1 ×ˢ Set.Icc a b) :=
    (isCompact_closedBall u 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ :=
    hcompact.bddAbove_image hF'joint.norm.continuousOn
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ v ∈ Metric.ball u 1, ‖F' v x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    intro v hv
    have hpair :
        (v, x) ∈ Metric.closedBall u 1 ×ˢ Set.Icc a b :=
      ⟨Metric.ball_subset_closedBall hv, hx⟩
    exact hC ⟨(v,x),hpair,rfl⟩
  have hmeas : ∀ᶠ v in 𝓝 u,
      AEStronglyMeasurable (F v)
        (volume.restrict (Set.Icc a b)) :=
    Eventually.of_forall (fun v => (hF v).aestronglyMeasurable)
  have hint : Integrable (F u)
      (volume.restrict (Set.Icc a b)) :=
    (hF u).integrableOn_Icc
  have hderivmeas : AEStronglyMeasurable (F' u)
      (volume.restrict (Set.Icc a b)) :=
    (hF' u).aestronglyMeasurable
  have hconstant : Integrable (fun _ : ℝ => C)
      (volume.restrict (Set.Icc a b)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hdifferentiable :
      ∀ᵐ x ∂volume.restrict (Set.Icc a b),
        ∀ v ∈ Metric.ball u 1,
          HasDerivAt (fun z : ℝ => F z x) (F' v x) v :=
    Eventually.of_forall (fun x v _ => hderiv x v)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Icc a b))
    (s := Metric.ball u 1) (bound := fun _ : ℝ => C)
    (Metric.ball_mem_nhds u zero_lt_one)
    hmeas hint hderivmeas hbound hconstant
    hdifferentiable).2

theorem realHyperbolicShellPhase_hasDerivAt
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (u : ℝ) :
    HasDerivAt (realHyperbolicShellPhase ε)
      ((∫ a in shortCutoff ε..shortEndpoint ε,
          shortShellDensity ε a * a * Real.sinh (a * u)) +
       (∫ a in shellLocation ε..shellLocation ε + 1,
          positiveShellDensity ε a * a * Real.sinh (a * u))) u := by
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
  have hshortfun :
      (fun v : ℝ => ∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a *
          (Real.cosh (a * v) - 1)) =
      (fun v : ℝ => ∫ a in shortCutoff ε..shortEndpoint ε,
        w a * (Real.cosh (a * v) - 1)) := by
    funext v
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le horder] at ha
    try dsimp [w]
    rw [max_eq_left ha.1]
  have hshortderiv :
      (∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * a * Real.sinh (a * u)) =
      (∫ a in shortCutoff ε..shortEndpoint ε,
        w a * a * Real.sinh (a * u)) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le horder] at ha
    try dsimp [w]
    rw [max_eq_left ha.1]
  have hshort :
      HasDerivAt
        (fun v : ℝ => ∫ a in shortCutoff ε..shortEndpoint ε,
          shortShellDensity ε a *
            (Real.cosh (a * v) - 1))
        (∫ a in shortCutoff ε..shortEndpoint ε,
          shortShellDensity ε a * a * Real.sinh (a * u)) u := by
    rw [hshortfun, hshortderiv]
    exact realHyperbolicShellInterval_hasDerivAt
      w hw horder u
  have hremote : shellLocation ε ≤ shellLocation ε + 1 := by
    linarith
  have hpositive := realHyperbolicShellInterval_hasDerivAt
    (positiveShellDensity ε)
    (positiveShellDensity_continuous ε) hremote u
  exact hshort.add hpositive

theorem realHyperbolicShellPhase_hasDerivAt_one
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    HasDerivAt (realHyperbolicShellPhase ε)
      (saddleShellDerivativeOne ε) 1 := by
  simpa [saddleShellDerivativeOne] using!
    realHyperbolicShellPhase_hasDerivAt hε horder 1

theorem exists_realHyperbolicShellPhase_quadratic_remainder
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (1 : ℝ) 2,
      |realHyperbolicShellPhase ε x -
          realHyperbolicShellPhase ε 1 -
            (x - 1) * saddleShellDerivativeOne ε| ≤
        C * (x - 1) ^ 2 := by
  have hcont : ContDiffOn ℝ (2 : WithTop ℕ∞)
      (realHyperbolicShellPhase ε) (Set.Icc 1 2) :=
    (realHyperbolicShellPhase_contDiff
      hε horder (2 : WithTop ℕ∞)).contDiffOn
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound
    (f := realHyperbolicShellPhase ε)
    (n := 1) hcont
  have hwithin :
      derivWithin (realHyperbolicShellPhase ε)
        (Set.Icc (1 : ℝ) 2) 1 =
          saddleShellDerivativeOne ε := by
    have hdwithin :
        HasDerivWithinAt (realHyperbolicShellPhase ε)
          (saddleShellDerivativeOne ε)
          (Set.Icc (1 : ℝ) 2) 1 :=
      HasDerivAt.hasDerivWithinAt
        (realHyperbolicShellPhase_hasDerivAt_one hε horder)
    exact HasDerivWithinAt.derivWithin hdwithin
      ((uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2))
        1 (by constructor <;> norm_num))
  have htaylor (x : ℝ) :
      taylorWithinEval (realHyperbolicShellPhase ε)
          1 (Set.Icc (1 : ℝ) 2) 1 x =
        realHyperbolicShellPhase ε 1 +
          (x - 1) * saddleShellDerivativeOne ε := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_one,
      hwithin, smul_eq_mul]
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxbound := hC x hx
  rw [htaylor x, Real.norm_eq_abs] at hxbound
  calc
    |realHyperbolicShellPhase ε x -
        realHyperbolicShellPhase ε 1 -
          (x - 1) * saddleShellDerivativeOne ε| =
      |realHyperbolicShellPhase ε x -
        (realHyperbolicShellPhase ε 1 +
          (x - 1) * saddleShellDerivativeOne ε)| := by
        congr 1
        ring
    _ ≤ C * (x - 1) ^ 2 := hxbound
    _ ≤ max C 0 * (x - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _)

theorem exists_plusSaddleSmallRadiusPhase_error
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
        ∀ n : ℕ, 2 * (n : ℝ) ≤ ℓ →
          |ℓ *
              (realHyperbolicShellPhase ε
                (1 + 2 * (n : ℝ) / ℓ) -
                  realHyperbolicShellPhase ε 1) -
              2 * (n : ℝ) * saddleShellDerivativeOne ε| ≤
            C * (n : ℝ) ^ 2 / ℓ := by
  obtain ⟨C, hCnonneg, hC⟩ :=
    exists_realHyperbolicShellPhase_quadratic_remainder
      hε horder
  refine ⟨4 * C, by positivity, ?_⟩
  intro ℓ hℓ n hn
  let x : ℝ := 1 + 2 * (n : ℝ) / ℓ
  have hratio : 0 ≤ 2 * (n : ℝ) / ℓ := by
    positivity
  have hratioupper : 2 * (n : ℝ) / ℓ ≤ 1 :=
    (div_le_iff₀ hℓ).mpr (by simpa using! hn)
  have hx : x ∈ Set.Icc (1 : ℝ) 2 := by
    constructor <;> dsimp [x] <;> linarith
  have hscale : ℓ * (x - 1) = 2 * (n : ℝ) := by
    try dsimp [x]
    field_simp; ring
  have hidentity :
      ℓ * (realHyperbolicShellPhase ε x -
        realHyperbolicShellPhase ε 1) -
          2 * (n : ℝ) * saddleShellDerivativeOne ε =
      ℓ * (realHyperbolicShellPhase ε x -
        realHyperbolicShellPhase ε 1 -
          (x - 1) * saddleShellDerivativeOne ε) := by
    rw [← hscale]
    ring
  change
    |ℓ * (realHyperbolicShellPhase ε x -
      realHyperbolicShellPhase ε 1) -
        2 * (n : ℝ) * saddleShellDerivativeOne ε| ≤
      (4 * C) * (n : ℝ) ^ 2 / ℓ
  calc
    |ℓ * (realHyperbolicShellPhase ε x -
        realHyperbolicShellPhase ε 1) -
          2 * (n : ℝ) * saddleShellDerivativeOne ε| =
      ℓ * |realHyperbolicShellPhase ε x -
        realHyperbolicShellPhase ε 1 -
          (x - 1) * saddleShellDerivativeOne ε| := by
        rw [hidentity, abs_mul, abs_of_pos hℓ]
    _ ≤ ℓ * (C * (x - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (hC x hx) hℓ.le
    _ = (4 * C) * (n : ℝ) ^ 2 / ℓ := by
      try dsimp [x]
      field_simp; ring

theorem plusSaddleSmallRadiusPolynomial_error
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (n : ℕ) (hn : 2 * (n : ℝ) ≤ ℓ) :
    |((beta ε - (2 * (n : ℝ) / ℓ) *
          (2 + 2 * (n : ℝ) / ℓ) ^ 2) /
        beta ε) - 1| ≤
      (18 / beta ε) * ((n : ℝ) / ℓ) := by
  have hb : 0 < beta ε := beta_pos hε
  let s : ℝ := 2 * (n : ℝ) / ℓ
  have hs : 0 ≤ s := by
    try dsimp [s]
    positivity
  have hsone : s ≤ 1 := by
    try dsimp [s]
    exact (div_le_iff₀ hℓ).mpr (by simpa using! hn)
  have hsquare : (2 + s) ^ 2 ≤ 9 := by
    nlinarith [mul_nonneg
      (show 0 ≤ 3 - (2 + s) by linarith)
      (show 0 ≤ 3 + (2 + s) by linarith)]
  have hnumerator : 0 ≤ s * (2 + s) ^ 2 :=
    mul_nonneg hs (sq_nonneg _)
  change |(beta ε - s * (2 + s) ^ 2) /
      beta ε - 1| ≤ (18 / beta ε) *
        ((n : ℝ) / ℓ)
  have hid :
      (beta ε - s * (2 + s) ^ 2) / beta ε - 1 =
        -(s * (2 + s) ^ 2) / beta ε := by
    field_simp; ring
  rw [hid, abs_div, abs_neg,
    abs_of_nonneg hnumerator, abs_of_pos hb]
  calc
    s * (2 + s) ^ 2 / beta ε ≤
        s * 9 / beta ε := by
          gcongr
    _ = (18 / beta ε) * ((n : ℝ) / ℓ) := by
      try dsimp [s]
      field_simp; ring

theorem abs_exp_sub_one_le_abs_mul_exp_abs (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · have hexp : 1 ≤ Real.exp t := by
      simpa using! Real.exp_le_exp.mpr ht
    rw [abs_of_nonneg (sub_nonneg.mpr hexp),
      abs_of_nonneg ht]
    have hsupport := Real.add_one_le_exp (-t)
    have hmul := mul_le_mul_of_nonneg_left hsupport
      (Real.exp_pos t).le
    have hcancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [hcancel] at hmul
    nlinarith
  · have hexp : Real.exp t ≤ 1 := by
      simpa using! Real.exp_le_exp.mpr ht
    have hnegt : 0 ≤ -t := neg_nonneg.mpr ht
    have hexpneg : 1 ≤ Real.exp (-t) := by
      simpa using! Real.exp_le_exp.mpr hnegt
    rw [abs_of_nonpos (sub_nonpos.mpr hexp),
      abs_of_nonpos ht]
    have hsupport := Real.add_one_le_exp t
    have hlinear : 1 - Real.exp t ≤ -t := by
      linarith
    calc
      -(Real.exp t - 1) = 1 - Real.exp t := by ring
      _ ≤ -t := hlinear
      _ ≤ -t * Real.exp (-t) := by
        nlinarith [mul_nonneg hnegt
          (sub_nonneg.mpr hexpneg)]

theorem plusSaddleSmallRadiusCoefficient_error_of_phase
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (n : ℕ) (hn : 2 * (n : ℝ) ≤ ℓ)
    (C : ℝ) (hC : 0 ≤ C)
    (hphase :
      |ℓ *
          (realHyperbolicShellPhase ε
            (1 + 2 * (n : ℝ) / ℓ) -
              realHyperbolicShellPhase ε 1) -
          2 * (n : ℝ) * saddleShellDerivativeOne ε| ≤
        C * (n : ℝ) ^ 2 / ℓ) :
    |plusSaddleSmallRadiusCoefficient ε ℓ n - 1| ≤
      (C * (n : ℝ) ^ 2 / ℓ +
        (18 / beta ε) * ((n : ℝ) / ℓ)) *
          Real.exp (C * (n : ℝ) ^ 2 / ℓ) := by
  let E : ℝ :=
    ℓ * (realHyperbolicShellPhase ε
      (1 + 2 * (n : ℝ) / ℓ) -
        realHyperbolicShellPhase ε 1) -
      2 * (n : ℝ) * saddleShellDerivativeOne ε
  let P : ℝ :=
    (beta ε - (2 * (n : ℝ) / ℓ) *
      (2 + 2 * (n : ℝ) / ℓ) ^ 2) / beta ε
  let q : ℝ := C * (n : ℝ) ^ 2 / ℓ
  let k : ℝ := (18 / beta ε) * ((n : ℝ) / ℓ)
  have hq : 0 ≤ q := by
    try dsimp [q]
    positivity
  have hk : 0 ≤ k := by
    try dsimp [k]
    positivity [beta_pos hε]
  have hE : |E| ≤ q := by
    simpa [E, q] using! hphase
  have hP : |P - 1| ≤ k := by
    simpa [P, k] using!
      plusSaddleSmallRadiusPolynomial_error hε hℓ n hn
  have hexp : Real.exp E ≤ Real.exp q :=
    Real.exp_le_exp.mpr ((le_abs_self E).trans hE)
  have hexpabs : Real.exp |E| ≤ Real.exp q :=
    Real.exp_le_exp.mpr hE
  have htermP :
      |Real.exp E * (P - 1)| ≤ Real.exp q * k := by
    rw [abs_mul, abs_of_pos (Real.exp_pos E)]
    exact mul_le_mul hexp hP
      (abs_nonneg _) (Real.exp_pos q).le
  have htermE : |Real.exp E - 1| ≤ q * Real.exp q :=
    (abs_exp_sub_one_le_abs_mul_exp_abs E).trans
      (mul_le_mul hE hexpabs
        (Real.exp_pos |E|).le hq)
  change |Real.exp E * P - 1| ≤
    (q + k) * Real.exp q
  calc
    |Real.exp E * P - 1| =
        |Real.exp E * (P - 1) +
          (Real.exp E - 1)| := by
            congr 1
            ring
    _ ≤ |Real.exp E * (P - 1)| +
          |Real.exp E - 1| := abs_add_le _ _
    _ ≤ Real.exp q * k + q * Real.exp q :=
      add_le_add htermP htermE
    _ = (q + k) * Real.exp q := by ring

theorem exists_plusSaddleSmallRadiusCoefficient_error
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
        ∀ n : ℕ, 2 * (n : ℝ) ≤ ℓ →
          |plusSaddleSmallRadiusCoefficient ε ℓ n - 1| ≤
            (C * ((n : ℝ) + (n : ℝ) ^ 2) / ℓ) *
              Real.exp (C * (n : ℝ) ^ 2 / ℓ) := by
  obtain ⟨C, hC, hphase⟩ :=
    exists_plusSaddleSmallRadiusPhase_error hε horder
  let K : ℝ := 18 / beta ε
  have hK : 0 ≤ K := by
    try dsimp [K]
    positivity [beta_pos hε]
  refine ⟨C + K, add_nonneg hC hK, ?_⟩
  intro ℓ hℓ n hn
  have hsource := plusSaddleSmallRadiusCoefficient_error_of_phase
    hε hℓ n hn C hC (hphase ℓ hℓ n hn)
  have hnreal : 0 ≤ (n : ℝ) := by positivity
  have hpoly :
      C * (n : ℝ) ^ 2 / ℓ + K * ((n : ℝ) / ℓ) ≤
        (C + K) * ((n : ℝ) + (n : ℝ) ^ 2) / ℓ := by
    rw [show C * (n : ℝ) ^ 2 / ℓ +
          K * ((n : ℝ) / ℓ) =
        (C * (n : ℝ) ^ 2 + K * (n : ℝ)) / ℓ by
          ring]
    apply (div_le_div_iff_of_pos_right hℓ).mpr
    nlinarith [mul_nonneg hC hnreal,
      mul_nonneg hK (sq_nonneg (n : ℝ))]
  have hq :
      C * (n : ℝ) ^ 2 / ℓ ≤
        (C + K) * (n : ℝ) ^ 2 / ℓ := by
    gcongr
    exact le_add_of_nonneg_right hK
  have hright :
      0 ≤ (C + K) * ((n : ℝ) + (n : ℝ) ^ 2) / ℓ := by
    positivity
  calc
    |plusSaddleSmallRadiusCoefficient ε ℓ n - 1| ≤
      (C * (n : ℝ) ^ 2 / ℓ +
        K * ((n : ℝ) / ℓ)) *
          Real.exp (C * (n : ℝ) ^ 2 / ℓ) := by
            simpa [K] using! hsource
    _ ≤ ((C + K) * ((n : ℝ) + (n : ℝ) ^ 2) / ℓ) *
          Real.exp ((C + K) * (n : ℝ) ^ 2 / ℓ) :=
        mul_le_mul hpoly (Real.exp_le_exp.mpr hq)
          (Real.exp_pos _).le hright

theorem saddleExpSeries_hasSum (y : ℝ) :
    HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ))
      (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

theorem saddleExpSeries_firstMoment_hasSum (y : ℝ) :
    HasSum
      (fun n : ℕ => (n : ℝ) *
        (y ^ n / (n.factorial : ℝ)))
      (y * Real.exp y) := by
  let f : ℕ → ℝ := fun n =>
    (n : ℝ) * (y ^ n / (n.factorial : ℝ))
  have hshift :
      (fun n : ℕ => f (n + 1)) =
      (fun n : ℕ => y *
        (y ^ n / (n.factorial : ℝ))) := by
    funext n
    try dsimp [f]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfact : (n.factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have htail : HasSum (fun n : ℕ => f (n + 1))
      (y * Real.exp y) := by
    rw [hshift]
    exact (saddleExpSeries_hasSum y).mul_left y
  simpa [f] using! htail.zero_add

theorem saddleExpSeries_secondFallingMoment_hasSum (y : ℝ) :
    HasSum
      (fun n : ℕ =>
        (n : ℝ) * ((n : ℝ) - 1) *
          (y ^ n / (n.factorial : ℝ)))
      (y ^ 2 * Real.exp y) := by
  let f : ℕ → ℝ := fun n =>
    (n : ℝ) * ((n : ℝ) - 1) *
      (y ^ n / (n.factorial : ℝ))
  have hshift :
      (fun n : ℕ => f (n + 2)) =
      (fun n : ℕ => y ^ 2 *
        (y ^ n / (n.factorial : ℝ))) := by
    funext n
    try dsimp [f]
    rw [show n + 2 = (n + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, pow_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hfact : (n.factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    field_simp; ring
  have htail : HasSum (fun n : ℕ => f (n + 2))
      (y ^ 2 * Real.exp y) := by
    rw [hshift]
    exact (saddleExpSeries_hasSum y).mul_left (y ^ 2)
  have hfull := htail.sum_range_add
  simpa [f, Finset.sum_range_succ] using! hfull

theorem saddleExpSeries_polynomialMoment_hasSum (y : ℝ) :
    HasSum
      (fun n : ℕ =>
        ((n : ℝ) + (n : ℝ) ^ 2) *
          (y ^ n / (n.factorial : ℝ)))
      ((2 * y + y ^ 2) * Real.exp y) := by
  have hfirst :=
    (saddleExpSeries_firstMoment_hasSum y).mul_left 2
  have hsecond :=
    saddleExpSeries_secondFallingMoment_hasSum y
  have hcombined := hfirst.add hsecond
  convert! hcombined using 1
  · funext n
    ring
  · ring

theorem saddleExpSeries_polynomialMoment_sum_range_le
    {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ((n : ℝ) + (n : ℝ) ^ 2) *
        (y ^ n / (n.factorial : ℝ))) ≤
      (2 * y + y ^ 2) * Real.exp y := by
  exact sum_le_hasSum (Finset.range N)
    (fun n _ => by positivity)
    (saddleExpSeries_polynomialMoment_hasSum y)

theorem exists_plusSaddleSmallRadius_weightedCoefficient_error
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
        ∀ N : ℕ, 2 * (N : ℝ) ≤ ℓ →
          ∀ y : ℝ, 0 ≤ y →
            (∑ n ∈ Finset.range (N + 1),
              (y ^ n / (n.factorial : ℝ)) *
                |plusSaddleSmallRadiusCoefficient ε ℓ n - 1|) ≤
              (C / ℓ) *
                Real.exp (C * (N : ℝ) ^ 2 / ℓ) *
                  (2 * y + y ^ 2) * Real.exp y := by
  obtain ⟨C, hC, hcoeff⟩ :=
    exists_plusSaddleSmallRadiusCoefficient_error hε horder
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ N hN y hy
  have hnonneg : 0 ≤ (C / ℓ) *
      Real.exp (C * (N : ℝ) ^ 2 / ℓ) := by
    positivity
  calc
    (∑ n ∈ Finset.range (N + 1),
        (y ^ n / (n.factorial : ℝ)) *
          |plusSaddleSmallRadiusCoefficient ε ℓ n - 1|) ≤
      ∑ n ∈ Finset.range (N + 1),
        ((C / ℓ) * Real.exp (C * (N : ℝ) ^ 2 / ℓ)) *
          (((n : ℝ) + (n : ℝ) ^ 2) *
            (y ^ n / (n.factorial : ℝ))) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n ≤ N :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hnNreal : (n : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast hnN
        have hnpole : 2 * (n : ℝ) ≤ ℓ :=
          (mul_le_mul_of_nonneg_left hnNreal (by norm_num)).trans hN
        have hbound := hcoeff ℓ hℓ n hnpole
        have hterm : 0 ≤ y ^ n / (n.factorial : ℝ) := by
          positivity
        have hq :
            C * (n : ℝ) ^ 2 / ℓ ≤
              C * (N : ℝ) ^ 2 / ℓ := by
          gcongr
        have hbase :
            0 ≤ C * ((n : ℝ) + (n : ℝ) ^ 2) / ℓ := by
          positivity
        calc
          (y ^ n / (n.factorial : ℝ)) *
              |plusSaddleSmallRadiusCoefficient ε ℓ n - 1| ≤
            (y ^ n / (n.factorial : ℝ)) *
              ((C * ((n : ℝ) + (n : ℝ) ^ 2) / ℓ) *
                Real.exp (C * (n : ℝ) ^ 2 / ℓ)) :=
              mul_le_mul_of_nonneg_left hbound hterm
          _ ≤ (y ^ n / (n.factorial : ℝ)) *
              ((C * ((n : ℝ) + (n : ℝ) ^ 2) / ℓ) *
                Real.exp (C * (N : ℝ) ^ 2 / ℓ)) := by
              gcongr
          _ = ((C / ℓ) * Real.exp (C * (N : ℝ) ^ 2 / ℓ)) *
              (((n : ℝ) + (n : ℝ) ^ 2) *
                (y ^ n / (n.factorial : ℝ))) := by
              ring
    _ = ((C / ℓ) * Real.exp (C * (N : ℝ) ^ 2 / ℓ)) *
        (∑ n ∈ Finset.range (N + 1),
          ((n : ℝ) + (n : ℝ) ^ 2) *
            (y ^ n / (n.factorial : ℝ))) := by
          rw [Finset.mul_sum]
    _ ≤ ((C / ℓ) * Real.exp (C * (N : ℝ) ^ 2 / ℓ)) *
        ((2 * y + y ^ 2) * Real.exp y) :=
          mul_le_mul_of_nonneg_left
            (saddleExpSeries_polynomialMoment_sum_range_le
              hy (N + 1)) hnonneg
    _ = (C / ℓ) *
          Real.exp (C * (N : ℝ) ^ 2 / ℓ) *
            (2 * y + y ^ 2) * Real.exp y := by ring

theorem saddleExpSeries_tail_term_le_geometric
    {y : ℝ} (hy : 0 ≤ y)
    (m : ℕ) (hym : 2 * y ≤ (m : ℝ) + 1)
    (k : ℕ) :
    y ^ (m + k) / ((m + k).factorial : ℝ) ≤
      (y ^ m / (m.factorial : ℝ)) *
        ((1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hden : 0 < ((m + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m + k + 1 by omega)
    have hdenlarge :
        (m : ℝ) + 1 ≤ ((m + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 1 ≤ m + k + 1 by omega)
    have hratio :
        y / ((m + k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hden).mpr
      nlinarith
    have hstep :
        y ^ (m + (k + 1)) /
            ((m + (k + 1)).factorial : ℝ) =
          (y ^ (m + k) / ((m + k).factorial : ℝ)) *
            (y / ((m + k + 1 : ℕ) : ℝ)) := by
      rw [show m + (k + 1) = (m + k) + 1 by omega,
        Nat.factorial_succ, pow_succ]
      push_cast
      have hfact : ((m + k).factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (m + k)
      field_simp
    calc
      y ^ (m + (k + 1)) /
          ((m + (k + 1)).factorial : ℝ) =
        (y ^ (m + k) / ((m + k).factorial : ℝ)) *
          (y / ((m + k + 1 : ℕ) : ℝ)) := hstep
      _ ≤ ((y ^ m / (m.factorial : ℝ)) *
            ((1 / 2 : ℝ) ^ k)) * (1 / 2 : ℝ) := by
          exact mul_le_mul ih hratio
            (by positivity) (by positivity)
      _ = (y ^ m / (m.factorial : ℝ)) *
          ((1 / 2 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]
            ring

theorem saddleExpSeries_alternating_tail_bound
    {y : ℝ} (hy : 0 ≤ y)
    (m : ℕ) (hym : 2 * y ≤ (m : ℝ) + 1) :
    |Real.exp (-y) -
        (∑ n ∈ Finset.range m,
          (-y) ^ n / (n.factorial : ℝ))| ≤
      2 * (y ^ m / (m.factorial : ℝ)) := by
  let f : ℕ → ℝ := fun n =>
    (-y) ^ n / (n.factorial : ℝ)
  have hwhole : HasSum f (Real.exp (-y)) :=
    saddleExpSeries_hasSum (-y)
  have htail : Summable (fun n : ℕ => f (n + m)) :=
    (summable_nat_add_iff m).mpr hwhole.summable
  have hnorm : Summable
      (fun n : ℕ => ‖f (n + m)‖) := htail.norm
  have hgeometric :
      Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
    apply summable_geometric_of_norm_lt_one
    norm_num
  have hmajor : Summable
      (fun n : ℕ =>
        (y ^ m / (m.factorial : ℝ)) *
          ((1 / 2 : ℝ) ^ n)) :=
    hgeometric.mul_left (y ^ m / (m.factorial : ℝ))
  have hdecomp :
      (∑ n ∈ Finset.range m, f n) +
        (∑' n : ℕ, f (n + m)) = Real.exp (-y) :=
    HasSum.unique htail.hasSum.sum_range_add hwhole
  have htermnorm (n : ℕ) :
      ‖f (n + m)‖ =
        y ^ (m + n) / ((m + n).factorial : ℝ) := by
    try dsimp [f]
    rw [abs_div, abs_pow,
      abs_neg, abs_of_nonneg hy]
    have hfact : 0 < ((n + m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + m)
    rw [abs_of_pos hfact]
    simp [Nat.add_comm]
  have hterms (n : ℕ) :
      ‖f (n + m)‖ ≤
        (y ^ m / (m.factorial : ℝ)) *
          ((1 / 2 : ℝ) ^ n) := by
    rw [htermnorm n]
    exact saddleExpSeries_tail_term_le_geometric
      hy m hym n
  change |Real.exp (-y) -
    (∑ n ∈ Finset.range m, f n)| ≤
      2 * (y ^ m / (m.factorial : ℝ))
  have hidentity : Real.exp (-y) -
      (∑ n ∈ Finset.range m, f n) =
        ∑' n : ℕ, f (n + m) := by
    linarith
  calc
    |Real.exp (-y) -
        (∑ n ∈ Finset.range m, f n)| =
      ‖∑' n : ℕ, f (n + m)‖ := by
        rw [Real.norm_eq_abs, hidentity]
    _ ≤ ∑' n : ℕ, ‖f (n + m)‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ,
        (y ^ m / (m.factorial : ℝ)) *
          ((1 / 2 : ℝ) ^ n) :=
        Summable.tsum_le_tsum hterms hnorm hmajor
    _ = (y ^ m / (m.factorial : ℝ)) *
          (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
        tsum_mul_left
    _ = 2 * (y ^ m / (m.factorial : ℝ)) := by
        rw [tsum_geometric_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)]
        norm_num; ring

theorem exists_plusSaddleSmallRadius_finiteResidue_error
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
        ∀ N : ℕ, 2 * (N : ℝ) ≤ ℓ →
          ∀ y : ℝ, 0 ≤ y →
            2 * y ≤ (N : ℝ) + 2 →
              |(∑ n ∈ Finset.range (N + 1),
                  ((-y) ^ n / (n.factorial : ℝ)) *
                    plusSaddleSmallRadiusCoefficient ε ℓ n) -
                Real.exp (-y)| ≤
              (C / ℓ) *
                Real.exp (C * (N : ℝ) ^ 2 / ℓ) *
                  (2 * y + y ^ 2) * Real.exp y +
                2 * (y ^ (N + 1) /
                  ((N + 1).factorial : ℝ)) := by
  obtain ⟨C, hC, hweight⟩ :=
    exists_plusSaddleSmallRadius_weightedCoefficient_error
      hε horder
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ N hN y hy hyratio
  have hmoment := hweight ℓ hℓ N hN y hy
  have htail := saddleExpSeries_alternating_tail_bound
    hy (N + 1) (by
      push_cast
      linarith)
  have hsplit :
      (∑ n ∈ Finset.range (N + 1),
        ((-y) ^ n / (n.factorial : ℝ)) *
          plusSaddleSmallRadiusCoefficient ε ℓ n) =
        (∑ n ∈ Finset.range (N + 1),
          ((-y) ^ n / (n.factorial : ℝ)) *
            (plusSaddleSmallRadiusCoefficient ε ℓ n - 1)) +
        (∑ n ∈ Finset.range (N + 1),
          (-y) ^ n / (n.factorial : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hcoefficient :
      |∑ n ∈ Finset.range (N + 1),
        ((-y) ^ n / (n.factorial : ℝ)) *
          (plusSaddleSmallRadiusCoefficient ε ℓ n - 1)| ≤
      ∑ n ∈ Finset.range (N + 1),
        (y ^ n / (n.factorial : ℝ)) *
          |plusSaddleSmallRadiusCoefficient ε ℓ n - 1| := by
    calc
      |∑ n ∈ Finset.range (N + 1),
          ((-y) ^ n / (n.factorial : ℝ)) *
            (plusSaddleSmallRadiusCoefficient ε ℓ n - 1)| ≤
        ∑ n ∈ Finset.range (N + 1),
          |((-y) ^ n / (n.factorial : ℝ)) *
            (plusSaddleSmallRadiusCoefficient ε ℓ n - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.range (N + 1),
          (y ^ n / (n.factorial : ℝ)) *
            |plusSaddleSmallRadiusCoefficient ε ℓ n - 1| := by
          apply Finset.sum_congr rfl
          intro n hn
          have hfact : 0 < (n.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos n
          rw [abs_mul, abs_div, abs_pow,
            abs_neg, abs_of_nonneg hy,
            abs_of_pos hfact]
  rw [hsplit]
  calc
    |(∑ n ∈ Finset.range (N + 1),
          ((-y) ^ n / (n.factorial : ℝ)) *
            (plusSaddleSmallRadiusCoefficient ε ℓ n - 1)) +
        (∑ n ∈ Finset.range (N + 1),
          (-y) ^ n / (n.factorial : ℝ)) -
        Real.exp (-y)| =
      |(∑ n ∈ Finset.range (N + 1),
          ((-y) ^ n / (n.factorial : ℝ)) *
            (plusSaddleSmallRadiusCoefficient ε ℓ n - 1)) +
        ((∑ n ∈ Finset.range (N + 1),
          (-y) ^ n / (n.factorial : ℝ)) -
          Real.exp (-y))| := by
        congr 1
        ring
    _ ≤ |∑ n ∈ Finset.range (N + 1),
          ((-y) ^ n / (n.factorial : ℝ)) *
            (plusSaddleSmallRadiusCoefficient ε ℓ n - 1)| +
        |(∑ n ∈ Finset.range (N + 1),
          (-y) ^ n / (n.factorial : ℝ)) -
          Real.exp (-y)| := abs_add_le _ _
    _ ≤ (∑ n ∈ Finset.range (N + 1),
          (y ^ n / (n.factorial : ℝ)) *
            |plusSaddleSmallRadiusCoefficient ε ℓ n - 1|) +
        2 * (y ^ (N + 1) /
          ((N + 1).factorial : ℝ)) := by
        apply add_le_add hcoefficient
        rw [abs_sub_comm]
        exact htail
    _ ≤ (C / ℓ) *
          Real.exp (C * (N : ℝ) ^ 2 / ℓ) *
            (2 * y + y ^ 2) * Real.exp y +
          2 * (y ^ (N + 1) /
            ((N + 1).factorial : ℝ)) :=
        add_le_add hmoment (le_refl _)

theorem exists_plusSaddleSmallRadius_relativeFiniteResidue_error
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ℓ : ℝ), 0 < ℓ →
        ∀ N : ℕ, 2 * (N : ℝ) ≤ ℓ →
          ∀ y : ℝ, 0 ≤ y →
            2 * y ≤ (N : ℝ) + 2 →
              Real.exp y *
                |(∑ n ∈ Finset.range (N + 1),
                    ((-y) ^ n / (n.factorial : ℝ)) *
                      plusSaddleSmallRadiusCoefficient ε ℓ n) -
                  Real.exp (-y)| ≤
                (C / ℓ) *
                  Real.exp (C * (N : ℝ) ^ 2 / ℓ) *
                    (2 * y + y ^ 2) * Real.exp (2 * y) +
                2 * Real.exp y *
                  (y ^ (N + 1) /
                    ((N + 1).factorial : ℝ)) := by
  obtain ⟨C, hC, hfinite⟩ :=
    exists_plusSaddleSmallRadius_finiteResidue_error
      hε horder
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ N hN y hy hyratio
  have hbound := hfinite ℓ hℓ N hN y hy hyratio
  have hexp : 0 ≤ Real.exp y := (Real.exp_pos y).le
  calc
    Real.exp y *
        |(∑ n ∈ Finset.range (N + 1),
            ((-y) ^ n / (n.factorial : ℝ)) *
              plusSaddleSmallRadiusCoefficient ε ℓ n) -
          Real.exp (-y)| ≤
      Real.exp y *
        ((C / ℓ) *
          Real.exp (C * (N : ℝ) ^ 2 / ℓ) *
            (2 * y + y ^ 2) * Real.exp y +
          2 * (y ^ (N + 1) /
            ((N + 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound hexp
    _ = (C / ℓ) *
          Real.exp (C * (N : ℝ) ^ 2 / ℓ) *
            (2 * y + y ^ 2) * Real.exp (2 * y) +
          2 * Real.exp y *
            (y ^ (N + 1) /
              ((N + 1).factorial : ℝ)) := by
          rw [show Real.exp (2 * y) =
            Real.exp y * Real.exp y by
              rw [show 2 * y = y + y by ring,
                Real.exp_add]]
          ring

theorem upperGammaMeasureDensity_pos
    {ℓ η a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    0 < upperGammaMeasureDensity ℓ η a := by
  have hx : 0 < 2 * a / ℓ := by positivity
  have hden : 0 < 1 - Real.exp (-(2 * a / ℓ)) := by
    have he := Real.exp_lt_one_iff.mpr (show -(2 * a / ℓ) < 0 by linarith)
    linarith
  unfold upperGammaMeasureDensity
  exact div_pos (Real.exp_pos _) (mul_pos ha hden)

theorem upper_one_sub_cos_quadratic_lower
    {x : ℝ} (hx : |x| ≤ 1) :
    x ^ 2 / 4 ≤ 1 - Real.cos x := by
  have hnonnegative : 0 ≤ |x| := abs_nonneg x
  have hquartic := cos_le_quartic hnonnegative hx
  rw [Real.cos_abs] at hquartic
  have hsquare : |x| ^ 2 = x ^ 2 := by
    exact sq_abs x
  have hfourth : |x| ^ 4 = x ^ 4 := by
    calc
      |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [hsquare]
      _ = x ^ 4 := by ring
  rw [hsquare, hfourth] at hquartic
  have hx2 : x ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ hnonnegative hx 2
    simpa [hsquare] using! h
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x)
      (sub_nonneg.mpr hx2)]
  nlinarith

def upperGammaDampingIntegrand (ℓ η T a : ℝ) : ℝ :=
  (1 - Real.cos (a * T)) *
    upperGammaMeasureDensity ℓ η a

def upperGammaDamping (ℓ η T : ℝ) : ℝ :=
  ∫ a : ℝ in Ioi 0,
    upperGammaDampingIntegrand ℓ η T a

theorem upperGammaDampingIntegrand_integrable
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    IntegrableOn
      (upperGammaDampingIntegrand ℓ η T) (Ioi 0) := by
  have hvariance := upperGammaVarianceDensity_integrable
    hℓ hη
  have hmajor : IntegrableOn
      (fun a : ℝ => (T ^ 2 / 2) *
        (a ^ 2 * upperGammaMeasureDensity ℓ η a))
      (Ioi 0) :=
    hvariance.const_mul (T ^ 2 / 2)
  have hmeas : Measurable
      (upperGammaDampingIntegrand ℓ η T) := by
    unfold upperGammaDampingIntegrand
      upperGammaMeasureDensity
    fun_prop
  apply hmajor.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with a ha
  have hdensity := upperGammaMeasureDensity_pos
    (η := η) hℓ ha
  have hcos :
      0 ≤ 1 - Real.cos (a * T) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have hquad :
      1 - Real.cos (a * T) ≤ (a * T) ^ 2 / 2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos
      (x := a * T)]
  unfold upperGammaDampingIntegrand
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hcos hdensity.le)]
  calc
    (1 - Real.cos (a * T)) *
        upperGammaMeasureDensity ℓ η a ≤
      ((a * T) ^ 2 / 2) *
        upperGammaMeasureDensity ℓ η a :=
      mul_le_mul_of_nonneg_right hquad hdensity.le
    _ = (T ^ 2 / 2) *
        (a ^ 2 * upperGammaMeasureDensity ℓ η a) := by
      ring

theorem upperGammaDamping_nonneg
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (T : ℝ) :
    0 ≤ upperGammaDamping ℓ η T := by
  unfold upperGammaDamping
  apply setIntegral_nonneg measurableSet_Ioi
  intro a ha
  unfold upperGammaDampingIntegrand
  exact mul_nonneg
    (sub_nonneg.mpr (Real.cos_le_one _))
    (upperGammaMeasureDensity_pos
      (η := η) hℓ ha).le

theorem upperGammaDampingIntegrand_lower_on_window
    {ℓ η T a : ℝ}
    (hℓ : 0 < ℓ) (hη : 0 < η)
    (ha : 0 < a)
    (haη : a ≤ η⁻¹)
    (haT : a ≤ |T|⁻¹)
    (hT : T ≠ 0) :
    (ℓ / (8 * Real.exp 1)) * T ^ 2 ≤
      upperGammaDampingIntegrand ℓ η T a := by
  have hTa : |a * T| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    calc
      a * |T| ≤ |T|⁻¹ * |T| :=
        mul_le_mul_of_nonneg_right haT
          (abs_nonneg T)
      _ = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hT)
  have heta : η * a ≤ 1 := by
    calc
      η * a ≤ η * η⁻¹ :=
        mul_le_mul_of_nonneg_left haη hη.le
      _ = 1 := mul_inv_cancel₀ hη.ne'
  have hexp : (Real.exp 1)⁻¹ ≤
      Real.exp (-η * a) := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hvariance :=
    (upperGammaVarianceDensity_pointwise_bounds
      (η := η) hℓ ha).1
  have hcos := upper_one_sub_cos_quadratic_lower hTa
  have hdensity := upperGammaMeasureDensity_pos
    (η := η) hℓ ha
  have hquarter : 0 ≤ T ^ 2 / 4 := by positivity
  calc
    (ℓ / (8 * Real.exp 1)) * T ^ 2 =
        (T ^ 2 / 4) *
          ((ℓ / 2) * (Real.exp 1)⁻¹) := by
      field_simp [(Real.exp_pos 1).ne']
      ring
    _ ≤ (T ^ 2 / 4) *
          ((ℓ / 2) * Real.exp (-η * a)) := by
      gcongr
    _ ≤ (T ^ 2 / 4) *
          (a ^ 2 * upperGammaMeasureDensity ℓ η a) :=
      mul_le_mul_of_nonneg_left hvariance hquarter
    _ = ((a * T) ^ 2 / 4) *
          upperGammaMeasureDensity ℓ η a := by
      ring
    _ ≤ (1 - Real.cos (a * T)) *
          upperGammaMeasureDensity ℓ η a :=
      mul_le_mul_of_nonneg_right hcos hdensity.le
    _ = upperGammaDampingIntegrand ℓ η T a := rfl

theorem upperGammaDamping_lower_bound
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) :
    (ℓ / (8 * Real.exp 1)) *
        min (T ^ 2 / η) |T| ≤
      upperGammaDamping ℓ η T := by
  by_cases hT : T = 0
  · subst T
    simp [upperGammaDamping,
      upperGammaDampingIntegrand]
  · let q : ℝ := min η⁻¹ |T|⁻¹
    let c : ℝ :=
      (ℓ / (8 * Real.exp 1)) * T ^ 2
    have hq : 0 < q := by
      try dsimp [q]
      exact lt_min (inv_pos.mpr hη)
        (inv_pos.mpr (abs_pos.mpr hT))
    have hsubset : Ioc (0 : ℝ) q ⊆ Ioi 0 := by
      intro a ha
      exact ha.1
    have hfull :=
      upperGammaDampingIntegrand_integrable
        hℓ hη T
    have hsmall := hfull.mono_set hsubset
    have hconstant : IntegrableOn
        (fun _ : ℝ => c) (Ioc 0 q) :=
      integrableOn_const (by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
    have hpoint : ∀ a ∈ Ioc (0 : ℝ) q,
        c ≤ upperGammaDampingIntegrand ℓ η T a := by
      intro a ha
      apply upperGammaDampingIntegrand_lower_on_window
        hℓ hη ha.1
      · exact ha.2.trans (min_le_left _ _)
      · exact ha.2.trans (min_le_right _ _)
      · exact hT
    have hmono :=
      setIntegral_mono_on hconstant hsmall
        measurableSet_Ioc hpoint
    have hnonnegative :
        0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
          upperGammaDampingIntegrand ℓ η T := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi]
        with a ha
      unfold upperGammaDampingIntegrand
      exact mul_nonneg
        (sub_nonneg.mpr (Real.cos_le_one _))
        (upperGammaMeasureDensity_pos
          (η := η) hℓ ha).le
    have haesubset :
        Ioc (0 : ℝ) q ≤ᶠ[ae (volume : Measure ℝ)]
          Ioi 0 :=
      Filter.Eventually.of_forall fun a ha => hsubset ha
    have hrestrict :=
      setIntegral_mono_set hfull hnonnegative haesubset
    have hmeasure :
        (volume : Measure ℝ).real (Ioc (0 : ℝ) q) = q := by
      change ((volume : Measure ℝ)
        (Ioc (0 : ℝ) q)).toReal = q
      rw [Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
      simp
    have hconstintegral :
        (∫ a : ℝ in Ioc (0 : ℝ) q, c) = q * c := by
      rw [setIntegral_const, hmeasure]
      rfl
    have hmin :
        q * T ^ 2 = min (T ^ 2 / η) |T| := by
      try dsimp [q]
      rw [min_mul_of_nonneg η⁻¹ |T|⁻¹
        (sq_nonneg T)]
      congr 1
      · simp [div_eq_mul_inv, mul_comm]
      · have hTabs : |T| ≠ 0 := abs_ne_zero.mpr hT
        calc
          |T|⁻¹ * T ^ 2 = |T|⁻¹ * |T| ^ 2 := by
            rw [sq_abs]
          _ = |T| := by
            field_simp [hTabs]
    calc
      (ℓ / (8 * Real.exp 1)) *
          min (T ^ 2 / η) |T| = q * c := by
        try dsimp [c]
        rw [← hmin]
        ring
      _ = ∫ a : ℝ in Ioc (0 : ℝ) q, c :=
        hconstintegral.symm
      _ ≤ ∫ a : ℝ in Ioc (0 : ℝ) q,
          upperGammaDampingIntegrand ℓ η T a :=
        hmono
      _ ≤ ∫ a : ℝ in Ioi 0,
          upperGammaDampingIntegrand ℓ η T a :=
        hrestrict
      _ = upperGammaDamping ℓ η T := rfl

def upperSaddleDamping (ε ℓ δ T : ℝ) : ℝ :=
  upperGammaDamping ℓ (2 + δ) T +
    positiveShellDamping ε ℓ δ T -
      upperShortShellDamping ε ℓ δ T

def upperSaddleVariance (ε ℓ δ : ℝ) : ℝ :=
  upperGammaVariance ℓ (2 + δ) +
    upperNetShellVariance ε δ

def upperSaddleThirdMoment (ε ℓ δ : ℝ) : ℝ :=
  upperGammaThirdMoment ℓ (2 + δ) +
    upperNetShellThirdMoment ε δ

theorem eventually_upperSaddleDamping_gamma_add_shell
    : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ ℓ : ℝ, 0 < ℓ →
          ∀ δ : ℝ, ε / 2 ≤ δ →
            ∀ T : ℝ,
              upperGammaDamping ℓ (2 + δ) T +
                (99 / 100 : ℝ) *
                  positiveShellDamping ε ℓ δ T ≤
                upperSaddleDamping ε ℓ δ T := by
  filter_upwards [eventually_upper_shortShell_domination]
    with ε hdom
  intro ℓ hℓ δ hδ T
  have hshort := hdom ℓ hℓ.le δ hδ T
  unfold upperSaddleDamping
  linarith

theorem eventually_upperSaddleVariance_bounds
    : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ ℓ : ℝ, 0 < ℓ →
          ∀ δ : ℝ, ε / 2 ≤ δ →
            1 / (2 * (2 + δ)) +
                (99 / 100 : ℝ) *
                  upperPositiveShellVariance ε δ ≤
              upperSaddleVariance ε ℓ δ ∧
            upperSaddleVariance ε ℓ δ ≤
              (1 / (2 * (2 + δ)) +
                1 / (ℓ * (2 + δ) ^ 2)) +
                  upperPositiveShellVariance ε δ := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_upper_netShellVariance_bounds]
    with ε hε hnet
  change 0 < ε at hε
  intro ℓ hℓ δ hδ
  have hη : 0 < 2 + δ := by
    nlinarith
  obtain ⟨hγlow, hγhigh⟩ :=
    upperGammaVariance_bounds hℓ hη
  obtain ⟨hslow, hshigh⟩ :=
    hnet δ hδ
  unfold upperSaddleVariance
  exact ⟨add_le_add hγlow hslow,
    add_le_add hγhigh hshigh⟩

theorem upperPositiveShellVariance_pos
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 < upperPositiveShellVariance ε δ := by
  have hB : 0 < shellLocation ε := by
    unfold shellLocation
    positivity
  have hlower :=
    (upperPositiveShellVariance_bounds hε hδ).1
  have hpositive :
      0 < (1 / 2 : ℝ) *
        (shellLocation ε) ^ 2 *
          shellWeight ε *
            Real.exp (δ * shellLocation ε) := by
    exact mul_pos
      (mul_pos
        (mul_pos (by norm_num)
          (sq_pos_of_pos hB))
        (shellWeight_pos ε))
      (Real.exp_pos _)
  exact hpositive.trans_le hlower

theorem eventually_upperSaddleVariance_pos
    : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ ℓ : ℝ, 0 < ℓ →
          ∀ δ : ℝ, ε / 2 ≤ δ →
            0 < upperSaddleVariance ε ℓ δ := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_upperSaddleVariance_bounds]
    with ε hε hbound
  change 0 < ε at hε
  intro ℓ hℓ δ hδ
  have hδnonnegative : 0 ≤ δ := by
    nlinarith
  have hη : 0 < 2 + δ := by
    linarith
  have hshell :=
    upperPositiveShellVariance_pos hε hδnonnegative
  have hpositive :
      0 < 1 / (2 * (2 + δ)) +
        (99 / 100 : ℝ) *
          upperPositiveShellVariance ε δ := by
    positivity
  exact hpositive.trans_le
    (hbound ℓ hℓ δ hδ).1

theorem upperGammaThirdMoment_le_two_mul_variance
    {ℓ η : ℝ} (hℓ : 1 ≤ ℓ) (hη : 2 ≤ η) :
    upperGammaThirdMoment ℓ η ≤
      2 * upperGammaVariance ℓ η := by
  have hℓpositive : 0 < ℓ := by linarith
  have hηpositive : 0 < η := by linarith
  have hγthird :=
    (upperGammaThirdMoment_bounds hℓpositive hηpositive).2
  have hγvariance :=
    (upperGammaVariance_bounds hℓpositive hηpositive).1
  have hfirst :
      1 / (2 * η ^ 2) ≤ 1 / (2 * η) := by
    apply (div_le_div_iff₀
      (show 0 < 2 * η ^ 2 by positivity)
      (show 0 < 2 * η by positivity)).2
    nlinarith [mul_nonneg hηpositive.le
      (show 0 ≤ η - 1 by linarith)]
  have hηsquare : 4 ≤ η ^ 2 := by
    nlinarith [sq_nonneg (η - 2)]
  have hsquare : 4 ≤ ℓ * η ^ 2 := by
    calc
      (4 : ℝ) ≤ η ^ 2 := hηsquare
      _ ≤ ℓ * η ^ 2 := by
        nlinarith [mul_nonneg
          (show 0 ≤ ℓ - 1 by linarith)
          (sq_nonneg η)]
  have hsecond :
      2 / (ℓ * η ^ 3) ≤ 1 / (2 * η) := by
    apply (div_le_div_iff₀
      (show 0 < ℓ * η ^ 3 by positivity)
      (show 0 < 2 * η by positivity)).2
    have hscaled :=
      mul_le_mul_of_nonneg_right hsquare hηpositive.le
    nlinarith
  calc
    upperGammaThirdMoment ℓ η ≤
        1 / (2 * η ^ 2) +
          2 / (ℓ * η ^ 3) := hγthird
    _ ≤ 2 * (1 / (2 * η)) := by
      linarith
    _ ≤ 2 * upperGammaVariance ℓ η := by
      linarith

def upperSaddleShellThirdCoefficient (ε : ℝ) : ℝ :=
  shellLocation ε + 1 + shortEndpoint ε / 100

theorem eventually_upperSaddleThirdMoment_le_variance
    : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ ℓ : ℝ, 1 ≤ ℓ →
          ∀ δ : ℝ, ε / 2 ≤ δ →
            upperSaddleThirdMoment ε ℓ δ ≤
              (2 + (100 / 99 : ℝ) *
                upperSaddleShellThirdCoefficient ε) *
                  upperSaddleVariance ε ℓ δ := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_upper_netShellVariance_bounds,
    eventually_upper_netShellThirdMoment_bound]
    with ε hε horder hnet hthird
  change 0 < ε at hε
  intro ℓ hℓ δ hδ
  have hℓpositive : 0 < ℓ := by linarith
  have hδnonnegative : 0 ≤ δ := by
    nlinarith
  have hη : 2 ≤ 2 + δ := by
    linarith
  have hηpositive : 0 < 2 + δ := by
    linarith
  have hgamma :=
    upperGammaThirdMoment_le_two_mul_variance
      hℓ hη
  obtain ⟨hnetlower, hnetupper⟩ :=
    hnet δ hδ
  have hpositiveShell :=
    upperPositiveShellVariance_pos hε hδnonnegative
  have hnetnonnegative :
      0 ≤ upperNetShellVariance ε δ := by
    nlinarith
  have hgammavariance :
      0 ≤ upperGammaVariance ℓ (2 + δ) := by
    have h := (upperGammaVariance_bounds
      hℓpositive hηpositive).1
    have hpositive : 0 < 1 / (2 * (2 + δ)) := by
      positivity
    exact hpositive.le.trans h
  have hshortEndpoint : 0 ≤ shortEndpoint ε := by
    have hcutoff : 0 < shortCutoff ε := by
      unfold shortCutoff
      positivity
    exact (hcutoff.trans_le horder).le
  have hB : 0 ≤ shellLocation ε := by
    unfold shellLocation
    positivity
  have hC : 0 ≤ upperSaddleShellThirdCoefficient ε := by
    unfold upperSaddleShellThirdCoefficient
    positivity
  have htransfer :
      upperPositiveShellVariance ε δ ≤
        (100 / 99 : ℝ) *
          upperNetShellVariance ε δ := by
    nlinarith
  have hthirdshell :
      upperNetShellThirdMoment ε δ ≤
        (100 / 99 : ℝ) *
          upperSaddleShellThirdCoefficient ε *
            upperNetShellVariance ε δ := by
    calc
      upperNetShellThirdMoment ε δ ≤
          upperSaddleShellThirdCoefficient ε *
            upperPositiveShellVariance ε δ := by
        simpa [upperSaddleShellThirdCoefficient] using! hthird δ hδ
      _ ≤ upperSaddleShellThirdCoefficient ε *
            ((100 / 99 : ℝ) *
              upperNetShellVariance ε δ) :=
        mul_le_mul_of_nonneg_left htransfer hC
      _ = (100 / 99 : ℝ) *
          upperSaddleShellThirdCoefficient ε *
            upperNetShellVariance ε δ := by
        ring
  unfold upperSaddleThirdMoment upperSaddleVariance
  nlinarith [mul_nonneg hC hgammavariance,
    mul_nonneg hC hnetnonnegative]

theorem upperShortMargin_mul_exp_antitone
    {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn
      (fun a : ℝ =>
        shortMargin ε a * Real.exp (ε * a))
      (Ici (0 : ℝ)) := by
  let f : ℝ → ℝ := fun a =>
    shortMargin ε a * Real.exp (ε * a)
  have hderiv (a : ℝ) :
      HasDerivAt f
        (ε * Real.exp (ε * a) *
          (shortMargin ε a - 10)) a := by
    have hmargin : HasDerivAt
        (fun x : ℝ => shortMargin ε x)
        (-(10 * ε)) a := by
      have h :=
        (hasDerivAt_const a (1 : ℝ)).sub
          ((hasDerivAt_const a (10 * ε)).mul
            ((hasDerivAt_const a (1 : ℝ)).add
              (hasDerivAt_id a)))
      convert! h using 1; simp [Pi.add_apply, id]
    have hexp : HasDerivAt
        (fun x : ℝ => Real.exp (ε * x))
        (Real.exp (ε * a) * ε) a := by
      convert! ((hasDerivAt_id a).const_mul ε).exp
        using 1; simp [id]
    have h := hmargin.mul hexp
    convert! h using 1; simp; ring
  apply antitoneOn_of_deriv_nonpos
    (convex_Ici (0 : ℝ))
  · have hc : Continuous f := by
      try dsimp [f]
      unfold shortMargin
      fun_prop
    exact hc.continuousOn
  · intro a ha
    exact (hderiv a).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [(hderiv a).deriv]
    have ha0 : 0 ≤ a := by
      have h := interior_subset ha
      exact h
    have hmargin : shortMargin ε a ≤ 1 := by
      unfold shortMargin
      nlinarith [mul_nonneg hε.le
        (show 0 ≤ 1 + a by linarith)]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hε.le (Real.exp_pos _).le)
      (by linarith)

theorem upperShortMargin_mul_exp_le_zero_value
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    shortMargin ε a * Real.exp (ε * a) ≤
      1 - 10 * ε := by
  have h := upperShortMargin_mul_exp_antitone hε
    (show (0 : ℝ) ∈ Ici 0 by simp)
    (show a ∈ Ici 0 from ha) ha
  simpa [shortMargin] using! h

theorem upperFirstBranch_shortRatio_le
    {ε u a : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a)
    (hulower : -1 ≤ u)
    (huupper : u ≤ 1 + ε / 2)
    (hmargin : 0 ≤ shortMargin ε a) :
    shortMargin ε a *
        Real.exp ((u - 1) * a) *
          (Real.cosh (u * a) / Real.cosh a) ≤
      1 - 4 * ε := by
  have hmarginupper :
      shortMargin ε a ≤ 1 - 10 * ε := by
    unfold shortMargin
    nlinarith [mul_nonneg hε.le ha]
  by_cases hubounded : u ≤ 1
  · have huexp :
        Real.exp ((u - 1) * a) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hubounded) ha
    have huabs : |u| ≤ 1 :=
      (abs_le).mpr ⟨hulower, hubounded⟩
    have hcosh : Real.cosh (u * a) ≤ Real.cosh a := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul, abs_of_nonneg ha]
      exact (mul_le_mul_of_nonneg_right huabs ha).trans
        (by simp)
    have hratio :
        Real.cosh (u * a) / Real.cosh a ≤ 1 := by
      exact (div_le_one (Real.cosh_pos a)).mpr hcosh
    calc
      shortMargin ε a *
          Real.exp ((u - 1) * a) *
            (Real.cosh (u * a) / Real.cosh a) ≤
        shortMargin ε a * 1 * 1 := by
          gcongr
      _ = shortMargin ε a := by ring
      _ ≤ 1 - 10 * ε := hmarginupper
      _ ≤ 1 - 4 * ε := by linarith
  · have hugreater : 1 ≤ u :=
      (le_of_not_ge hubounded)
    have hδ : 0 ≤ u - 1 := by linarith
    have hratio :
        Real.cosh (u * a) / Real.cosh a ≤
          Real.exp ((u - 1) * a) := by
      convert! cosh_ratio_upper ha hδ using 1; ring_nf
    have hdouble :
        Real.exp (2 * (u - 1) * a) ≤
          Real.exp (ε * a) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg
        (show 0 ≤ ε - 2 * (u - 1) by linarith)
        ha]
    calc
      shortMargin ε a *
          Real.exp ((u - 1) * a) *
            (Real.cosh (u * a) / Real.cosh a) ≤
        shortMargin ε a *
          Real.exp ((u - 1) * a) *
            Real.exp ((u - 1) * a) := by
          gcongr
      _ = shortMargin ε a *
          Real.exp (2 * (u - 1) * a) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
      _ ≤ shortMargin ε a *
          Real.exp (ε * a) :=
        mul_le_mul_of_nonneg_left hdouble hmargin
      _ ≤ 1 - 10 * ε :=
        upperShortMargin_mul_exp_le_zero_value
          hε ha
      _ ≤ 1 - 4 * ε := by linarith

theorem upperFirstBranch_shortMeasure_pointwise
    {ε ℓ u a : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ) (ha : 0 < a)
    (hulower : -1 ≤ u)
    (huupper : u ≤ 1 + ε / 2)
    (hmargin : 0 ≤ shortMargin ε a) :
    ℓ * (-shortShellDensity ε a) * Real.cosh (u * a) ≤
      (1 - 4 * ε) *
        upperGammaMeasureDensity ℓ (1 + u) a := by
  have hfactor : 0 ≤ 1 - 4 * ε := by
    linarith
  have hratio := upperFirstBranch_shortRatio_le
    hε ha.le hulower huupper hmargin
  have hvariance :=
    (upperGammaVarianceDensity_pointwise_bounds
      (η := 1 + u) hℓ ha).1
  have hbase :
      (ℓ / 2) * Real.exp (-(1 + u) * a) /
          a ^ 2 ≤
        upperGammaMeasureDensity ℓ (1 + u) a := by
    apply (div_le_iff₀
      (sq_pos_of_pos ha)).2
    nlinarith
  have hbasepositive :
      0 ≤ (ℓ / 2) *
        Real.exp (-(1 + u) * a) / a ^ 2 := by
    positivity
  have hidentity :
      ℓ * (-shortShellDensity ε a) *
          Real.cosh (u * a) =
        (shortMargin ε a *
          Real.exp ((u - 1) * a) *
            (Real.cosh (u * a) / Real.cosh a)) *
          ((ℓ / 2) * Real.exp (-(1 + u) * a) /
            a ^ 2) := by
    have hexp :
        Real.exp (a * (u - 1)) *
          Real.exp (-(a * (1 + u))) =
            Real.exp (-(2 * a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold shortShellDensity
    field_simp [ha.ne', (Real.cosh_pos a).ne']
    rw [← hexp]
    ring
  rw [hidentity]
  calc
    (shortMargin ε a *
        Real.exp ((u - 1) * a) *
          (Real.cosh (u * a) / Real.cosh a)) *
        ((ℓ / 2) * Real.exp (-(1 + u) * a) /
          a ^ 2) ≤
      (1 - 4 * ε) *
        ((ℓ / 2) * Real.exp (-(1 + u) * a) /
          a ^ 2) :=
      mul_le_mul_of_nonneg_right hratio hbasepositive
    _ ≤ (1 - 4 * ε) *
          upperGammaMeasureDensity ℓ (1 + u) a :=
      mul_le_mul_of_nonneg_left hbase hfactor

theorem upperFirstBranch_shortDamping_le_gamma
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (T : ℝ) :
    upperShortShellDamping ε ℓ (u - 1) T ≤
      (1 - 4 * ε) * upperGammaDamping ℓ (1 + u) T := by
  let a₀ : ℝ := shortCutoff ε
  let A : ℝ := shortEndpoint ε
  let η : ℝ := 1 + u
  have hη : 0 < η := by
    try dsimp [η]
    linarith
  have ha₀ : 0 < a₀ := by
    try dsimp [a₀, shortCutoff]
    positivity
  have hfactor : 0 ≤ 1 - 4 * ε := by
    linarith
  have hsubset : Ioc a₀ A ⊆ Ioi (0 : ℝ) := by
    intro a ha
    exact ha₀.trans ha.1
  have hgamma :=
    upperGammaDampingIntegrand_integrable hℓ hη T
  have hgammaOn : IntegrableOn
      (upperGammaDampingIntegrand ℓ η T)
      (Ioc a₀ A) :=
    hgamma.mono_set hsubset
  have hscaledOn : IntegrableOn
      (fun a : ℝ => (1 - 4 * ε) *
        upperGammaDampingIntegrand ℓ η T a)
      (Ioc a₀ A) :=
    hgammaOn.const_mul (1 - 4 * ε)
  have hs := shortShellDensity_intervalIntegrable hε horder
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh (u * a)) := by
    fun_prop
  have hosc : Continuous
      (fun a : ℝ => 1 - Real.cos (a * T)) := by
    fun_prop
  have hshortInterval : IntervalIntegrable
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (u * a) *
            (1 - Real.cos (a * T)))
      volume a₀ A := by
    have hneg : IntervalIntegrable
        (fun a : ℝ => -shortShellDensity ε a)
        volume a₀ A := by
      simpa [a₀, A, Pi.neg_apply] using! hs.neg
    have hconst := hneg.const_mul ℓ
    have hwithCosh :=
      hconst.mul_continuousOn hcosh.continuousOn
    exact hwithCosh.mul_continuousOn hosc.continuousOn
  have hshortOn : IntegrableOn
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (u * a) *
            (1 - Real.cos (a * T)))
      (Ioc a₀ A) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (show a₀ ≤ A by exact horder)).mp hshortInterval
  have hpoint (a : ℝ) (ha : a ∈ Ioc a₀ A) :
      ℓ * (-shortShellDensity ε a) *
          Real.cosh (u * a) *
            (1 - Real.cos (a * T)) ≤
        (1 - 4 * ε) *
          upperGammaDampingIntegrand ℓ η T a := by
    have hcomparison :=
      upperFirstBranch_shortMeasure_pointwise
        hε hεsmall hℓ (ha₀.trans ha.1)
        hulower.le huupper
        (hmargin a ⟨ha.1.le, ha.2⟩)
    have hoscNonneg : 0 ≤ 1 - Real.cos (a * T) :=
      sub_nonneg.mpr (Real.cos_le_one _)
    have hmul :=
      mul_le_mul_of_nonneg_right hcomparison hoscNonneg
    simpa [upperGammaDampingIntegrand, η, mul_assoc,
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
      upperShortShellDamping ε ℓ (u - 1) T =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (u * a) *
              (1 - Real.cos (a * T)) := by
    unfold upperShortShellDamping
    have hu : 1 + (u - 1) = u := by ring
    rw [hu, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le horder]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a ha
    ring
  calc
    upperShortShellDamping ε ℓ (u - 1) T =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (u * a) *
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
    _ = (1 - 4 * ε) *
          upperGammaDamping ℓ (1 + u) T := by
      rfl

theorem positiveShellDamping_nonneg
    {ε ℓ δ T : ℝ}
    (hℓ : 0 ≤ ℓ) :
    0 ≤ positiveShellDamping ε ℓ δ T := by
  unfold positiveShellDamping
  apply mul_nonneg hℓ
  apply intervalIntegral.integral_nonneg
    (show shellLocation ε ≤ shellLocation ε + 1 by linarith)
  intro a ha
  unfold positiveShellDensity
  exact mul_nonneg
    (mul_nonneg
      (div_nonneg (shellWeight_pos ε).le
        (Real.cosh_pos a).le)
      (Real.cosh_pos _).le)
    (sub_nonneg.mpr (Real.cos_le_one _))

def upperFirstBranchSaddleDamping
    (ε ℓ u T : ℝ) : ℝ :=
  upperGammaDamping ℓ (1 + u) T +
    positiveShellDamping ε ℓ (u - 1) T -
      upperShortShellDamping ε ℓ (u - 1) T

theorem upperFirstBranchSaddleDamping_lower_bound
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (T : ℝ) :
    4 * ε * upperGammaDamping ℓ (1 + u) T ≤
      upperFirstBranchSaddleDamping ε ℓ u T := by
  have hshort := upperFirstBranch_shortDamping_le_gamma
    hε hεsmall hℓ hulower huupper horder hmargin T
  have hpositive := positiveShellDamping_nonneg
    (ε := ε) (δ := u - 1) (T := T) hℓ.le
  unfold upperFirstBranchSaddleDamping
  nlinarith

theorem saddle_shifted_complexCos_re
    (a T u : ℝ) :
    (Complex.cos
      ((a : ℂ) * ((T : ℂ) + Complex.I * (u : ℂ)))).re =
      Real.cos (a * T) * Real.cosh (a * u) := by
  have harg :
      (a : ℂ) * ((T : ℂ) + Complex.I * (u : ℂ)) =
        ((a * T : ℝ) : ℂ) +
          ((a * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.cos_add, Complex.cos_mul_I,
    Complex.sin_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, mul_one]

theorem saddle_complexShellInterval_re
    (w : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b))
    (T u : ℝ) :
    (∫ x in a..b,
      (w x : ℂ) *
        (Complex.cos
          ((x : ℂ) *
            ((T : ℂ) + Complex.I * (u : ℂ))) - 1)).re =
      ∫ x in a..b,
        w x *
          (Real.cos (x * T) * Real.cosh (x * u) - 1) := by
  let F : ℝ → ℂ := fun x =>
    (w x : ℂ) *
      (Complex.cos
        ((x : ℂ) *
          ((T : ℂ) + Complex.I * (u : ℂ))) - 1)
  have hwcomplex : ContinuousOn
      (fun x : ℝ => (w x : ℂ))
      (Icc a b) :=
    Complex.ofRealCLM.continuous.comp_continuousOn hw
  have hkernel : Continuous
      (fun x : ℝ =>
        Complex.cos
          ((x : ℂ) *
            ((T : ℂ) + Complex.I * (u : ℂ))) - 1) := by
    fun_prop
  have hF : IntervalIntegrable F volume a b := by
    exact (hwcomplex.mul hkernel.continuousOn).intervalIntegrable_of_Icc
      hab
  calc
    (∫ x in a..b,
      (w x : ℂ) *
        (Complex.cos
          ((x : ℂ) *
            ((T : ℂ) + Complex.I * (u : ℂ))) - 1)).re =
      ∫ x in a..b, (F x).re := by
        exact (Complex.reCLM.intervalIntegral_comp_comm hF).symm
    _ = ∫ x in a..b,
        w x *
          (Real.cos (x * T) * Real.cosh (x * u) - 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      try dsimp [F]
      rw [Complex.mul_re, Complex.sub_re,
        saddle_shifted_complexCos_re]
      simp

theorem shortShellDensity_continuousOn_support
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (shortShellDensity ε)
      (Icc (shortCutoff ε) (shortEndpoint ε)) := by
  have hn : Continuous
      (fun a : ℝ =>
        shortMargin ε a * Real.exp (-2 * a)) := by
    unfold shortMargin
    fun_prop
  have hd : Continuous
      (fun a : ℝ =>
        2 * a ^ 2 * Real.cosh a) := by
    fun_prop
  unfold shortShellDensity
  exact (hn.continuousOn.div hd.continuousOn
    (fun a ha => by
      have hcutoff : 0 < shortCutoff ε := by
        unfold shortCutoff
        positivity
      have ha0 : 0 < a := hcutoff.trans_le ha.1
      positivity)).neg

theorem mellinShellPhase_shifted_re
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (T u : ℝ) :
    (mellinShellPhase ε
      ((T : ℂ) + Complex.I * (u : ℂ))).re =
      (∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a *
          (Real.cos (a * T) * Real.cosh (a * u) - 1)) +
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a *
          (Real.cos (a * T) * Real.cosh (a * u) - 1)) := by
  unfold mellinShellPhase
  rw [Complex.add_re]
  congr 1
  · exact saddle_complexShellInterval_re
      (shortShellDensity ε) horder
      (shortShellDensity_continuousOn_support hε) T u
  · exact saddle_complexShellInterval_re
      (positiveShellDensity ε)
      (show shellLocation ε ≤ shellLocation ε + 1 by
        linarith)
      (positiveShellDensity_continuous ε).continuousOn T u

theorem saddle_shellInterval_hyperbolic_sub_oscillatory
    (w : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b))
    (T u : ℝ) :
    (∫ x in a..b,
        w x * (Real.cosh (x * u) - 1)) -
      (∫ x in a..b,
        w x *
          (Real.cos (x * T) * Real.cosh (x * u) - 1)) =
      ∫ x in a..b,
        w x * Real.cosh (x * u) *
          (1 - Real.cos (x * T)) := by
  have hhyper : ContinuousOn
      (fun x : ℝ =>
        w x * (Real.cosh (x * u) - 1))
      (Icc a b) := by
    apply hw.mul
    exact (by fun_prop :
      Continuous (fun x : ℝ =>
        Real.cosh (x * u) - 1)).continuousOn
  have hosc : ContinuousOn
      (fun x : ℝ =>
        w x *
          (Real.cos (x * T) * Real.cosh (x * u) - 1))
      (Icc a b) := by
    apply hw.mul
    exact (by fun_prop :
      Continuous (fun x : ℝ =>
        Real.cos (x * T) * Real.cosh (x * u) - 1)).continuousOn
  rw [← intervalIntegral.integral_sub
    (hhyper.intervalIntegrable_of_Icc hab)
    (hosc.intervalIntegrable_of_Icc hab)]
  apply intervalIntegral.integral_congr
  intro x hx
  ring

theorem saddleShellPhase_damping_identity
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ T u : ℝ) :
    ℓ *
      (realHyperbolicShellPhase ε u -
        (mellinShellPhase ε
          ((T : ℂ) + Complex.I * (u : ℂ))).re) =
      positiveShellDamping ε ℓ (u - 1) T -
        upperShortShellDamping ε ℓ (u - 1) T := by
  have hshort :=
    saddle_shellInterval_hyperbolic_sub_oscillatory
      (shortShellDensity ε) horder
      (shortShellDensity_continuousOn_support hε) T u
  have hpositive :=
    saddle_shellInterval_hyperbolic_sub_oscillatory
      (positiveShellDensity ε)
      (show shellLocation ε ≤ shellLocation ε + 1 by
        linarith)
      (positiveShellDensity_continuous ε).continuousOn T u
  rw [mellinShellPhase_shifted_re hε horder T u]
  unfold realHyperbolicShellPhase
    positiveShellDamping upperShortShellDamping
  have hu : 1 + (u - 1) = u := by ring
  simp only [hu]
  have hshortNormalized :
      (∫ a in shortCutoff ε..shortEndpoint ε,
        (-shortShellDensity ε a) *
          Real.cosh (u * a) *
            (1 - Real.cos (a * T))) =
        -(∫ a in shortCutoff ε..shortEndpoint ε,
          shortShellDensity ε a *
            Real.cosh (a * u) *
              (1 - Real.cos (a * T))) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro a ha
    change
      -shortShellDensity ε a * Real.cosh (u * a) *
          (1 - Real.cos (a * T)) =
        -(shortShellDensity ε a * Real.cosh (a * u) *
          (1 - Real.cos (a * T)))
    rw [mul_comm u a]
    ring
  have hpositiveNormalized :
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a *
          Real.cosh (u * a) *
            (1 - Real.cos (a * T))) =
        ∫ a in shellLocation ε..shellLocation ε + 1,
          positiveShellDensity ε a *
            Real.cosh (a * u) *
              (1 - Real.cos (a * T)) := by
    apply intervalIntegral.integral_congr
    intro a ha
    change
      positiveShellDensity ε a * Real.cosh (u * a) *
          (1 - Real.cos (a * T)) =
        positiveShellDensity ε a * Real.cosh (a * u) *
          (1 - Real.cos (a * T))
    rw [mul_comm u a]
  rw [hshortNormalized, hpositiveNormalized]
  linear_combination ℓ * hshort + ℓ * hpositive

#print axioms saddleShellPhase_damping_identity

end

end CohnElkies

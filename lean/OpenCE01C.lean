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
import OpenCE01B

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace Topology

theorem plusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N)
    (hpole : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    plusSaddleFiniteRapidPoleRegularPart ε ℓ N z =
      plusSaddleFiniteRapidPoleSubtraction ε ℓ N z := by
  unfold plusSaddleFiniteRapidPoleRegularPart
    plusSaddleFiniteRapidPoleSubtraction
  rw [plusSaddleFinitePoleRegularPart_eq_subtraction_of_not_pole
    hε horder ℓ N hz hpole]
  unfold plusSaddleFinitePoleSubtraction
  have hsum :
      (∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n /
          (z + ((2 * n : ℕ) : ℂ))) +
      (∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n *
          saddleGaussianPoleSlope
            (z + ((2 * n : ℕ) : ℂ))) =
      ∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n *
          saddleGaussianPoleRepresentative n z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hcoordinate :
        z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
      intro hzero
      apply hpole n
      linear_combination hzero
    rw [saddleGaussianPoleSlope_eq_of_ne hcoordinate]
    unfold saddleGaussianPoleRepresentative
    field_simp [hcoordinate]
    ring
  linear_combination -hsum

theorem minusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N)
    (hpole : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    minusSaddleFiniteRapidPoleRegularPart ε ℓ N z =
      minusSaddleFiniteRapidPoleSubtraction ε ℓ N z := by
  unfold minusSaddleFiniteRapidPoleRegularPart
    minusSaddleFiniteRapidPoleSubtraction
  rw [minusSaddleFinitePoleRegularPart_eq_subtraction_of_not_pole
    hε horder ℓ N hz hpole]
  unfold minusSaddleFinitePoleSubtraction
  have hsum :
      (∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n /
          (z + ((2 * n : ℕ) : ℂ))) +
      (∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n *
          saddleGaussianPoleSlope
            (z + ((2 * n : ℕ) : ℂ))) =
      ∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n *
          saddleGaussianPoleRepresentative n z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hcoordinate :
        z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
      intro hzero
      apply hpole n
      linear_combination hzero
    rw [saddleGaussianPoleSlope_eq_of_ne hcoordinate]
    unfold saddleGaussianPoleRepresentative
    field_simp [hcoordinate]
    ring
  linear_combination -hsum

def plusSaddleFiniteRapidContourIntegrand
    (ε ℓ : ℝ) (N : ℕ) (r : ℝ) (z : ℂ) : ℂ :=
  saddleMellinInversePower r z *
    plusSaddleFiniteRapidPoleRegularPart ε ℓ N z

def minusSaddleFiniteRapidContourIntegrand
    (ε ℓ : ℝ) (N : ℕ) (r : ℝ) (z : ℂ) : ℂ :=
  saddleMellinInversePower r z *
    minusSaddleFiniteRapidPoleRegularPart ε ℓ N z

theorem plusSaddleFiniteRapidContourIntegrand_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ
      (plusSaddleFiniteRapidContourIntegrand ε ℓ N r)
      (saddleFinitePoleHalfPlane N) := by
  unfold plusSaddleFiniteRapidContourIntegrand
  exact (saddleMellinInversePower_differentiable hr).differentiableOn.mul
    (plusSaddleFiniteRapidPoleRegularPart_differentiableOn
      hε horder ℓ N)

theorem minusSaddleFiniteRapidContourIntegrand_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ
      (minusSaddleFiniteRapidContourIntegrand ε ℓ N r)
      (saddleFinitePoleHalfPlane N) := by
  unfold minusSaddleFiniteRapidContourIntegrand
  exact (saddleMellinInversePower_differentiable hr).differentiableOn.mul
    (minusSaddleFiniteRapidPoleRegularPart_differentiableOn
      hε horder ℓ N)

theorem plusSaddleFiniteRapidContourIntegrand_boundary_rectangle
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r)
    (z w : ℂ)
    (hz : z ∈ saddleFinitePoleHalfPlane N)
    (hw : w ∈ saddleFinitePoleHalfPlane N) :
    (∫ x : ℝ in z.re..w.re,
      plusSaddleFiniteRapidContourIntegrand ε ℓ N r
        (x + z.im * Complex.I)) -
    (∫ x : ℝ in z.re..w.re,
      plusSaddleFiniteRapidContourIntegrand ε ℓ N r
        (x + w.im * Complex.I)) +
    Complex.I •
      (∫ y : ℝ in z.im..w.im,
        plusSaddleFiniteRapidContourIntegrand ε ℓ N r
          (w.re + y * Complex.I)) -
    Complex.I •
      (∫ y : ℝ in z.im..w.im,
        plusSaddleFiniteRapidContourIntegrand ε ℓ N r
          (z.re + y * Complex.I)) = 0 := by
  refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (plusSaddleFiniteRapidContourIntegrand ε ℓ N r) z w ?_
  exact (plusSaddleFiniteRapidContourIntegrand_differentiableOn
    hε horder ℓ N hr).mono
      (saddleFinitePoleHalfPlane_reProdIm_subset hz hw)

theorem minusSaddleFiniteRapidContourIntegrand_boundary_rectangle
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r)
    (z w : ℂ)
    (hz : z ∈ saddleFinitePoleHalfPlane N)
    (hw : w ∈ saddleFinitePoleHalfPlane N) :
    (∫ x : ℝ in z.re..w.re,
      minusSaddleFiniteRapidContourIntegrand ε ℓ N r
        (x + z.im * Complex.I)) -
    (∫ x : ℝ in z.re..w.re,
      minusSaddleFiniteRapidContourIntegrand ε ℓ N r
        (x + w.im * Complex.I)) +
    Complex.I •
      (∫ y : ℝ in z.im..w.im,
        minusSaddleFiniteRapidContourIntegrand ε ℓ N r
          (w.re + y * Complex.I)) -
    Complex.I •
      (∫ y : ℝ in z.im..w.im,
        minusSaddleFiniteRapidContourIntegrand ε ℓ N r
          (z.re + y * Complex.I)) = 0 := by
  refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (minusSaddleFiniteRapidContourIntegrand ε ℓ N r) z w ?_
  exact (minusSaddleFiniteRapidContourIntegrand_differentiableOn
    hε horder ℓ N hr).mono
      (saddleFinitePoleHalfPlane_reProdIm_subset hz hw)

theorem saddleMellinEnvelope_vertical (ε ℓ t : ℝ) :
    saddleMellinEnvelope ε ℓ
      ((ℓ : ℂ) - Complex.I * (t : ℂ)) =
        saddleEnvelope ε ℓ t := by
  have hfrequency :
      Complex.I *
        (((ℓ : ℂ) - Complex.I * (t : ℂ)) - (ℓ : ℂ)) /
          (ℓ : ℂ) = (t : ℂ) / (ℓ : ℂ) := by
    congr 1
    ring_nf
    simp [Complex.I_sq]
  have hpi :
      (((ℓ : ℂ) - ((ℓ : ℂ) - Complex.I * (t : ℂ))) *
        (Real.log Real.pi : ℂ) / 2) =
        Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ) / 2 := by
    ring
  unfold saddleMellinEnvelope saddleEnvelope
  rw [hfrequency, hpi]

theorem plusSaddleMellinData_vertical (ε ℓ t : ℝ) :
    plusSaddleMellinData ε ℓ
      ((ℓ : ℂ) - Complex.I * (t : ℂ)) =
        plusSaddleSpectrum ε ℓ t := by
  have hfrequency :
      Complex.I *
        (((ℓ : ℂ) - Complex.I * (t : ℂ)) - (ℓ : ℂ)) /
          (ℓ : ℂ) = (t : ℂ) / (ℓ : ℂ) := by
    congr 1
    ring_nf
    simp [Complex.I_sq]
  unfold plusSaddleMellinData plusSaddleSpectrum
  rw [saddleMellinEnvelope_vertical, hfrequency]

theorem minusSaddleMellinData_vertical (ε ℓ t : ℝ) :
    minusSaddleMellinData ε ℓ
      ((ℓ : ℂ) - Complex.I * (t : ℂ)) =
        minusSaddleSpectrum ε ℓ t := by
  have hfrequency :
      Complex.I *
        (((ℓ : ℂ) - Complex.I * (t : ℂ)) - (ℓ : ℂ)) /
          (ℓ : ℂ) = (t : ℂ) / (ℓ : ℂ) := by
    congr 1
    ring_nf
    simp [Complex.I_sq]
  unfold minusSaddleMellinData minusSaddleSpectrum
  rw [saddleMellinEnvelope_vertical, hfrequency]

def plusSaddleProfile (ε ℓ r : ℝ) : ℂ :=
  if r = 0 then (saddleOriginValue ε ℓ : ℂ)
  else mellinInv ℓ (plusSaddleMellinData ε ℓ) r

def minusSaddleProfile (ε ℓ r : ℝ) : ℂ :=
  if r = 0 then (saddleOriginValue ε ℓ : ℂ)
  else mellinInv ℓ (minusSaddleMellinData ε ℓ) r

def plusSaddleFunction (ε : ℝ) (d : ℕ) (x : Euclidean d) : ℂ :=
  plusSaddleProfile ε ((d : ℝ) / 2) ‖x‖

def minusSaddleFunction (ε : ℝ) (d : ℕ) (x : Euclidean d) : ℂ :=
  minusSaddleProfile ε ((d : ℝ) / 2) ‖x‖

theorem plusSaddleFunction_radial (ε : ℝ) (d : ℕ)
    (x y : Euclidean d) (hxy : ‖x‖ = ‖y‖) :
    plusSaddleFunction ε d x = plusSaddleFunction ε d y := by
  simp only [plusSaddleFunction, hxy]

theorem minusSaddleFunction_radial (ε : ℝ) (d : ℕ)
    (x y : Euclidean d) (hxy : ‖x‖ = ‖y‖) :
    minusSaddleFunction ε d x = minusSaddleFunction ε d y := by
  simp only [minusSaddleFunction, hxy]

@[simp] theorem plusSaddleFunction_zero (ε : ℝ) (d : ℕ) :
    plusSaddleFunction ε d (0 : Euclidean d) =
      (saddleOriginValue ε ((d : ℝ) / 2) : ℂ) := by
  simp [plusSaddleFunction, plusSaddleProfile]

@[simp] theorem minusSaddleFunction_zero (ε : ℝ) (d : ℕ) :
    minusSaddleFunction ε d (0 : Euclidean d) =
      (saddleOriginValue ε ((d : ℝ) / 2) : ℂ) := by
  simp [minusSaddleFunction, minusSaddleProfile]

theorem saddleFunction_zero_pos {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    0 < (plusSaddleFunction ε d (0 : Euclidean d)).re ∧
      0 < (minusSaddleFunction ε d (0 : Euclidean d)).re := by
  constructor
  · simpa using! saddleOriginValue_pos hε ((d : ℝ) / 2)
  · simpa using! saddleOriginValue_pos hε ((d : ℝ) / 2)

theorem minusPolynomial_neg (ε : ℝ) (z : ℂ) :
    minusPolynomial ε (-z) = plusPolynomial ε z := by
  unfold minusPolynomial plusPolynomial
  ring

theorem plusPolynomial_conj (ε : ℝ) (z : ℂ) :
    starRingEnd ℂ (plusPolynomial ε z) =
      minusPolynomial ε (starRingEnd ℂ z) := by
  unfold plusPolynomial minusPolynomial
  simp only [map_add, map_mul, map_pow, map_one,
    Complex.conj_ofReal, Complex.conj_I]
  ring

theorem minusPolynomial_conj (ε : ℝ) (z : ℂ) :
    starRingEnd ℂ (minusPolynomial ε z) =
      plusPolynomial ε (starRingEnd ℂ z) := by
  unfold minusPolynomial plusPolynomial
  simp only [map_add, map_sub, map_mul, map_pow, map_one,
    Complex.conj_ofReal, Complex.conj_I]
  ring

theorem norm_plusPolynomial_le (ε : ℝ) (z : ℂ) :
    ‖plusPolynomial ε z‖ ≤
      (1 + |beta ε|) * (1 + ‖z‖) ^ 3 := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hbase : ‖(1 : ℂ) + z ^ 2‖ ≤ 1 + ‖z‖ ^ 2 := by
    calc
      ‖(1 : ℂ) + z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ :=
        norm_add_le _ _
      _ = 1 + ‖z‖ ^ 2 := by simp [norm_pow]
  have hsq : 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    nlinarith
  have hcube : (1 : ℝ) ≤ (1 + ‖z‖) ^ 3 :=
    one_le_pow₀ (by linarith)
  unfold plusPolynomial
  calc
    ‖1 + z ^ 2 + (beta ε : ℂ) +
      Complex.I * z * (1 + z ^ 2)‖
      ≤ ‖1 + z ^ 2 + (beta ε : ℂ)‖ +
          ‖Complex.I * z * (1 + z ^ 2)‖ :=
            norm_add_le _ _
    _ ≤ (1 + ‖z‖ ^ 2 + |beta ε|) +
          ‖z‖ * (1 + ‖z‖ ^ 2) := by
            have hfirst :
                ‖1 + z ^ 2 + (beta ε : ℂ)‖ ≤
                  1 + ‖z‖ ^ 2 + |beta ε| := by
              calc
                ‖1 + z ^ 2 + (beta ε : ℂ)‖ ≤
                    ‖1 + z ^ 2‖ + ‖(beta ε : ℂ)‖ :=
                      norm_add_le _ _
                _ ≤ 1 + ‖z‖ ^ 2 + |beta ε| := by
                      simpa using! add_le_add_right hbase |beta ε|
            have hsecond :
                ‖Complex.I * z * (1 + z ^ 2)‖ ≤
                  ‖z‖ * (1 + ‖z‖ ^ 2) := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              gcongr
            exact add_le_add hfirst hsecond
    _ ≤ (1 + ‖z‖) ^ 2 + |beta ε| +
          ‖z‖ * (1 + ‖z‖) ^ 2 := by
            gcongr
    _ = (1 + ‖z‖) ^ 3 + |beta ε| := by ring
    _ ≤ (1 + |beta ε|) * (1 + ‖z‖) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left hcube
            (abs_nonneg (beta ε))]

theorem norm_minusPolynomial_le (ε : ℝ) (z : ℂ) :
    ‖minusPolynomial ε z‖ ≤
      (1 + |beta ε|) * (1 + ‖z‖) ^ 3 := by
  have h := norm_plusPolynomial_le ε (starRingEnd ℂ z)
  rw [RCLike.norm_conj] at h
  have hconj := plusPolynomial_conj ε (starRingEnd ℂ z)
  rw [Complex.conj_conj] at hconj
  rw [← hconj, RCLike.norm_conj]
  exact h

theorem norm_complexGamma_le_realGamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral,
    Real.Gamma_eq_integral hz]
  calc
    ‖∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-x) : ℂ) * (x : ℂ) ^ (z - 1)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (z - 1)‖ :=
            norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-x) * x ^ (z.re - 1) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx
            try dsimp
            rw [norm_mul,
              Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
              Complex.norm_cpow_eq_rpow_re_of_pos hx]
            simp

theorem complexGamma_vertical_polynomial_bound {z : ℂ}
    (hz : 0 < z.re) (k : ℕ) :
    |z.im| ^ k * ‖Complex.Gamma z‖ ≤
      Real.Gamma (z.re + k) := by
  have hnonzero : ∀ j : ℕ, z + (j : ℂ) ≠ 0 := by
    intro j hzero
    have hre := congrArg Complex.re hzero
    norm_num at hre
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hprod :
      |z.im| ^ k ≤
        ∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖ := by
    simpa using!
      (Finset.prod_le_prod₀
        (s := Finset.range k)
        (f := fun _ : ℕ => |z.im|)
        (g := fun j : ℕ => ‖z + (j : ℂ)‖)
        (fun _ _ => abs_nonneg _)
        (fun j _ => by
          simpa using! Complex.abs_im_le_norm (z + (j : ℂ))))
  have hshift : 0 < (z + (k : ℂ)).re := by
    simpa using! add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg k)
  calc
    |z.im| ^ k * ‖Complex.Gamma z‖ ≤
        (∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖) *
          ‖Complex.Gamma z‖ := by
            gcongr
    _ = ‖Complex.Gamma z *
          ∏ j ∈ Finset.range k, (z + (j : ℂ))‖ := by
            rw [norm_mul, norm_prod]
            ring
    _ = ‖Complex.Gamma (z + (k : ℂ))‖ := by
            rw [gamma_add_nat_eq_product z hnonzero k]
    _ ≤ Real.Gamma (z.re + k) := by
            simpa using! norm_complexGamma_le_realGamma hshift

theorem complexGamma_shifted_vertical_polynomial_bound
    {z : ℂ} (hz : z.im ≠ 0) (k : ℕ)
    (hshift : 0 < z.re + k) :
    |z.im| ^ k * ‖Complex.Gamma z‖ ≤
      Real.Gamma (z.re + k) := by
  have hnonzero : ∀ j : ℕ, z + (j : ℂ) ≠ 0 := by
    intro j hzero
    apply hz
    have him := congrArg Complex.im hzero
    simpa using! him
  have hprod :
      |z.im| ^ k ≤
        ∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖ := by
    simpa using!
      (Finset.prod_le_prod₀
        (s := Finset.range k)
        (f := fun _ : ℕ => |z.im|)
        (g := fun j : ℕ => ‖z + (j : ℂ)‖)
        (fun _ _ => abs_nonneg _)
        (fun j _ => by
          simpa using! Complex.abs_im_le_norm (z + (j : ℂ))))
  have hpositive : 0 < (z + (k : ℂ)).re := by
    simpa using! hshift
  calc
    |z.im| ^ k * ‖Complex.Gamma z‖ ≤
        (∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖) *
          ‖Complex.Gamma z‖ := by
            gcongr
    _ = ‖Complex.Gamma z *
          ∏ j ∈ Finset.range k, (z + (j : ℂ))‖ := by
            rw [norm_mul, norm_prod]
            ring
    _ = ‖Complex.Gamma (z + (k : ℂ))‖ := by
            rw [gamma_add_nat_eq_product z hnonzero k]
    _ ≤ Real.Gamma (z.re + k) := by
            simpa using! norm_complexGamma_le_realGamma hpositive

theorem saddleGamma_shiftedLine_polynomial_bound
    (a : ℝ) {t : ℝ} (ht : 1 ≤ |t|)
    (k m : ℕ) (hshift : 0 < a / 2 + (k : ℝ)) :
    |t| ^ m *
        ‖Complex.Gamma
          (((a : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ≤
      (2 : ℝ) ^ (k + m) *
        Real.Gamma (a / 2 + ((k + m : ℕ) : ℝ)) := by
  let z : ℂ :=
    ((a : ℂ) + (t : ℂ) * Complex.I) / 2
  have hre : z.re = a / 2 := by
    try dsimp [z]
    norm_num [Complex.mul_re, Complex.mul_im]
  have him : z.im = t / 2 := by
    try dsimp [z]
    norm_num [Complex.mul_re, Complex.mul_im]
  have htzero : t ≠ 0 := by
    intro hzero
    have himpossible : (1 : ℝ) ≤ 0 := by
      simpa [hzero] using! ht
    norm_num at himpossible
  have hnonzero : z.im ≠ 0 := by
    rw [him]
    exact div_ne_zero htzero (by norm_num)
  have hpositive :
      0 < z.re + ((k + m : ℕ) : ℝ) := by
    rw [hre, Nat.cast_add]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hgamma :
      (|t| / 2) ^ (k + m) *
          ‖Complex.Gamma z‖ ≤
        Real.Gamma
          (a / 2 + ((k + m : ℕ) : ℝ)) := by
    simpa [hre, him, abs_div] using!
      (complexGamma_shifted_vertical_polynomial_bound
        hnonzero (k + m) hpositive)
  have hpow : |t| ^ m ≤ |t| ^ (k + m) :=
    pow_le_pow_right₀ ht (by omega)
  change |t| ^ m * ‖Complex.Gamma z‖ ≤ _
  calc
    |t| ^ m * ‖Complex.Gamma z‖ ≤
        |t| ^ (k + m) * ‖Complex.Gamma z‖ := by
          gcongr
    _ = (2 : ℝ) ^ (k + m) *
          ((|t| / 2) ^ (k + m) *
            ‖Complex.Gamma z‖) := by
          rw [div_pow]
          field_simp
    _ ≤ (2 : ℝ) ^ (k + m) *
          Real.Gamma
            (a / 2 + ((k + m : ℕ) : ℝ)) := by
          gcongr

theorem norm_complexCos_le_cosh_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  change
    ‖(Complex.exp (z * Complex.I) +
      Complex.exp (-z * Complex.I)) / 2‖ ≤ Real.cosh z.im
  calc
    ‖(Complex.exp (z * Complex.I) +
      Complex.exp (-z * Complex.I)) / 2‖ =
        ‖Complex.exp (z * Complex.I) +
          Complex.exp (-z * Complex.I)‖ / 2 := by
            rw [norm_div]
            norm_num
    _ ≤ (‖Complex.exp (z * Complex.I)‖ +
          ‖Complex.exp (-z * Complex.I)‖) / 2 := by
            gcongr
            exact norm_add_le _ _
    _ = Real.cosh z.im := by
          rw [Complex.norm_exp, Complex.norm_exp,
            Real.cosh_eq]
          simp [Complex.mul_re, add_comm]

def saddleHorizontalShellVariation (ε H : ℝ) : ℝ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    |shortShellDensity ε a| * (Real.cosh (a * H) + 1)) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    |positiveShellDensity ε a| * (Real.cosh (a * H) + 1))

theorem saddleHorizontalShellVariation_mono
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {H K : ℝ} (hH : 0 ≤ H) (hHK : H ≤ K) :
    saddleHorizontalShellVariation ε H ≤
      saddleHorizontalShellVariation ε K := by
  have hK : 0 ≤ K := hH.trans hHK
  have hcosH : Continuous
      (fun a : ℝ => Real.cosh (a * H) + 1) := by
    fun_prop
  have hcosK : Continuous
      (fun a : ℝ => Real.cosh (a * K) + 1) := by
    fun_prop
  have hcos (a : ℝ) :
      Real.cosh (a * H) ≤ Real.cosh (a * K) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul, abs_mul, abs_of_nonneg hH,
      abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left hHK (abs_nonneg a)
  have hshort :
      (∫ a in shortCutoff ε..shortEndpoint ε,
        |shortShellDensity ε a| *
          (Real.cosh (a * H) + 1)) ≤
      (∫ a in shortCutoff ε..shortEndpoint ε,
        |shortShellDensity ε a| *
          (Real.cosh (a * K) + 1)) := by
    apply intervalIntegral.integral_mono_on horder
      ((shortShellDensity_intervalIntegrable hε horder).abs
        |>.mul_continuousOn hcosH.continuousOn)
      ((shortShellDensity_intervalIntegrable hε horder).abs
        |>.mul_continuousOn hcosK.continuousOn)
    intro a _
    gcongr
    exact hcos a
  have hB : shellLocation ε ≤ shellLocation ε + 1 := by
    linarith
  have hp : IntervalIntegrable (positiveShellDensity ε) volume
      (shellLocation ε) (shellLocation ε + 1) :=
    (positiveShellDensity_continuous ε).intervalIntegrable
      (shellLocation ε) (shellLocation ε + 1)
  have hpositive :
      (∫ a in shellLocation ε..shellLocation ε + 1,
        |positiveShellDensity ε a| *
          (Real.cosh (a * H) + 1)) ≤
      (∫ a in shellLocation ε..shellLocation ε + 1,
        |positiveShellDensity ε a| *
          (Real.cosh (a * K) + 1)) := by
    apply intervalIntegral.integral_mono_on hB
      (hp.abs.mul_continuousOn hcosH.continuousOn)
      (hp.abs.mul_continuousOn hcosK.continuousOn)
    intro a _
    gcongr
    exact hcos a
  exact add_le_add hshort hpositive

theorem norm_mellinShellPhase_le_horizontalVariation
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {z : ℂ} {H : ℝ} (hstrip : |z.im| ≤ H) :
    ‖mellinShellPhase ε z‖ ≤
      saddleHorizontalShellVariation ε H := by
  have hH : 0 ≤ H := (abs_nonneg z.im).trans hstrip
  have hcutoff : 0 < shortCutoff ε := by
    unfold shortCutoff
    positivity
  have hlocation : 0 < shellLocation ε := by
    unfold shellLocation
    positivity
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh (a * H) + 1) := by
    fun_prop
  have hcos (a : ℝ) (ha : 0 ≤ a) :
      ‖Complex.cos ((a : ℂ) * z) - 1‖ ≤
        Real.cosh (a * H) + 1 := by
    have him :
        |((a : ℂ) * z).im| ≤ |a * H| := by
      simp only [Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_nonneg ha, abs_of_nonneg hH]
      exact mul_le_mul_of_nonneg_left hstrip ha
    calc
      ‖Complex.cos ((a : ℂ) * z) - 1‖ ≤
          ‖Complex.cos ((a : ℂ) * z)‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
      _ = ‖Complex.cos ((a : ℂ) * z)‖ + 1 := by
            norm_num
      _ ≤ Real.cosh ((a : ℂ) * z).im + 1 := by
            gcongr
            exact norm_complexCos_le_cosh_im ((a : ℂ) * z)
      _ ≤ Real.cosh (a * H) + 1 := by
            gcongr
            exact Real.cosh_le_cosh.mpr him
  have hshort :
      ‖∫ a in shortCutoff ε..shortEndpoint ε,
          (shortShellDensity ε a : ℂ) *
            (Complex.cos ((a : ℂ) * z) - 1)‖ ≤
        ∫ a in shortCutoff ε..shortEndpoint ε,
          |shortShellDensity ε a| *
            (Real.cosh (a * H) + 1) := by
    apply intervalIntegral.norm_integral_le_of_norm_le horder
    · exact Filter.Eventually.of_forall (fun a ha => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (hcos a (hcutoff.le.trans ha.1.le))
          (abs_nonneg (shortShellDensity ε a)))
    · exact (shortShellDensity_intervalIntegrable
        hε horder).abs.mul_continuousOn hcosh.continuousOn
  have hB : shellLocation ε ≤ shellLocation ε + 1 := by
    linarith
  have hpositive :
      ‖∫ a in shellLocation ε..shellLocation ε + 1,
          (positiveShellDensity ε a : ℂ) *
            (Complex.cos ((a : ℂ) * z) - 1)‖ ≤
        ∫ a in shellLocation ε..shellLocation ε + 1,
          |positiveShellDensity ε a| *
            (Real.cosh (a * H) + 1) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hB
    · exact Filter.Eventually.of_forall (fun a ha => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (hcos a (hlocation.le.trans ha.1.le))
          (abs_nonneg (positiveShellDensity ε a)))
    · exact ((positiveShellDensity_continuous ε).intervalIntegrable
        (shellLocation ε) (shellLocation ε + 1)).abs.mul_continuousOn
          hcosh.continuousOn
  unfold mellinShellPhase saddleHorizontalShellVariation
  exact (norm_add_le _ _).trans (add_le_add hshort hpositive)

theorem norm_saddleShellExponential_horizontal_le
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (z : ℂ) :
    ‖Complex.exp ((ℓ : ℂ) * mellinShellPhase ε z)‖ ≤
      Real.exp
        (|ℓ| * saddleHorizontalShellVariation ε |z.im|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    (((ℓ : ℂ) * mellinShellPhase ε z)).re ≤
        ‖(ℓ : ℂ) * mellinShellPhase ε z‖ :=
          Complex.re_le_norm _
    _ = |ℓ| * ‖mellinShellPhase ε z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |ℓ| * saddleHorizontalShellVariation ε |z.im| := by
          gcongr
          exact norm_mellinShellPhase_le_horizontalVariation
            hε horder (le_refl |z.im|)

theorem saddleMellinShellArgument_shiftedLine
    {ℓ : ℝ} (hℓ : 0 < ℓ) (a t : ℝ) :
    Complex.I *
      (((a : ℂ) + (t : ℂ) * Complex.I) -
        (ℓ : ℂ)) / (ℓ : ℂ) =
      ((-t / ℓ : ℝ) : ℂ) +
        Complex.I * (((a - ℓ) / ℓ : ℝ) : ℂ) := by
  have hnonzero : (ℓ : ℂ) ≠ 0 := by
    exact_mod_cast hℓ.ne'
  push_cast
  field_simp [hnonzero]
  ring_nf
  simp [Complex.I_sq]; ring

theorem saddleMellinPiFactor_shiftedLine_norm
    (ℓ a t : ℝ) :
    ‖Complex.exp
      (((ℓ : ℂ) -
          ((a : ℂ) + (t : ℂ) * Complex.I)) *
        (Real.log Real.pi : ℂ) / 2)‖ =
      Real.exp ((ℓ - a) * Real.log Real.pi / 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_saddleShellExponential_shiftedLine_le
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (a t : ℝ) :
    ‖Complex.exp
      ((ℓ : ℂ) * mellinShellPhase ε
        (Complex.I *
          (((a : ℂ) + (t : ℂ) * Complex.I) -
            (ℓ : ℂ)) / (ℓ : ℂ)))‖ ≤
      Real.exp
        (ℓ * saddleHorizontalShellVariation ε
          |(a - ℓ) / ℓ|) := by
  calc
    _ ≤ Real.exp
        (|ℓ| * saddleHorizontalShellVariation ε
          |(Complex.I *
            (((a : ℂ) + (t : ℂ) * Complex.I) -
              (ℓ : ℂ)) / (ℓ : ℂ)).im|) :=
      norm_saddleShellExponential_horizontal_le
        hε horder ℓ _
    _ = _ := by
      rw [saddleMellinShellArgument_shiftedLine hℓ a t]
      simp [Complex.mul_im, abs_of_pos hℓ]

theorem saddleMellinShellArgument_shiftedLine_norm_le
    {ℓ : ℝ} (hℓ : 0 < ℓ) (a t : ℝ) :
    ‖Complex.I *
      (((a : ℂ) + (t : ℂ) * Complex.I) -
        (ℓ : ℂ)) / (ℓ : ℂ)‖ ≤
      |t| / ℓ + |(a - ℓ) / ℓ| := by
  rw [saddleMellinShellArgument_shiftedLine hℓ a t]
  calc
    ‖((-t / ℓ : ℝ) : ℂ) +
      Complex.I * (((a - ℓ) / ℓ : ℝ) : ℂ)‖ ≤
        ‖((-t / ℓ : ℝ) : ℂ)‖ +
          ‖Complex.I *
            (((a - ℓ) / ℓ : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = |t| / ℓ + |(a - ℓ) / ℓ| := by
      simp [Complex.norm_real,
        Real.norm_eq_abs, abs_div,
        abs_of_pos hℓ]
      rw [← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]

theorem saddleMellinShellArgument_shiftedLine_linear_le
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (a : ℝ) {t : ℝ} (ht : 1 ≤ |t|) :
    1 + ‖Complex.I *
      (((a : ℂ) + (t : ℂ) * Complex.I) -
        (ℓ : ℂ)) / (ℓ : ℂ)‖ ≤
      (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) * |t| := by
  have hargument :=
    saddleMellinShellArgument_shiftedLine_norm_le
      hℓ a t
  have hoffset := mul_le_mul_of_nonneg_left ht
    (abs_nonneg ((a - ℓ) / ℓ))
  calc
    _ ≤ 1 + (|t| / ℓ + |(a - ℓ) / ℓ|) := by
      gcongr
    _ ≤ |t| + |t| / ℓ +
          |(a - ℓ) / ℓ| * |t| := by
      linarith
    _ = _ := by
      rw [div_eq_mul_inv]
      ring

theorem norm_plusPolynomial_shiftedLine_le
    {ε ℓ : ℝ} (hℓ : 0 < ℓ)
    (a : ℝ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖plusPolynomial ε
      (Complex.I *
        (((a : ℂ) + (t : ℂ) * Complex.I) -
          (ℓ : ℂ)) / (ℓ : ℂ))‖ ≤
      (1 + |beta ε|) *
        (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) ^ 3 *
          |t| ^ 3 := by
  calc
    _ ≤ (1 + |beta ε|) *
      (1 + ‖Complex.I *
        (((a : ℂ) + (t : ℂ) * Complex.I) -
          (ℓ : ℂ)) / (ℓ : ℂ)‖) ^ 3 :=
      norm_plusPolynomial_le ε _
    _ ≤ (1 + |beta ε|) *
      ((1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) * |t|) ^ 3 := by
      gcongr
      exact saddleMellinShellArgument_shiftedLine_linear_le
        hℓ a ht
    _ = _ := by
      rw [mul_pow]
      ring

theorem norm_minusPolynomial_shiftedLine_le
    {ε ℓ : ℝ} (hℓ : 0 < ℓ)
    (a : ℝ) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖minusPolynomial ε
      (Complex.I *
        (((a : ℂ) + (t : ℂ) * Complex.I) -
          (ℓ : ℂ)) / (ℓ : ℂ))‖ ≤
      (1 + |beta ε|) *
        (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) ^ 3 *
          |t| ^ 3 := by
  calc
    _ ≤ (1 + |beta ε|) *
      (1 + ‖Complex.I *
        (((a : ℂ) + (t : ℂ) * Complex.I) -
          (ℓ : ℂ)) / (ℓ : ℂ)‖) ^ 3 :=
      norm_minusPolynomial_le ε _
    _ ≤ (1 + |beta ε|) *
      ((1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) * |t|) ^ 3 := by
      gcongr
      exact saddleMellinShellArgument_shiftedLine_linear_le
        hℓ a ht
    _ = _ := by
      rw [mul_pow]
      ring

def saddleShiftedLineMajorant
    (ε ℓ a : ℝ) (k m : ℕ) : ℝ :=
  ((1 + |beta ε|) *
      (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) ^ 3) *
    ((2 : ℝ) ^ (k + (m + 3)) *
      Real.Gamma
        (a / 2 + ((k + (m + 3) : ℕ) : ℝ))) *
    Real.exp ((ℓ - a) * Real.log Real.pi / 2) *
    Real.exp
      (ℓ * saddleHorizontalShellVariation ε
        |(a - ℓ) / ℓ|)

theorem saddleShiftedLineMajorant_nonneg
    {ε ℓ a : ℝ} (hℓ : 0 < ℓ)
    (k m : ℕ) (hshift : 0 < a / 2 + (k : ℝ)) :
    0 ≤ saddleShiftedLineMajorant ε ℓ a k m := by
  have hgammaarg :
      0 < a / 2 + ((k + (m + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have hm : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  unfold saddleShiftedLineMajorant
  positivity [Real.Gamma_pos_of_pos hgammaarg]

theorem plusSaddleMellinData_shiftedLine_polynomial_bound
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (a : ℝ) {t : ℝ} (ht : 1 ≤ |t|)
    (k m : ℕ) (hshift : 0 < a / 2 + (k : ℝ)) :
    |t| ^ m *
      ‖plusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      saddleShiftedLineMajorant ε ℓ a k m := by
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let q : ℂ :=
    Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)
  let C : ℝ :=
    (1 + |beta ε|) *
      (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) ^ 3
  let G : ℝ :=
    (2 : ℝ) ^ (k + (m + 3)) *
      Real.Gamma
        (a / 2 + ((k + (m + 3) : ℕ) : ℝ))
  have hC : 0 ≤ C := by
    try dsimp [C]
    positivity
  have hgammaarg :
      0 < a / 2 + ((k + (m + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have hm : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hG : 0 ≤ G := by
    try dsimp [G]
    positivity [Real.Gamma_pos_of_pos hgammaarg]
  have hgamma :
      |t| ^ (m + 3) *
          ‖Complex.Gamma (z / 2)‖ ≤ G := by
    simpa [z, G] using!
      (saddleGamma_shiftedLine_polynomial_bound
        a ht k (m + 3) hshift)
  have hpoly :
      ‖plusPolynomial ε q‖ ≤ C * |t| ^ 3 := by
    simpa [q, z, C] using!
      (norm_plusPolynomial_shiftedLine_le
        (ε := ε) hℓ a ht)
  have hpi :
      ‖Complex.exp
        (((ℓ : ℂ) - z) *
          (Real.log Real.pi : ℂ) / 2)‖ =
        Real.exp ((ℓ - a) * Real.log Real.pi / 2) := by
    simpa [z] using!
      saddleMellinPiFactor_shiftedLine_norm ℓ a t
  have hshell :
      ‖Complex.exp
        ((ℓ : ℂ) * mellinShellPhase ε q)‖ ≤
        Real.exp
          (ℓ * saddleHorizontalShellVariation ε
            |(a - ℓ) / ℓ|) := by
    simpa [q, z] using!
      norm_saddleShellExponential_shiftedLine_le
        hε hℓ horder a t
  change |t| ^ m *
    ‖plusSaddleMellinData ε ℓ z‖ ≤ _
  calc
    |t| ^ m * ‖plusSaddleMellinData ε ℓ z‖ =
        |t| ^ m * ‖Complex.Gamma (z / 2)‖ *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ *
          ‖plusPolynomial ε q‖ := by
      unfold plusSaddleMellinData saddleMellinEnvelope
      try dsimp [q]
      rw [norm_mul, norm_mul, norm_mul]
      ring
    _ ≤ |t| ^ m * ‖Complex.Gamma (z / 2)‖ *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ *
            (C * |t| ^ 3) := by
      gcongr
    _ = C *
          (|t| ^ (m + 3) *
            ‖Complex.Gamma (z / 2)‖) *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ := by
      rw [pow_add]
      ring
    _ ≤ C * G *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ := by
      gcongr
    _ = C * G *
          Real.exp ((ℓ - a) * Real.log Real.pi / 2) *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ := by
      rw [hpi]
    _ ≤ C * G *
          Real.exp ((ℓ - a) * Real.log Real.pi / 2) *
          Real.exp
            (ℓ * saddleHorizontalShellVariation ε
              |(a - ℓ) / ℓ|) := by
      gcongr
    _ = saddleShiftedLineMajorant ε ℓ a k m := by
      rfl

theorem minusSaddleMellinData_shiftedLine_polynomial_bound
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (a : ℝ) {t : ℝ} (ht : 1 ≤ |t|)
    (k m : ℕ) (hshift : 0 < a / 2 + (k : ℝ)) :
    |t| ^ m *
      ‖minusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      saddleShiftedLineMajorant ε ℓ a k m := by
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let q : ℂ :=
    Complex.I * (z - (ℓ : ℂ)) / (ℓ : ℂ)
  let C : ℝ :=
    (1 + |beta ε|) *
      (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) ^ 3
  let G : ℝ :=
    (2 : ℝ) ^ (k + (m + 3)) *
      Real.Gamma
        (a / 2 + ((k + (m + 3) : ℕ) : ℝ))
  have hC : 0 ≤ C := by
    try dsimp [C]
    positivity
  have hgammaarg :
      0 < a / 2 + ((k + (m + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have hm : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hG : 0 ≤ G := by
    try dsimp [G]
    positivity [Real.Gamma_pos_of_pos hgammaarg]
  have hgamma :
      |t| ^ (m + 3) *
          ‖Complex.Gamma (z / 2)‖ ≤ G := by
    simpa [z, G] using!
      (saddleGamma_shiftedLine_polynomial_bound
        a ht k (m + 3) hshift)
  have hpoly :
      ‖minusPolynomial ε q‖ ≤ C * |t| ^ 3 := by
    simpa [q, z, C] using!
      (norm_minusPolynomial_shiftedLine_le
        (ε := ε) hℓ a ht)
  have hpi :
      ‖Complex.exp
        (((ℓ : ℂ) - z) *
          (Real.log Real.pi : ℂ) / 2)‖ =
        Real.exp ((ℓ - a) * Real.log Real.pi / 2) := by
    simpa [z] using!
      saddleMellinPiFactor_shiftedLine_norm ℓ a t
  have hshell :
      ‖Complex.exp
        ((ℓ : ℂ) * mellinShellPhase ε q)‖ ≤
        Real.exp
          (ℓ * saddleHorizontalShellVariation ε
            |(a - ℓ) / ℓ|) := by
    simpa [q, z] using!
      norm_saddleShellExponential_shiftedLine_le
        hε hℓ horder a t
  change |t| ^ m *
    ‖minusSaddleMellinData ε ℓ z‖ ≤ _
  calc
    |t| ^ m * ‖minusSaddleMellinData ε ℓ z‖ =
        |t| ^ m * ‖Complex.Gamma (z / 2)‖ *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ *
          ‖minusPolynomial ε q‖ := by
      unfold minusSaddleMellinData saddleMellinEnvelope
      try dsimp [q]
      rw [norm_mul, norm_mul, norm_mul]
      ring
    _ ≤ |t| ^ m * ‖Complex.Gamma (z / 2)‖ *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ *
            (C * |t| ^ 3) := by
      gcongr
    _ = C *
          (|t| ^ (m + 3) *
            ‖Complex.Gamma (z / 2)‖) *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ := by
      rw [pow_add]
      ring
    _ ≤ C * G *
          ‖Complex.exp
            (((ℓ : ℂ) - z) *
              (Real.log Real.pi : ℂ) / 2)‖ *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ := by
      gcongr
    _ = C * G *
          Real.exp ((ℓ - a) * Real.log Real.pi / 2) *
          ‖Complex.exp
            ((ℓ : ℂ) * mellinShellPhase ε q)‖ := by
      rw [hpi]
    _ ≤ C * G *
          Real.exp ((ℓ - a) * Real.log Real.pi / 2) *
          Real.exp
            (ℓ * saddleHorizontalShellVariation ε
              |(a - ℓ) / ℓ|) := by
      gcongr
    _ = saddleShiftedLineMajorant ε ℓ a k m := by
      rfl

def saddleHorizontalStripHeight (ℓ A B : ℝ) : ℝ :=
  max |(A - ℓ) / ℓ| |(B - ℓ) / ℓ|

theorem saddleHorizontalStripHeight_bound
    {ℓ A B x : ℝ} (hℓ : 0 < ℓ)
    (hx : x ∈ Set.Icc A B) :
    |(x - ℓ) / ℓ| ≤ saddleHorizontalStripHeight ℓ A B := by
  have hleft : (A - ℓ) / ℓ ≤ (x - ℓ) / ℓ :=
    (div_le_div_iff_of_pos_right hℓ).2
      (sub_le_sub_right hx.1 ℓ)
  have hright : (x - ℓ) / ℓ ≤ (B - ℓ) / ℓ :=
    (div_le_div_iff_of_pos_right hℓ).2
      (sub_le_sub_right hx.2 ℓ)
  unfold saddleHorizontalStripHeight
  apply (abs_le).2
  constructor
  · calc
      -(max |(A - ℓ) / ℓ| |(B - ℓ) / ℓ|) ≤
          -|(A - ℓ) / ℓ| :=
        neg_le_neg (le_max_left _ _)
      _ ≤ (A - ℓ) / ℓ :=
        neg_abs_le _
      _ ≤ (x - ℓ) / ℓ := hleft
  · calc
      (x - ℓ) / ℓ ≤ (B - ℓ) / ℓ := hright
      _ ≤ |(B - ℓ) / ℓ| := le_abs_self _
      _ ≤ max |(A - ℓ) / ℓ| |(B - ℓ) / ℓ| :=
        le_max_right _ _

def saddleFixedStripMajorant
    (ε ℓ H a : ℝ) (k m : ℕ) : ℝ :=
  ((1 + |beta ε|) *
      (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) ^ 3) *
    ((2 : ℝ) ^ (k + (m + 3)) *
      Real.Gamma
        (a / 2 + ((k + (m + 3) : ℕ) : ℝ))) *
    Real.exp ((ℓ - a) * Real.log Real.pi / 2) *
    Real.exp
      (ℓ * saddleHorizontalShellVariation ε H)

theorem saddleShiftedLineMajorant_le_fixedStrip
    {ε ℓ a H : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hH : |(a - ℓ) / ℓ| ≤ H)
    (k m : ℕ) (hshift : 0 < a / 2 + (k : ℝ)) :
    saddleShiftedLineMajorant ε ℓ a k m ≤
      saddleFixedStripMajorant ε ℓ H a k m := by
  have hgammaarg :
      0 < a / 2 + ((k + (m + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have hm : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hgamma :
      0 ≤ Real.Gamma
        (a / 2 + ((k + (m + 3) : ℕ) : ℝ)) :=
    (Real.Gamma_pos_of_pos hgammaarg).le
  unfold saddleShiftedLineMajorant saddleFixedStripMajorant
  gcongr
  exact saddleHorizontalShellVariation_mono
    hε horder (abs_nonneg _) hH

theorem saddleShiftedGamma_continuousOn
    {A B : ℝ} (k m : ℕ)
    (hshift : 0 < A / 2 + (k : ℝ)) :
    ContinuousOn
      (fun a : ℝ =>
        Real.Gamma
          (a / 2 + ((k + (m + 3) : ℕ) : ℝ)))
      (Set.Icc A B) := by
  have harg : ContinuousOn
      (fun a : ℝ =>
        a / 2 + ((k + (m + 3) : ℕ) : ℝ))
      (Set.Icc A B) := by
    fun_prop
  apply Real.differentiableOn_Gamma_Ioi.continuousOn.comp
    harg
  intro a ha
  change 0 < a / 2 + ((k + (m + 3) : ℕ) : ℝ)
  have ha' : A / 2 ≤ a / 2 := by
    linarith [ha.1]
  rw [Nat.cast_add]
  have hm : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  linarith

theorem saddleFixedStripMajorant_continuousOn
    {A B : ℝ} (ε ℓ H : ℝ) (k m : ℕ)
    (hshift : 0 < A / 2 + (k : ℝ)) :
    ContinuousOn
      (fun a : ℝ => saddleFixedStripMajorant ε ℓ H a k m)
      (Set.Icc A B) := by
  have hpoly : ContinuousOn
      (fun a : ℝ =>
        (1 + |beta ε|) *
          (1 + ℓ⁻¹ + |(a - ℓ) / ℓ|) ^ 3)
      (Set.Icc A B) := by
    fun_prop
  have hgamma : ContinuousOn
      (fun a : ℝ =>
        (2 : ℝ) ^ (k + (m + 3)) *
          Real.Gamma
            (a / 2 + ((k + (m + 3) : ℕ) : ℝ)))
      (Set.Icc A B) :=
    continuousOn_const.mul
      (saddleShiftedGamma_continuousOn k m hshift)
  have hpi : ContinuousOn
      (fun a : ℝ =>
        Real.exp ((ℓ - a) * Real.log Real.pi / 2))
      (Set.Icc A B) := by
    fun_prop
  have hshell : ContinuousOn
      (fun _ : ℝ =>
        Real.exp
          (ℓ * saddleHorizontalShellVariation ε H))
      (Set.Icc A B) := continuousOn_const
  exact ((hpoly.mul hgamma).mul hpi).mul hshell

theorem plusSaddleMellinData_horizontalStrip_polynomial_bound
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {A B : ℝ} (hAB : A ≤ B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| ^ m *
            ‖plusSaddleMellinData ε ℓ
              ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-(A / 2))
  have hshiftA : 0 < A / 2 + (k : ℝ) := by
    linarith
  let H : ℝ := saddleHorizontalStripHeight ℓ A B
  have hcont : ContinuousOn
      (fun a : ℝ => saddleFixedStripMajorant ε ℓ H a k m)
      (Set.Icc A B) :=
    saddleFixedStripMajorant_continuousOn
      ε ℓ H k m hshiftA
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  have hAmem : A ∈ Set.Icc A B := ⟨le_rfl, hAB⟩
  have hAnonneg :
      0 ≤ saddleFixedStripMajorant ε ℓ H A k m := by
    have hgammaarg :
        0 < A / 2 + ((k + (m + 3) : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      have hm : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    unfold saddleFixedStripMajorant
    positivity [Real.Gamma_pos_of_pos hgammaarg]
  refine ⟨C, hAnonneg.trans
    (hC (Set.mem_image_of_mem _ hAmem)), ?_⟩
  intro a ha t ht
  have hshifta : 0 < a / 2 + (k : ℝ) := by
    linarith [ha.1]
  calc
    |t| ^ m *
        ‖plusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      saddleShiftedLineMajorant ε ℓ a k m :=
        plusSaddleMellinData_shiftedLine_polynomial_bound
          hε hℓ horder a ht k m hshifta
    _ ≤ saddleFixedStripMajorant ε ℓ H a k m :=
      saddleShiftedLineMajorant_le_fixedStrip
        hε hℓ horder
        (saddleHorizontalStripHeight_bound hℓ ha)
        k m hshifta
    _ ≤ C := hC (Set.mem_image_of_mem _ ha)

theorem minusSaddleMellinData_horizontalStrip_polynomial_bound
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    {A B : ℝ} (hAB : A ≤ B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| ^ m *
            ‖minusSaddleMellinData ε ℓ
              ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-(A / 2))
  have hshiftA : 0 < A / 2 + (k : ℝ) := by
    linarith
  let H : ℝ := saddleHorizontalStripHeight ℓ A B
  have hcont : ContinuousOn
      (fun a : ℝ => saddleFixedStripMajorant ε ℓ H a k m)
      (Set.Icc A B) :=
    saddleFixedStripMajorant_continuousOn
      ε ℓ H k m hshiftA
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  have hAmem : A ∈ Set.Icc A B := ⟨le_rfl, hAB⟩
  have hAnonneg :
      0 ≤ saddleFixedStripMajorant ε ℓ H A k m := by
    have hgammaarg :
        0 < A / 2 + ((k + (m + 3) : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      have hm : (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    unfold saddleFixedStripMajorant
    positivity [Real.Gamma_pos_of_pos hgammaarg]
  refine ⟨C, hAnonneg.trans
    (hC (Set.mem_image_of_mem _ hAmem)), ?_⟩
  intro a ha t ht
  have hshifta : 0 < a / 2 + (k : ℝ) := by
    linarith [ha.1]
  calc
    |t| ^ m *
        ‖minusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      saddleShiftedLineMajorant ε ℓ a k m :=
        minusSaddleMellinData_shiftedLine_polynomial_bound
          hε hℓ horder a ht k m hshifta
    _ ≤ saddleFixedStripMajorant ε ℓ H a k m :=
      saddleShiftedLineMajorant_le_fixedStrip
        hε hℓ horder
        (saddleHorizontalStripHeight_bound hℓ ha)
        k m hshifta
    _ ≤ C := hC (Set.mem_image_of_mem _ ha)

theorem saddleEnvelope_conj (ε ℓ t : ℝ) :
    starRingEnd ℂ (saddleEnvelope ε ℓ t) =
      saddleEnvelope ε ℓ (-t) := by
  have harg :
      (t : ℂ) / (ℓ : ℂ) = ((t / ℓ : ℝ) : ℂ) := by
    push_cast
    rfl
  have hneg :
      ((-t : ℝ) : ℂ) / (ℓ : ℂ) =
        -((t : ℂ) / (ℓ : ℂ)) := by
    push_cast
    ring
  have hphase :
      starRingEnd ℂ (mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ))) =
        mellinShellPhase ε (((-t : ℝ) : ℂ) / (ℓ : ℂ)) := by
    calc
      starRingEnd ℂ (mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ))) =
          mellinShellPhase ε ((t : ℂ) / (ℓ : ℂ)) := by
            rw [harg, mellinShellPhase_real_conj]
      _ = mellinShellPhase ε (((-t : ℝ) : ℂ) / (ℓ : ℂ)) := by
            rw [hneg, mellinShellPhase_neg]
  unfold saddleEnvelope
  simp only [map_mul, ← Complex.exp_conj, ← Complex.Gamma_conj,
    map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  rw [hphase]
  push_cast
  congr 2 <;> congr 1 <;> ring

#print axioms saddleEnvelope_conj

end

end CohnElkies

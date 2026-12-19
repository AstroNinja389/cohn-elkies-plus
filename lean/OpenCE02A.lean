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
import OpenCE01D

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped Interval Topology

theorem saddleCauchyPole_symmetric_intervalIntegral_tendsto_pos
    {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹)
      Filter.atTop (𝓝 (Real.pi : ℂ)) := by
  have hdiv : Tendsto (fun T : ℝ => T / a)
      Filter.atTop Filter.atTop :=
    (tendsto_div_const_atTop_of_pos ha).2 tendsto_id
  have hatan : Tendsto
      (fun T : ℝ => Real.arctan (T / a))
      Filter.atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin
      Real.tendsto_arctan_atTop).comp hdiv
  have hreal : Tendsto
      (fun T : ℝ => 2 * Real.arctan (T / a))
      Filter.atTop (𝓝 Real.pi) := by
    convert! (tendsto_const_nhds.mul hatan) using 1
    all_goals ring_nf
  have hcomplex : Tendsto
      (fun T : ℝ =>
        ((2 * Real.arctan (T / a) : ℝ) : ℂ))
      Filter.atTop (𝓝 (Real.pi : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact hcomplex.congr'
    (Filter.Eventually.of_forall
      (fun T : ℝ =>
        (saddleCauchyPole_symmetric_intervalIntegral
          ha.ne' T).symm))

theorem saddleCauchyPole_symmetric_intervalIntegral_tendsto_neg
    {a : ℝ} (ha : a < 0) :
    Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹)
      Filter.atTop (𝓝 (-(Real.pi : ℂ))) := by
  have hdiv : Tendsto (fun T : ℝ => T / a)
      Filter.atTop Filter.atBot :=
    (tendsto_div_const_atBot_of_neg ha).2 tendsto_id
  have hatan : Tendsto
      (fun T : ℝ => Real.arctan (T / a))
      Filter.atTop (𝓝 (-(Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin
      Real.tendsto_arctan_atBot).comp hdiv
  have hreal : Tendsto
      (fun T : ℝ => 2 * Real.arctan (T / a))
      Filter.atTop (𝓝 (-Real.pi)) := by
    convert! (tendsto_const_nhds.mul hatan) using 1
    all_goals ring_nf
  have hcomplex : Tendsto
      (fun T : ℝ =>
        ((2 * Real.arctan (T / a) : ℝ) : ℂ))
      Filter.atTop (𝓝 (-(Real.pi : ℂ))) := by
    simpa only [Function.comp_apply, Complex.ofReal_neg] using!
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        hreal)
  exact hcomplex.congr'
    (Filter.Eventually.of_forall
      (fun T : ℝ =>
        (saddleCauchyPole_symmetric_intervalIntegral
          ha.ne T).symm))

theorem saddleShiftedCauchyPole_symmetric_intervalIntegral_tendsto_pos
    (n : ℕ) {a : ℝ}
    (ha : -((2 * n : ℕ) : ℝ) < a) :
    Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          (((a : ℂ) + (t : ℂ) * Complex.I +
            ((2 * n : ℕ) : ℂ))⁻¹))
      Filter.atTop (𝓝 (Real.pi : ℂ)) := by
  have hshift : 0 < a + ((2 * n : ℕ) : ℝ) := by
    linarith
  have hlimit :=
    saddleCauchyPole_symmetric_intervalIntegral_tendsto_pos
      hshift
  apply hlimit.congr'
  filter_upwards [] with T
  apply intervalIntegral.integral_congr
  intro t _
  push_cast
  ring

theorem saddleShiftedCauchyPole_symmetric_intervalIntegral_tendsto_neg
    (n : ℕ) {a : ℝ}
    (ha : a < -((2 * n : ℕ) : ℝ)) :
    Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          (((a : ℂ) + (t : ℂ) * Complex.I +
            ((2 * n : ℕ) : ℂ))⁻¹))
      Filter.atTop (𝓝 (-(Real.pi : ℂ))) := by
  have hshift : a + ((2 * n : ℕ) : ℝ) < 0 := by
    linarith
  have hlimit :=
    saddleCauchyPole_symmetric_intervalIntegral_tendsto_neg
      hshift
  apply hlimit.congr'
  filter_upwards [] with T
  apply intervalIntegral.integral_congr
  intro t _
  push_cast
  ring

theorem saddleGaussianPoleRepresentative_eq_inv_add_slope
    (n : ℕ) {z : ℂ}
    (hz : z + ((2 * n : ℕ) : ℂ) ≠ 0) :
    saddleGaussianPoleRepresentative n z =
      (z + ((2 * n : ℕ) : ℂ))⁻¹ +
        saddleGaussianPoleSlope
          (z + ((2 * n : ℕ) : ℂ)) := by
  rw [saddleGaussianPoleSlope_eq_of_ne hz]
  unfold saddleGaussianPoleRepresentative
  field_simp [hz]
  all_goals ring

theorem saddleGaussianPoleShiftedSlope_differentiable
    (n : ℕ) :
    Differentiable ℂ
      (fun z : ℂ =>
        saddleGaussianPoleSlope
          (z + ((2 * n : ℕ) : ℂ))) :=
  saddleGaussianPoleSlope_differentiable.comp
    (by fun_prop)

theorem saddleGaussianPoleShiftedSlope_boundary_rectangle
    (n : ℕ) (A B T : ℝ) :
    (∫ a in A..B,
      saddleGaussianPoleSlope
        ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ))) -
    (∫ a in A..B,
      saddleGaussianPoleSlope
        ((a : ℂ) + (T : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ))) +
    Complex.I *
      (∫ t in -T..T,
        saddleGaussianPoleSlope
          ((B : ℂ) + (t : ℂ) * Complex.I +
            ((2 * n : ℕ) : ℂ))) -
    Complex.I *
      (∫ t in -T..T,
        saddleGaussianPoleSlope
          ((A : ℂ) + (t : ℂ) * Complex.I +
            ((2 * n : ℕ) : ℂ))) = 0 := by
  have hrectangle :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z : ℂ =>
        saddleGaussianPoleSlope
          (z + ((2 * n : ℕ) : ℂ)))
      ((A : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
      ((B : ℂ) + (T : ℂ) * Complex.I)
      (saddleGaussianPoleShiftedSlope_differentiable
        n).differentiableOn
  simpa [Complex.mul_re, Complex.mul_im, smul_eq_mul] using! hrectangle

theorem saddleGaussianPoleShiftedSlope_horizontalIntegral_tendsto_zero
    {A B : ℝ} (hAB : A ≤ B)
    (n : ℕ) (s : ℝ) (hs : |s| = 1) :
    Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleGaussianPoleSlope
            ((a : ℂ) +
              ((s * T : ℝ) : ℂ) * Complex.I +
                ((2 * n : ℕ) : ℂ)))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hgaussian⟩ :=
    saddleGaussianPoleRepresentative_weighted_horizontalStrip_bound
      (r := 1) (by norm_num : (0 : ℝ) < 1) hAB n
  apply saddleHorizontalIntegral_tendsto_zero
    (F := fun z : ℂ =>
      saddleGaussianPoleSlope
        (z + ((2 * n : ℕ) : ℂ)))
    hAB (C := C + 1) ?_ s hs
  intro a ha t ht
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let q : ℂ := z + ((2 * n : ℕ) : ℂ)
  have hden : |t| ≤ ‖q‖ := by
    try dsimp [q, z]
    simpa [Complex.mul_im] using!
      (Complex.abs_im_le_norm
        ((a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)))
  have hqpos : 0 < ‖q‖ :=
    (lt_of_lt_of_le zero_lt_one ht).trans_le hden
  have hq : q ≠ 0 := norm_pos_iff.mp hqpos
  have hpole : |t| * ‖q⁻¹‖ ≤ 1 := by
    rw [norm_inv, ← div_eq_mul_inv]
    exact (div_le_one hqpos).2 hden
  have hgaussian' :
      |t| * ‖saddleGaussianPoleRepresentative n z‖ ≤ C := by
    simpa [saddleMellinInversePower, z] using!
      hgaussian a ha t ht
  have hslope :
      saddleGaussianPoleSlope q =
        saddleGaussianPoleRepresentative n z - q⁻¹ := by
    have hsplit :=
      saddleGaussianPoleRepresentative_eq_inv_add_slope
        n (z := z)
        (show z + ((2 * n : ℕ) : ℂ) ≠ 0 from hq)
    change saddleGaussianPoleRepresentative n z =
      q⁻¹ + saddleGaussianPoleSlope q at hsplit
    apply (eq_sub_iff_add_eq).2
    simpa [add_comm, q, z] using! hsplit.symm
  change |t| * ‖saddleGaussianPoleSlope q‖ ≤ C + 1
  rw [hslope]
  calc
    |t| *
        ‖saddleGaussianPoleRepresentative n z - q⁻¹‖ ≤
      |t| *
        (‖saddleGaussianPoleRepresentative n z‖ +
          ‖q⁻¹‖) := by
        gcongr
        exact norm_sub_le _ _
    _ = |t| * ‖saddleGaussianPoleRepresentative n z‖ +
      |t| * ‖q⁻¹‖ := by
        ring
    _ ≤ C + 1 := add_le_add hgaussian' hpole

theorem saddleInfiniteRectangle_vertical_limit_eq
    {F : ℂ → ℂ} {A B : ℝ} {u v : ℂ}
    (hleft : Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          F ((A : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop (𝓝 u))
    (hright : Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          F ((B : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop (𝓝 v))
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
    v = u := by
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
      Filter.atTop (𝓝 (Complex.I * v - Complex.I * u)) := by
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
  have hidentity : Complex.I * (v - u) = 0 := by
    simpa [mul_sub] using!
      (tendsto_nhds_unique hlimit hzero)
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hidentity).resolve_left
      Complex.I_ne_zero)

theorem saddleGaussianPoleShiftedSlope_symmetric_intervalIntegral
    (n : ℕ) {a : ℝ}
    (ha : a ≠ -((2 * n : ℕ) : ℝ)) (T : ℝ) :
    (∫ t in -T..T,
      saddleGaussianPoleSlope
        ((a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ))) =
    (∫ t in -T..T,
      saddleGaussianPoleRepresentative n
        ((a : ℂ) + (t : ℂ) * Complex.I)) -
    (∫ t in -T..T,
      (((a : ℂ) + (t : ℂ) * Complex.I +
        ((2 * n : ℕ) : ℂ))⁻¹)) := by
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
  have hgaussian : IntervalIntegrable
      (fun t : ℝ =>
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I))
      volume (-T) T :=
    (saddleGaussianPoleRepresentative_shiftedLine_continuous
      n ha).intervalIntegrable _ _
  have hpole : IntervalIntegrable
      (fun t : ℝ =>
        (((a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ))⁻¹))
      volume (-T) T :=
    (hline.inv₀ hnonzero).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hgaussian hpole]
  apply intervalIntegral.integral_congr
  intro t _
  have hsplit :=
    saddleGaussianPoleRepresentative_eq_inv_add_slope
      n (hnonzero t)
  apply (eq_sub_iff_add_eq).2
  simpa [add_comm] using! hsplit.symm

theorem saddleGaussianPoleShiftedSlope_symmetric_intervalIntegral_tendsto_pos
    (n : ℕ) {a : ℝ}
    (ha : -((2 * n : ℕ) : ℝ) < a) :
    Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          saddleGaussianPoleSlope
            ((a : ℂ) + (t : ℂ) * Complex.I +
              ((2 * n : ℕ) : ℂ)))
      Filter.atTop
      (𝓝 ((∫ t : ℝ,
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I)) -
        (Real.pi : ℂ))) := by
  have hane : a ≠ -((2 * n : ℕ) : ℝ) :=
    ne_of_gt ha
  have hgaussian : Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          saddleGaussianPoleRepresentative n
            ((a : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop
      (𝓝 (∫ t : ℝ,
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral
      (saddleGaussianPoleRepresentative_shiftedLine_integrable
        n hane)
      tendsto_neg_atTop_atBot tendsto_id
  have hpole :=
    saddleShiftedCauchyPole_symmetric_intervalIntegral_tendsto_pos
      n ha
  exact (hgaussian.sub hpole).congr'
    (Filter.Eventually.of_forall
      (fun T : ℝ =>
        (saddleGaussianPoleShiftedSlope_symmetric_intervalIntegral
          n hane T).symm))

theorem saddleGaussianPoleShiftedSlope_symmetric_intervalIntegral_tendsto_neg
    (n : ℕ) {a : ℝ}
    (ha : a < -((2 * n : ℕ) : ℝ)) :
    Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          saddleGaussianPoleSlope
            ((a : ℂ) + (t : ℂ) * Complex.I +
              ((2 * n : ℕ) : ℂ)))
      Filter.atTop
      (𝓝 ((∫ t : ℝ,
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I)) -
        (-(Real.pi : ℂ)))) := by
  have hane : a ≠ -((2 * n : ℕ) : ℝ) :=
    ne_of_lt ha
  have hgaussian : Tendsto
      (fun T : ℝ =>
        ∫ t in -T..T,
          saddleGaussianPoleRepresentative n
            ((a : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop
      (𝓝 (∫ t : ℝ,
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral
      (saddleGaussianPoleRepresentative_shiftedLine_integrable
        n hane)
      tendsto_neg_atTop_atBot tendsto_id
  have hpole :=
    saddleShiftedCauchyPole_symmetric_intervalIntegral_tendsto_neg
      n ha
  exact (hgaussian.sub hpole).congr'
    (Filter.Eventually.of_forall
      (fun T : ℝ =>
        (saddleGaussianPoleShiftedSlope_symmetric_intervalIntegral
          n hane T).symm))

theorem saddleGaussianPoleRepresentative_vertical_integral_jump
    (n : ℕ) {A B : ℝ}
    (hA : A < -((2 * n : ℕ) : ℝ))
    (hB : -((2 * n : ℕ) : ℝ) < B) :
    (∫ t : ℝ,
      saddleGaussianPoleRepresentative n
        ((B : ℂ) + (t : ℂ) * Complex.I)) -
    (∫ t : ℝ,
      saddleGaussianPoleRepresentative n
        ((A : ℂ) + (t : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) := by
  have hAB : A ≤ B := (hA.trans hB).le
  have hleft :=
    saddleGaussianPoleShiftedSlope_symmetric_intervalIntegral_tendsto_neg
      n hA
  have hright :=
    saddleGaussianPoleShiftedSlope_symmetric_intervalIntegral_tendsto_pos
      n hB
  have hlower : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleGaussianPoleSlope
            ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I +
              ((2 * n : ℕ) : ℂ)))
      Filter.atTop (𝓝 0) := by
    simpa using!
      saddleGaussianPoleShiftedSlope_horizontalIntegral_tendsto_zero
        hAB n (-1) (by norm_num)
  have hupper : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleGaussianPoleSlope
            ((a : ℂ) + (T : ℂ) * Complex.I +
              ((2 * n : ℕ) : ℂ)))
      Filter.atTop (𝓝 0) := by
    simpa using!
      saddleGaussianPoleShiftedSlope_horizontalIntegral_tendsto_zero
        hAB n 1 (by norm_num)
  have hidentity :=
    saddleInfiniteRectangle_vertical_limit_eq
      (F := fun z : ℂ =>
        saddleGaussianPoleSlope
          (z + ((2 * n : ℕ) : ℂ)))
      hleft hright hlower hupper
      (fun T : ℝ =>
        saddleGaussianPoleShiftedSlope_boundary_rectangle
          n A B T)
  push_cast
  linear_combination hidentity

theorem saddleMellinInversePower_negativeEvenPole
    (r : ℝ) (n : ℕ) :
    saddleMellinInversePower r
      (-((2 * n : ℕ) : ℂ)) =
      ((r ^ (2 * n) : ℝ) : ℂ) := by
  unfold saddleMellinInversePower
  rw [neg_neg, Complex.cpow_natCast]
  exact (Complex.ofReal_pow r (2 * n)).symm

def saddleMellinInversePowerPoleSlope
    (r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  dslope (saddleMellinInversePower r)
    (-((2 * n : ℕ) : ℂ)) z

theorem saddleMellinInversePowerPoleSlope_differentiable
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Differentiable ℂ
      (saddleMellinInversePowerPoleSlope r n) := by
  unfold saddleMellinInversePowerPoleSlope
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope
      (s := Set.univ)
      (c := -((2 * n : ℕ) : ℂ))
      (show Set.univ ∈ 𝓝 (-((2 * n : ℕ) : ℂ))
        from univ_mem)).mpr
      (saddleMellinInversePower_differentiable
        hr).differentiableOn)

def saddleGaussianPoleWeightedCorrection
    (r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((z + ((2 * n : ℕ) : ℂ)) ^ 2) *
    saddleMellinInversePowerPoleSlope r n z

theorem saddleGaussianPoleWeightedCorrection_differentiable
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Differentiable ℂ
      (saddleGaussianPoleWeightedCorrection r n) := by
  unfold saddleGaussianPoleWeightedCorrection
  have hgaussian : Differentiable ℂ
      (fun z : ℂ =>
        Complex.exp ((z + ((2 * n : ℕ) : ℂ)) ^ 2)) := by
    fun_prop
  exact hgaussian.mul
    (saddleMellinInversePowerPoleSlope_differentiable
      hr n)

theorem saddleGaussianPoleWeightedRepresentative_eq_pole_add_correction
    {r : ℝ} (n : ℕ) {z : ℂ}
    (hz : z + ((2 * n : ℕ) : ℂ) ≠ 0) :
    saddleMellinInversePower r z *
        saddleGaussianPoleRepresentative n z =
      saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        saddleGaussianPoleRepresentative n z +
      saddleGaussianPoleWeightedCorrection r n z := by
  let p : ℂ := -((2 * n : ℕ) : ℂ)
  let q : ℂ := z + ((2 * n : ℕ) : ℂ)
  have hslope :=
    sub_smul_dslope (saddleMellinInversePower r) p z
  have hcoordinate : z - p = q := by
    try dsimp [p, q]
    ring
  rw [hcoordinate, smul_eq_mul] at hslope
  have hdiv :
      saddleMellinInversePowerPoleSlope r n z =
        (saddleMellinInversePower r z -
          saddleMellinInversePower r p) / q := by
    apply (eq_div_iff (show q ≠ 0 from hz)).2
    unfold saddleMellinInversePowerPoleSlope
    change dslope (saddleMellinInversePower r) p z * q =
      saddleMellinInversePower r z -
        saddleMellinInversePower r p
    simpa [mul_comm] using! hslope
  unfold saddleGaussianPoleRepresentative
    saddleGaussianPoleWeightedCorrection
  change saddleMellinInversePower r z *
      (Complex.exp (q ^ 2) / q) =
    saddleMellinInversePower r p *
        (Complex.exp (q ^ 2) / q) +
      Complex.exp (q ^ 2) *
        saddleMellinInversePowerPoleSlope r n z
  rw [hdiv]
  field_simp [hz]
  all_goals ring

theorem saddleGaussianPole_shiftedLine_ne_zero
    (n : ℕ) {a : ℝ}
    (ha : a ≠ -((2 * n : ℕ) : ℝ))
    (t : ℝ) :
    (a : ℂ) + (t : ℂ) * Complex.I +
      ((2 * n : ℕ) : ℂ) ≠ 0 := by
  intro hzero
  apply ha
  have hre := congrArg Complex.re hzero
  norm_num [Complex.mul_re] at hre
  push_cast
  linarith

theorem saddleGaussianPoleWeightedCorrection_eq_sub
    {r : ℝ} (n : ℕ) {z : ℂ}
    (hz : z + ((2 * n : ℕ) : ℂ) ≠ 0) :
    saddleGaussianPoleWeightedCorrection r n z =
      saddleMellinInversePower r z *
        saddleGaussianPoleRepresentative n z -
      saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        saddleGaussianPoleRepresentative n z := by
  have hsplit :=
    saddleGaussianPoleWeightedRepresentative_eq_pole_add_correction
      (r := r) n hz
  apply (eq_sub_iff_add_eq).2
  simpa [add_comm] using! hsplit.symm

theorem saddleGaussianPoleWeightedCorrection_shiftedLine_integrable
    {r a : ℝ} (hr : 0 < r)
    (n : ℕ) (ha : a ≠ -((2 * n : ℕ) : ℝ)) :
    Integrable (fun t : ℝ =>
      saddleGaussianPoleWeightedCorrection r n
        ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hweighted :=
    saddleGaussianPoleRepresentative_shiftedLine_weighted_integrable
      n ha hr
  have hunweighted :=
    saddleGaussianPoleRepresentative_shiftedLine_integrable n ha
  have hconstant :=
    hunweighted.const_mul
      (saddleMellinInversePower r
        (-((2 * n : ℕ) : ℂ)))
  apply (hweighted.sub hconstant).congr
  filter_upwards [] with t
  exact
    (saddleGaussianPoleWeightedCorrection_eq_sub
      n (saddleGaussianPole_shiftedLine_ne_zero
        n ha t)).symm

theorem saddleGaussianPoleWeightedCorrection_horizontalStrip_bound
    {r A B : ℝ} (hr : 0 < r) (hAB : A ≤ B)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ Set.Icc A B, ∀ t : ℝ,
        1 ≤ |t| →
          |t| *
            ‖saddleGaussianPoleWeightedCorrection r n
              ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨Cw, hCw, hweighted⟩ :=
    saddleGaussianPoleRepresentative_weighted_horizontalStrip_bound
      hr hAB n
  obtain ⟨Cu, hCu, hunweighted⟩ :=
    saddleGaussianPoleRepresentative_weighted_horizontalStrip_bound
      (r := 1) (by norm_num : (0 : ℝ) < 1) hAB n
  let p : ℂ := -((2 * n : ℕ) : ℂ)
  refine ⟨Cw + ‖saddleMellinInversePower r p‖ * Cu,
    by positivity, ?_⟩
  intro a ha t ht
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let q : ℂ := z + ((2 * n : ℕ) : ℂ)
  have hden : |t| ≤ ‖q‖ := by
    try dsimp [q, z]
    simpa [Complex.mul_im] using!
      (Complex.abs_im_le_norm
        ((a : ℂ) + (t : ℂ) * Complex.I +
          ((2 * n : ℕ) : ℂ)))
  have hqpos : 0 < ‖q‖ :=
    (lt_of_lt_of_le zero_lt_one ht).trans_le hden
  have hq : q ≠ 0 := norm_pos_iff.mp hqpos
  have hweighted' :
      |t| *
        ‖saddleMellinInversePower r z *
          saddleGaussianPoleRepresentative n z‖ ≤ Cw := by
    simpa [z] using! hweighted a ha t ht
  have hunweighted' :
      |t| * ‖saddleGaussianPoleRepresentative n z‖ ≤ Cu := by
    simpa [saddleMellinInversePower, z] using!
      hunweighted a ha t ht
  have hscaled :
      |t| *
        ‖saddleMellinInversePower r p *
          saddleGaussianPoleRepresentative n z‖ ≤
        ‖saddleMellinInversePower r p‖ * Cu := by
    rw [norm_mul]
    calc
      |t| *
          (‖saddleMellinInversePower r p‖ *
            ‖saddleGaussianPoleRepresentative n z‖) =
        ‖saddleMellinInversePower r p‖ *
          (|t| * ‖saddleGaussianPoleRepresentative n z‖) := by
          ring
      _ ≤ ‖saddleMellinInversePower r p‖ * Cu :=
        mul_le_mul_of_nonneg_left hunweighted'
          (norm_nonneg _)
  have hcorrection :=
    saddleGaussianPoleWeightedCorrection_eq_sub
      (r := r) n (z := z)
      (show z + ((2 * n : ℕ) : ℂ) ≠ 0 from hq)
  change |t| * ‖saddleGaussianPoleWeightedCorrection r n z‖ ≤
    Cw + ‖saddleMellinInversePower r p‖ * Cu
  rw [hcorrection]
  change |t| *
      ‖saddleMellinInversePower r z *
        saddleGaussianPoleRepresentative n z -
        saddleMellinInversePower r p *
          saddleGaussianPoleRepresentative n z‖ ≤
    Cw + ‖saddleMellinInversePower r p‖ * Cu
  calc
    |t| *
        ‖saddleMellinInversePower r z *
          saddleGaussianPoleRepresentative n z -
          saddleMellinInversePower r p *
            saddleGaussianPoleRepresentative n z‖ ≤
      |t| *
        (‖saddleMellinInversePower r z *
            saddleGaussianPoleRepresentative n z‖ +
          ‖saddleMellinInversePower r p *
            saddleGaussianPoleRepresentative n z‖) := by
        gcongr
        exact norm_sub_le _ _
    _ = |t| *
          ‖saddleMellinInversePower r z *
            saddleGaussianPoleRepresentative n z‖ +
        |t| *
          ‖saddleMellinInversePower r p *
            saddleGaussianPoleRepresentative n z‖ := by
        ring
    _ ≤ Cw + ‖saddleMellinInversePower r p‖ * Cu :=
      add_le_add hweighted' hscaled

theorem saddleGaussianPoleWeightedCorrection_horizontalIntegral_tendsto_zero
    {r A B : ℝ} (hr : 0 < r) (hAB : A ≤ B)
    (n : ℕ) (s : ℝ) (hs : |s| = 1) :
    Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleGaussianPoleWeightedCorrection r n
            ((a : ℂ) +
              ((s * T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    saddleGaussianPoleWeightedCorrection_horizontalStrip_bound
      hr hAB n
  exact saddleHorizontalIntegral_tendsto_zero
    (F := saddleGaussianPoleWeightedCorrection r n)
    hAB hbound s hs

theorem saddleGaussianPoleWeightedCorrection_boundary_rectangle
    {r : ℝ} (hr : 0 < r)
    (n : ℕ) (A B T : ℝ) :
    (∫ a in A..B,
      saddleGaussianPoleWeightedCorrection r n
        ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ a in A..B,
      saddleGaussianPoleWeightedCorrection r n
        ((a : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I *
      (∫ t in -T..T,
        saddleGaussianPoleWeightedCorrection r n
          ((B : ℂ) + (t : ℂ) * Complex.I)) -
    Complex.I *
      (∫ t in -T..T,
        saddleGaussianPoleWeightedCorrection r n
          ((A : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  have hrectangle :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (saddleGaussianPoleWeightedCorrection r n)
      ((A : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
      ((B : ℂ) + (T : ℂ) * Complex.I)
      (saddleGaussianPoleWeightedCorrection_differentiable
        hr n).differentiableOn
  simpa [Complex.mul_re, Complex.mul_im, smul_eq_mul] using! hrectangle

theorem saddleGaussianPoleWeightedCorrection_vertical_integral_eq
    {r A B : ℝ} (hr : 0 < r)
    (n : ℕ) (hAB : A ≤ B)
    (hA : A ≠ -((2 * n : ℕ) : ℝ))
    (hB : B ≠ -((2 * n : ℕ) : ℝ)) :
    (∫ t : ℝ,
      saddleGaussianPoleWeightedCorrection r n
        ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      saddleGaussianPoleWeightedCorrection r n
        ((A : ℂ) + (t : ℂ) * Complex.I)) := by
  have hleft :=
    saddleGaussianPoleWeightedCorrection_shiftedLine_integrable
      hr n hA
  have hright :=
    saddleGaussianPoleWeightedCorrection_shiftedLine_integrable
      hr n hB
  have hlower : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleGaussianPoleWeightedCorrection r n
            ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
    simpa using!
      saddleGaussianPoleWeightedCorrection_horizontalIntegral_tendsto_zero
        hr hAB n (-1) (by norm_num)
  have hupper : Tendsto
      (fun T : ℝ =>
        ∫ a in A..B,
          saddleGaussianPoleWeightedCorrection r n
            ((a : ℂ) + (T : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
    simpa using!
      saddleGaussianPoleWeightedCorrection_horizontalIntegral_tendsto_zero
        hr hAB n 1 (by norm_num)
  exact saddleInfiniteRectangle_vertical_integral_eq
    hleft hright hlower hupper
    (fun T : ℝ =>
      saddleGaussianPoleWeightedCorrection_boundary_rectangle
        hr n A B T)

theorem saddleGaussianPoleWeightedRepresentative_shiftedLine_integral_eq
    {r a : ℝ} (hr : 0 < r)
    (n : ℕ) (ha : a ≠ -((2 * n : ℕ) : ℝ)) :
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I)) =
      saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        (∫ t : ℝ,
          saddleGaussianPoleRepresentative n
            ((a : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t : ℝ,
          saddleGaussianPoleWeightedCorrection r n
            ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hrepresentative :=
    saddleGaussianPoleRepresentative_shiftedLine_integrable n ha
  have hconstant :=
    hrepresentative.const_mul
      (saddleMellinInversePower r
        (-((2 * n : ℕ) : ℂ)))
  have hcorrection :=
    saddleGaussianPoleWeightedCorrection_shiftedLine_integrable
      hr n ha
  calc
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        saddleGaussianPoleRepresentative n
          ((a : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ,
        saddleMellinInversePower r
            (-((2 * n : ℕ) : ℂ)) *
          saddleGaussianPoleRepresentative n
            ((a : ℂ) + (t : ℂ) * Complex.I) +
          saddleGaussianPoleWeightedCorrection r n
            ((a : ℂ) + (t : ℂ) * Complex.I) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          exact
            saddleGaussianPoleWeightedRepresentative_eq_pole_add_correction
              (r := r) n
              (saddleGaussianPole_shiftedLine_ne_zero
                n ha t)
    _ =
      (∫ t : ℝ,
        saddleMellinInversePower r
            (-((2 * n : ℕ) : ℂ)) *
          saddleGaussianPoleRepresentative n
            ((a : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ t : ℝ,
        saddleGaussianPoleWeightedCorrection r n
          ((a : ℂ) + (t : ℂ) * Complex.I)) :=
      integral_add hconstant hcorrection
    _ =
      saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        (∫ t : ℝ,
          saddleGaussianPoleRepresentative n
            ((a : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ t : ℝ,
        saddleGaussianPoleWeightedCorrection r n
          ((a : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [integral_const_mul_of_integrable hrepresentative]

theorem saddleGaussianPoleWeightedRepresentative_vertical_integral_jump
    {r A B : ℝ} (hr : 0 < r)
    (n : ℕ)
    (hA : A < -((2 * n : ℕ) : ℝ))
    (hB : -((2 * n : ℕ) : ℝ) < B) :
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((B : ℂ) + (t : ℂ) * Complex.I) *
        saddleGaussianPoleRepresentative n
          ((B : ℂ) + (t : ℂ) * Complex.I)) -
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((A : ℂ) + (t : ℂ) * Complex.I) *
        saddleGaussianPoleRepresentative n
          ((A : ℂ) + (t : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((r ^ (2 * n) : ℝ) : ℂ) := by
  have hAB : A ≤ B := (hA.trans hB).le
  have hAne : A ≠ -((2 * n : ℕ) : ℝ) :=
    ne_of_lt hA
  have hBne : B ≠ -((2 * n : ℕ) : ℝ) :=
    ne_of_gt hB
  rw [saddleGaussianPoleWeightedRepresentative_shiftedLine_integral_eq
    hr n hBne,
    saddleGaussianPoleWeightedRepresentative_shiftedLine_integral_eq
      hr n hAne]
  have hcorrection :=
    saddleGaussianPoleWeightedCorrection_vertical_integral_eq
      hr n hAB hAne hBne
  have hgaussian :=
    saddleGaussianPoleRepresentative_vertical_integral_jump
      n hA hB
  calc
    saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        (∫ t : ℝ,
          saddleGaussianPoleRepresentative n
            ((B : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t : ℝ,
          saddleGaussianPoleWeightedCorrection r n
            ((B : ℂ) + (t : ℂ) * Complex.I)) -
      (saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        (∫ t : ℝ,
          saddleGaussianPoleRepresentative n
            ((A : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t : ℝ,
          saddleGaussianPoleWeightedCorrection r n
            ((A : ℂ) + (t : ℂ) * Complex.I))) =
      saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        ((∫ t : ℝ,
          saddleGaussianPoleRepresentative n
            ((B : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ,
            saddleGaussianPoleRepresentative n
              ((A : ℂ) + (t : ℂ) * Complex.I))) := by
        rw [hcorrection]
        ring
    _ = saddleMellinInversePower r
          (-((2 * n : ℕ) : ℂ)) *
        ((2 * Real.pi : ℝ) : ℂ) := by
        rw [hgaussian]
    _ = ((2 * Real.pi : ℝ) : ℂ) *
        ((r ^ (2 * n) : ℝ) : ℂ) := by
        rw [saddleMellinInversePower_negativeEvenPole]
        ring

theorem saddleFiniteGaussianPoleWeighted_shiftedLine_integrable
    {r a : ℝ} (hr : 0 < r)
    (c : ℕ → ℂ) (N : ℕ)
    (ha : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ)) :
    Integrable (fun t : ℝ =>
      ∑ n ∈ Finset.range (N + 1),
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          (c n *
            saddleGaussianPoleRepresentative n
              ((a : ℂ) + (t : ℂ) * Complex.I))) := by
  apply integrable_finsetSum
  intro n _
  have hterm :=
    (saddleGaussianPoleRepresentative_shiftedLine_weighted_integrable
      n (ha n) hr).const_mul (c n)
  exact hterm.congr
    (Filter.Eventually.of_forall
      (fun t : ℝ => by ring))

theorem saddleFiniteGaussianPoleWeighted_shiftedLine_integral
    {r a : ℝ} (hr : 0 < r)
    (c : ℕ → ℂ) (N : ℕ)
    (ha : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ)) :
    (∫ t : ℝ,
      ∑ n ∈ Finset.range (N + 1),
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          (c n *
            saddleGaussianPoleRepresentative n
              ((a : ℂ) + (t : ℂ) * Complex.I))) =
      ∑ n ∈ Finset.range (N + 1),
        c n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hterm (n : ℕ) :
      Integrable (fun t : ℝ =>
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          (c n *
            saddleGaussianPoleRepresentative n
              ((a : ℂ) + (t : ℂ) * Complex.I))) := by
    have h :=
      (saddleGaussianPoleRepresentative_shiftedLine_weighted_integrable
        n (ha n) hr).const_mul (c n)
    exact h.congr
      (Filter.Eventually.of_forall
        (fun t : ℝ => by ring))
  rw [MeasureTheory.integral_finsetSum
    (Finset.range (N + 1))
      (fun n _ => hterm n)]
  apply Finset.sum_congr rfl
  intro n _
  have hweighted :=
    saddleGaussianPoleRepresentative_shiftedLine_weighted_integrable
      n (ha n) hr
  calc
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        (c n *
          saddleGaussianPoleRepresentative n
            ((a : ℂ) + (t : ℂ) * Complex.I))) =
      ∫ t : ℝ,
        c n *
          (saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
            saddleGaussianPoleRepresentative n
              ((a : ℂ) + (t : ℂ) * Complex.I)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with t
        ring
    _ = c n *
        (∫ t : ℝ,
          saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
            saddleGaussianPoleRepresentative n
              ((a : ℂ) + (t : ℂ) * Complex.I)) :=
      integral_const_mul_of_integrable hweighted

theorem plusSaddleFiniteRapidContourIntegrand_shiftedLine_integral_eq
    {ε ℓ a r : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < a)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ)) :
    (∫ t : ℝ,
      plusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          plusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hdata :=
    plusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder hpole hr
  have hsum :=
    saddleFiniteGaussianPoleWeighted_shiftedLine_integrable
      hr (plusSaddlePoleResidue ε ℓ) N hpole
  calc
    (∫ t : ℝ,
      plusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((a : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ,
        saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
          plusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I) -
        ∑ n ∈ Finset.range (N + 1),
          saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
            (plusSaddlePoleResidue ε ℓ n *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          have hz :
              (a : ℂ) + (t : ℂ) * Complex.I ∈
                saddleFinitePoleHalfPlane N := by
            change -(2 * ((N : ℝ) + 1)) <
              ((a : ℂ) + (t : ℂ) * Complex.I).re
            simpa [Complex.mul_re] using! hhalf
          unfold plusSaddleFiniteRapidContourIntegrand
          rw [plusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
            hε horder ℓ N hz
              (saddleShiftedLine_ne_pole hpole t)]
          unfold plusSaddleFiniteRapidPoleSubtraction
          rw [mul_sub, Finset.mul_sum]
    _ =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          plusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ,
        ∑ n ∈ Finset.range (N + 1),
          saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
            (plusSaddlePoleResidue ε ℓ n *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I))) :=
      MeasureTheory.integral_sub hdata hsum
    _ =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          plusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [saddleFiniteGaussianPoleWeighted_shiftedLine_integral
          hr (plusSaddlePoleResidue ε ℓ) N hpole]

theorem minusSaddleFiniteRapidContourIntegrand_shiftedLine_integral_eq
    {ε ℓ a r : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < a)
    (hpole : ∀ n : ℕ, a ≠ -((2 * n : ℕ) : ℝ)) :
    (∫ t : ℝ,
      minusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          minusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hdata :=
    minusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder hpole hr
  have hsum :=
    saddleFiniteGaussianPoleWeighted_shiftedLine_integrable
      hr (minusSaddlePoleResidue ε ℓ) N hpole
  calc
    (∫ t : ℝ,
      minusSaddleFiniteRapidContourIntegrand ε ℓ N r
        ((a : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ,
        saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
          minusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I) -
        ∑ n ∈ Finset.range (N + 1),
          saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
            (minusSaddlePoleResidue ε ℓ n *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          have hz :
              (a : ℂ) + (t : ℂ) * Complex.I ∈
                saddleFinitePoleHalfPlane N := by
            change -(2 * ((N : ℝ) + 1)) <
              ((a : ℂ) + (t : ℂ) * Complex.I).re
            simpa [Complex.mul_re] using! hhalf
          unfold minusSaddleFiniteRapidContourIntegrand
          rw [minusSaddleFiniteRapidPoleRegularPart_eq_subtraction_of_not_pole
            hε horder ℓ N hz
              (saddleShiftedLine_ne_pole hpole t)]
          unfold minusSaddleFiniteRapidPoleSubtraction
          rw [mul_sub, Finset.mul_sum]
    _ =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          minusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ,
        ∑ n ∈ Finset.range (N + 1),
          saddleMellinInversePower r
            ((a : ℂ) + (t : ℂ) * Complex.I) *
            (minusSaddlePoleResidue ε ℓ n *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I))) :=
      MeasureTheory.integral_sub hdata hsum
    _ =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((a : ℂ) + (t : ℂ) * Complex.I) *
          minusSaddleMellinData ε ℓ
            ((a : ℂ) + (t : ℂ) * Complex.I)) -
      ∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((a : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [saddleFiniteGaussianPoleWeighted_shiftedLine_integral
          hr (minusSaddlePoleResidue ε ℓ) N hpole]

theorem saddleFiniteGaussianPoleWeighted_vertical_integral_jump
    {r A B : ℝ} (hr : 0 < r)
    (c : ℕ → ℂ) (N : ℕ)
    (hcross : ∀ n ∈ Finset.range (N + 1),
      A < -((2 * n : ℕ) : ℝ) ∧
        -((2 * n : ℕ) : ℝ) < B) :
    (∑ n ∈ Finset.range (N + 1),
      c n *
        (∫ t : ℝ,
          saddleMellinInversePower r
            ((B : ℂ) + (t : ℂ) * Complex.I) *
            saddleGaussianPoleRepresentative n
              ((B : ℂ) + (t : ℂ) * Complex.I))) -
    (∑ n ∈ Finset.range (N + 1),
      c n *
        (∫ t : ℝ,
          saddleMellinInversePower r
            ((A : ℂ) + (t : ℂ) * Complex.I) *
            saddleGaussianPoleRepresentative n
              ((A : ℂ) + (t : ℂ) * Complex.I))) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ n ∈ Finset.range (N + 1),
          c n * ((r ^ (2 * n) : ℝ) : ℂ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ n ∈ Finset.range (N + 1),
      (c n *
        (∫ t : ℝ,
          saddleMellinInversePower r
            ((B : ℂ) + (t : ℂ) * Complex.I) *
            saddleGaussianPoleRepresentative n
              ((B : ℂ) + (t : ℂ) * Complex.I)) -
       c n *
        (∫ t : ℝ,
          saddleMellinInversePower r
            ((A : ℂ) + (t : ℂ) * Complex.I) *
            saddleGaussianPoleRepresentative n
              ((A : ℂ) + (t : ℂ) * Complex.I)))) =
      ∑ n ∈ Finset.range (N + 1),
        c n *
          ((∫ t : ℝ,
            saddleMellinInversePower r
              ((B : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((B : ℂ) + (t : ℂ) * Complex.I)) -
           (∫ t : ℝ,
            saddleMellinInversePower r
              ((A : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((A : ℂ) + (t : ℂ) * Complex.I))) := by
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ =
      ∑ n ∈ Finset.range (N + 1),
        c n *
          (((2 * Real.pi : ℝ) : ℂ) *
            ((r ^ (2 * n) : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [saddleGaussianPoleWeightedRepresentative_vertical_integral_jump
          hr n (hcross n hn).1 (hcross n hn).2]
    _ = ((2 * Real.pi : ℝ) : ℂ) *
        ∑ n ∈ Finset.range (N + 1),
          c n * ((r ^ (2 * n) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring

theorem plusSaddleMellinData_vertical_integral_residue_expansion
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B)
    (hApole : ∀ n : ℕ, A ≠ -((2 * n : ℕ) : ℝ))
    (hBpole : ∀ n : ℕ, B ≠ -((2 * n : ℕ) : ℝ))
    (hcross : ∀ n ∈ Finset.range (N + 1),
      A < -((2 * n : ℕ) : ℝ) ∧
        -((2 * n : ℕ) : ℝ) < B) :
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((B : ℂ) + (t : ℂ) * Complex.I) *
        plusSaddleMellinData ε ℓ
          ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((A : ℂ) + (t : ℂ) * Complex.I) *
        plusSaddleMellinData ε ℓ
          ((A : ℂ) + (t : ℂ) * Complex.I)) +
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ n ∈ Finset.range (N + 1),
          plusSaddlePoleResidue ε ℓ n *
            ((r ^ (2 * n) : ℝ) : ℂ) := by
  have hhalfB : -(2 * ((N : ℝ) + 1)) < B :=
    hhalf.trans_le hAB
  have hcontour :=
    plusSaddleFiniteRapidContourIntegrand_vertical_integral_eq
      hε hℓ horder hr N hhalf hAB hApole hBpole
  rw [plusSaddleFiniteRapidContourIntegrand_shiftedLine_integral_eq
        hε hℓ horder hr N hhalfB hBpole,
      plusSaddleFiniteRapidContourIntegrand_shiftedLine_integral_eq
        hε hℓ horder hr N hhalf hApole]
    at hcontour
  have hsum :=
    saddleFiniteGaussianPoleWeighted_vertical_integral_jump
      hr (plusSaddlePoleResidue ε ℓ) N hcross
  calc
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((B : ℂ) + (t : ℂ) * Complex.I) *
        plusSaddleMellinData ε ℓ
          ((B : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((A : ℂ) + (t : ℂ) * Complex.I) *
          plusSaddleMellinData ε ℓ
            ((A : ℂ) + (t : ℂ) * Complex.I)) +
      ((∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((B : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((B : ℂ) + (t : ℂ) * Complex.I))) -
       (∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((A : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((A : ℂ) + (t : ℂ) * Complex.I)))) := by
        linear_combination hcontour
    _ =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((A : ℂ) + (t : ℂ) * Complex.I) *
          plusSaddleMellinData ε ℓ
            ((A : ℂ) + (t : ℂ) * Complex.I)) +
        ((2 * Real.pi : ℝ) : ℂ) *
          ∑ n ∈ Finset.range (N + 1),
            plusSaddlePoleResidue ε ℓ n *
              ((r ^ (2 * n) : ℝ) : ℂ) := by
          rw [hsum]

theorem minusSaddleMellinData_vertical_integral_residue_expansion
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ)
    (hhalf : -(2 * ((N : ℝ) + 1)) < A)
    (hAB : A ≤ B)
    (hApole : ∀ n : ℕ, A ≠ -((2 * n : ℕ) : ℝ))
    (hBpole : ∀ n : ℕ, B ≠ -((2 * n : ℕ) : ℝ))
    (hcross : ∀ n ∈ Finset.range (N + 1),
      A < -((2 * n : ℕ) : ℝ) ∧
        -((2 * n : ℕ) : ℝ) < B) :
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((B : ℂ) + (t : ℂ) * Complex.I) *
        minusSaddleMellinData ε ℓ
          ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((A : ℂ) + (t : ℂ) * Complex.I) *
        minusSaddleMellinData ε ℓ
          ((A : ℂ) + (t : ℂ) * Complex.I)) +
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ n ∈ Finset.range (N + 1),
          minusSaddlePoleResidue ε ℓ n *
            ((r ^ (2 * n) : ℝ) : ℂ) := by
  have hhalfB : -(2 * ((N : ℝ) + 1)) < B :=
    hhalf.trans_le hAB
  have hcontour :=
    minusSaddleFiniteRapidContourIntegrand_vertical_integral_eq
      hε hℓ horder hr N hhalf hAB hApole hBpole
  rw [minusSaddleFiniteRapidContourIntegrand_shiftedLine_integral_eq
        hε hℓ horder hr N hhalfB hBpole,
      minusSaddleFiniteRapidContourIntegrand_shiftedLine_integral_eq
        hε hℓ horder hr N hhalf hApole]
    at hcontour
  have hsum :=
    saddleFiniteGaussianPoleWeighted_vertical_integral_jump
      hr (minusSaddlePoleResidue ε ℓ) N hcross
  calc
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((B : ℂ) + (t : ℂ) * Complex.I) *
        minusSaddleMellinData ε ℓ
          ((B : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((A : ℂ) + (t : ℂ) * Complex.I) *
          minusSaddleMellinData ε ℓ
            ((A : ℂ) + (t : ℂ) * Complex.I)) +
      ((∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((B : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((B : ℂ) + (t : ℂ) * Complex.I))) -
       (∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n *
          (∫ t : ℝ,
            saddleMellinInversePower r
              ((A : ℂ) + (t : ℂ) * Complex.I) *
              saddleGaussianPoleRepresentative n
                ((A : ℂ) + (t : ℂ) * Complex.I)))) := by
        linear_combination hcontour
    _ =
      (∫ t : ℝ,
        saddleMellinInversePower r
          ((A : ℂ) + (t : ℂ) * Complex.I) *
          minusSaddleMellinData ε ℓ
            ((A : ℂ) + (t : ℂ) * Complex.I)) +
        ((2 * Real.pi : ℝ) : ℂ) *
          ∑ n ∈ Finset.range (N + 1),
            minusSaddlePoleResidue ε ℓ n *
              ((r ^ (2 * n) : ℝ) : ℂ) := by
          rw [hsum]

def saddleTaylorContour (N : ℕ) : ℝ :=
  -((2 * N + 1 : ℕ) : ℝ)

theorem saddleTaylorContour_mem_halfPlane (N : ℕ) :
    -(2 * ((N : ℝ) + 1)) < saddleTaylorContour N := by
  unfold saddleTaylorContour
  push_cast
  linarith

theorem saddleTaylorContour_ne_pole (N n : ℕ) :
    saddleTaylorContour N ≠ -((2 * n : ℕ) : ℝ) := by
  intro heq
  unfold saddleTaylorContour at heq
  have hcast :
      ((2 * N + 1 : ℕ) : ℝ) =
        ((2 * n : ℕ) : ℝ) :=
    neg_injective heq
  have hnat : 2 * N + 1 = 2 * n := by
    exact_mod_cast hcast
  omega

theorem saddlePositiveContour_ne_pole
    {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    ℓ ≠ -((2 * n : ℕ) : ℝ) := by
  have hnonpos : -((2 * n : ℕ) : ℝ) ≤ 0 := by
    exact neg_nonpos.mpr (Nat.cast_nonneg (2 * n))
  exact ne_of_gt (hnonpos.trans_lt hℓ)

theorem saddleTaylorContour_crosses_poles
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    ∀ n ∈ Finset.range (N + 1),
      saddleTaylorContour N < -((2 * n : ℕ) : ℝ) ∧
        -((2 * n : ℕ) : ℝ) < ℓ := by
  intro n hn
  have hnle : n ≤ N := by
    have hnlt := Finset.mem_range.mp hn
    omega
  constructor
  · unfold saddleTaylorContour
    apply neg_lt_neg
    exact_mod_cast (show 2 * n < 2 * N + 1 by omega)
  · have hnonpos : -((2 * n : ℕ) : ℝ) ≤ 0 := by
      exact neg_nonpos.mpr (Nat.cast_nonneg (2 * n))
    exact hnonpos.trans_lt hℓ

theorem saddleTaylorContour_le_positive
    {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    saddleTaylorContour N ≤ ℓ := by
  have hnonpos : saddleTaylorContour N ≤ 0 := by
    unfold saddleTaylorContour
    exact neg_nonpos.mpr (Nat.cast_nonneg (2 * N + 1))
  exact hnonpos.trans hℓ.le

theorem plusSaddleProfile_eq_normalized_vertical_integral
    {ε ℓ r : ℝ} (hr : 0 < r) :
    plusSaddleProfile ε ℓ r =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ,
          saddleMellinInversePower r
            ((ℓ : ℂ) + (t : ℂ) * Complex.I) *
            plusSaddleMellinData ε ℓ
              ((ℓ : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold plusSaddleProfile
  rw [if_neg hr.ne']
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul]
  rfl

theorem minusSaddleProfile_eq_normalized_vertical_integral
    {ε ℓ r : ℝ} (hr : 0 < r) :
    minusSaddleProfile ε ℓ r =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ,
          saddleMellinInversePower r
            ((ℓ : ℂ) + (t : ℂ) * Complex.I) *
            minusSaddleMellinData ε ℓ
              ((ℓ : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold minusSaddleProfile
  rw [if_neg hr.ne']
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul]
  rfl

def plusSaddleTaylorRemainder
    (ε ℓ : ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((saddleTaylorContour N : ℂ) +
          (t : ℂ) * Complex.I) *
        plusSaddleMellinData ε ℓ
          ((saddleTaylorContour N : ℂ) +
            (t : ℂ) * Complex.I))

def minusSaddleTaylorRemainder
    (ε ℓ : ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ t : ℝ,
      saddleMellinInversePower r
        ((saddleTaylorContour N : ℂ) +
          (t : ℂ) * Complex.I) *
        minusSaddleMellinData ε ℓ
          ((saddleTaylorContour N : ℂ) +
            (t : ℂ) * Complex.I))

theorem plusSaddlePoleResidue_zero
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) :
    plusSaddlePoleResidue ε ℓ 0 =
      (saddleOriginValue ε ℓ : ℂ) := by
  simpa [plusSaddlePoleResidue] using!
    (two_mul_plusSaddleRegularMellinFactor_zero
      (ε := ε) hℓ)

theorem minusSaddlePoleResidue_zero
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) :
    minusSaddlePoleResidue ε ℓ 0 =
      (saddleOriginValue ε ℓ : ℂ) := by
  simpa [minusSaddlePoleResidue] using!
    (two_mul_minusSaddleRegularMellinFactor_zero
      (ε := ε) hℓ)

theorem plusSaddleProfile_eq_residue_sum_add_remainder
    {ε ℓ r : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ) :
    plusSaddleProfile ε ℓ r =
      (∑ n ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ n *
          ((r ^ (2 * n) : ℝ) : ℂ)) +
      plusSaddleTaylorRemainder ε ℓ N r := by
  have hcontour :=
    plusSaddleMellinData_vertical_integral_residue_expansion
      hε hℓ horder hr N
      (saddleTaylorContour_mem_halfPlane N)
      (saddleTaylorContour_le_positive hℓ N)
      (fun n : ℕ => saddleTaylorContour_ne_pole N n)
      (fun n : ℕ => saddlePositiveContour_ne_pole hℓ n)
      (saddleTaylorContour_crosses_poles hℓ N)
  have hnormal :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [plusSaddleProfile_eq_normalized_vertical_integral hr,
    hcontour]
  unfold plusSaddleTaylorRemainder
  rw [mul_add, ← mul_assoc, hnormal, one_mul]
  ring

theorem minusSaddleProfile_eq_residue_sum_add_remainder
    {ε ℓ r : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (N : ℕ) :
    minusSaddleProfile ε ℓ r =
      (∑ n ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ n *
          ((r ^ (2 * n) : ℝ) : ℂ)) +
      minusSaddleTaylorRemainder ε ℓ N r := by
  have hcontour :=
    minusSaddleMellinData_vertical_integral_residue_expansion
      hε hℓ horder hr N
      (saddleTaylorContour_mem_halfPlane N)
      (saddleTaylorContour_le_positive hℓ N)
      (fun n : ℕ => saddleTaylorContour_ne_pole N n)
      (fun n : ℕ => saddlePositiveContour_ne_pole hℓ n)
      (saddleTaylorContour_crosses_poles hℓ N)
  have hnormal :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [minusSaddleProfile_eq_normalized_vertical_integral hr,
    hcontour]
  unfold minusSaddleTaylorRemainder
  rw [mul_add, ← mul_assoc, hnormal, one_mul]
  ring

theorem saddleMellinInversePower_shiftedLine_integral_norm
    {r a : ℝ} (hr : 0 < r)
    (F : ℂ → ℂ)
    (hF : Integrable
      (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * Complex.I))) :
    (∫ t : ℝ,
      ‖saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        F ((a : ℂ) + (t : ℂ) * Complex.I)‖) =
      r ^ (-a) *
        (∫ t : ℝ,
          ‖F ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
  calc
    (∫ t : ℝ,
      ‖saddleMellinInversePower r
        ((a : ℂ) + (t : ℂ) * Complex.I) *
        F ((a : ℂ) + (t : ℂ) * Complex.I)‖) =
      ∫ t : ℝ,
        r ^ (-a) *
          ‖F ((a : ℂ) + (t : ℂ) * Complex.I)‖ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with t
        rw [norm_mul,
          saddleMellinInversePower_shiftedLine_norm hr a t]
    _ = r ^ (-a) *
        (∫ t : ℝ,
          ‖F ((a : ℂ) + (t : ℂ) * Complex.I)‖) :=
      integral_const_mul_of_integrable hF.norm

theorem saddleTaylorContour_rpow
    (r : ℝ) (N : ℕ) :
    r ^ (-(saddleTaylorContour N)) =
      r ^ (2 * N + 1) := by
  unfold saddleTaylorContour
  rw [neg_neg, Real.rpow_natCast]

end

noncomputable section

open Filter
open scoped Topology

def wallisProduct (n : ℕ) : ℝ := Real.Wallis.W n

theorem wallisProduct_pos (n : ℕ) : 0 < wallisProduct n :=
  Real.Wallis.W_pos n

theorem tendsto_wallisProduct :
    Tendsto wallisProduct atTop (nhds (Real.pi / 2)) :=
  Real.Wallis.tendsto_W_nhds_pi_div_two

theorem tendsto_log_wallisProduct :
    Tendsto (fun n : ℕ => Real.log (wallisProduct n))
      atTop (nhds (Real.log (Real.pi / 2))) := by
  exact (Real.continuousAt_log (by positivity)).tendsto.comp
    tendsto_wallisProduct

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

def frullaniKernel (a b x : ℝ) : ℝ :=
  (Real.exp (-a * x) - Real.exp (-b * x)) / x

theorem laplaceKernel_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) := by
  exact integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0

theorem integral_laplaceKernel {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, Real.exp (-a * x)) = a⁻¹ := by
  simpa using! (integral_exp_mul_Ioi (by linarith : -a < 0) 0)

theorem intervalIntegral_laplaceKernel {x : ℝ} (hx : x ≠ 0)
    (a b : ℝ) :
    (∫ s in a..b, Real.exp (-s * x)) = frullaniKernel a b x := by
  have hderiv (s : ℝ) :
      HasDerivAt (fun u : ℝ => -Real.exp (-u * x) / x)
        (Real.exp (-s * x)) s := by
    convert! (((Real.hasDerivAt_exp (-s * x)).comp s
      ((hasDerivAt_id s).neg.mul_const x)).neg.div_const x)
      using 1; field_simp [hx]
  have hint :
      IntervalIntegrable (fun s : ℝ => Real.exp (-s * x))
        volume a b :=
    ((Real.continuous_exp.comp
      (continuous_id.neg.mul continuous_const)).intervalIntegrable a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) hint]
  unfold frullaniKernel
  ring

theorem laplaceParameter_integrable {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    Integrable
      (Function.uncurry (fun s x : ℝ => Real.exp (-s * x)))
      ((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Ioi 0))) := by
  have hmeas :
      AEStronglyMeasurable
        (Function.uncurry (fun s x : ℝ => Real.exp (-s * x)))
        ((volume.restrict (Set.uIoc a b)).prod
          (volume.restrict (Ioi 0))) := by
    fun_prop
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hspos : 0 < s := by
      rw [Set.uIoc_of_le hab] at hs
      linarith [hs.1]
    exact laplaceKernel_integrable hspos
  · have hnonzero :
        ∀ s ∈ Set.uIcc a b, s ≠ 0 := by
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      exact ne_of_gt (lt_of_lt_of_le ha hs.1)
    have hcont : ContinuousOn (fun s : ℝ => s⁻¹) (Set.uIcc a b) :=
      continuousOn_id.inv₀ hnonzero
    have hinv :
        Integrable (fun s : ℝ => s⁻¹)
          (volume.restrict (Set.uIoc a b)) :=
      intervalIntegrable_iff.mp hcont.intervalIntegrable
    apply hinv.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have hspos : 0 < s := by
      rw [Set.uIoc_of_le hab] at hs
      linarith [hs.1]
    symm
    change (∫ y : ℝ in Ioi 0, ‖Real.exp (-s * y)‖) = s⁻¹
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using!
      integral_laplaceKernel hspos

theorem integral_frullaniKernel {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ x : ℝ in Ioi 0, frullaniKernel a b x) =
      Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  calc
    (∫ x : ℝ in Ioi 0, frullaniKernel a b x) =
        ∫ x : ℝ in Ioi 0, ∫ s in a..b, Real.exp (-s * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact (intervalIntegral_laplaceKernel (ne_of_gt hx) a b).symm
    _ = ∫ s in a..b, ∫ x : ℝ in Ioi 0, Real.exp (-s * x) :=
      (intervalIntegral_integral_swap
        (laplaceParameter_integrable ha hab)).symm
    _ = ∫ s in a..b, s⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hspos : 0 < s := by
        rw [Set.uIcc_of_le hab] at hs
        exact lt_of_lt_of_le ha hs.1
      exact integral_laplaceKernel hspos
    _ = Real.log (b / a) :=
      integral_inv_of_pos ha hb

theorem frullaniKernel_integrable {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (frullaniKernel a b) (Ioi 0) := by
  have hprod := (laplaceParameter_integrable ha hab).integral_prod_right
  apply hprod.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change (∫ s in Set.uIoc a b, Real.exp (-s * x)) =
    frullaniKernel a b x
  rw [Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_laplaceKernel (ne_of_gt hx) a b

def wallisPairKernel (n : ℕ) (x : ℝ) : ℝ :=
  frullaniKernel (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2) x -
    frullaniKernel (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 3) x

theorem wallisPairKernel_eq (n : ℕ) (x : ℝ) :
    wallisPairKernel n x =
      Real.exp (-(2 * (n : ℝ) + 1) * x) *
        (1 - Real.exp (-x)) ^ 2 / x := by
  have htwo :
      Real.exp (-(2 * (n : ℝ) + 2) * x) =
        Real.exp (-(2 * (n : ℝ) + 1) * x) * Real.exp (-x) := by
    rw [show -(2 * (n : ℝ) + 2) * x =
      -(2 * (n : ℝ) + 1) * x + -x by ring, Real.exp_add]
  have hthree :
      Real.exp (-(2 * (n : ℝ) + 3) * x) =
        Real.exp (-(2 * (n : ℝ) + 1) * x) *
          Real.exp (-x) ^ 2 := by
    rw [show -(2 * (n : ℝ) + 3) * x =
      (-(2 * (n : ℝ) + 1) * x + -x) + -x by ring,
      Real.exp_add, Real.exp_add]
    ring
  unfold wallisPairKernel frullaniKernel
  rw [htwo, hthree]
  ring

theorem wallisPairKernel_integrable (n : ℕ) :
    IntegrableOn (wallisPairKernel n) (Ioi 0) := by
  unfold wallisPairKernel
  apply Integrable.sub
  · exact frullaniKernel_integrable (by positivity) (by linarith)
  · exact frullaniKernel_integrable (by positivity) (by linarith)

def wallisPairFactor (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) *
    ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3))

theorem integral_wallisPairKernel (n : ℕ) :
    (∫ x : ℝ in Ioi 0, wallisPairKernel n x) =
      Real.log (wallisPairFactor n) := by
  unfold wallisPairKernel
  rw [integral_sub
    (frullaniKernel_integrable (by positivity) (by linarith))
    (frullaniKernel_integrable (by positivity) (by linarith)),
    integral_frullaniKernel (by positivity) (by linarith),
    integral_frullaniKernel (by positivity) (by linarith)]
  unfold wallisPairFactor
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  ring

theorem wallisPairFactor_pos (n : ℕ) : 0 < wallisPairFactor n := by
  unfold wallisPairFactor
  positivity

theorem wallisProduct_succ (n : ℕ) :
    wallisProduct (n + 1) =
      wallisProduct n * wallisPairFactor n := by
  simpa [wallisProduct, wallisPairFactor] using! Real.Wallis.W_succ n

def wallisPartialKernel (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, wallisPairKernel k x

theorem wallisPartialKernel_integrable (n : ℕ) :
    IntegrableOn (wallisPartialKernel n) (Ioi 0) := by
  unfold wallisPartialKernel
  exact integrable_finsetSum _ fun k _ => wallisPairKernel_integrable k

theorem integral_wallisPartialKernel (n : ℕ) :
    (∫ x : ℝ in Ioi 0, wallisPartialKernel n x) =
      Real.log (wallisProduct n) := by
  induction n with
  | zero =>
      simp [wallisPartialKernel, wallisProduct, Real.Wallis.W]
  | succ n ih =>
      have hpartial :
          (fun x : ℝ => wallisPartialKernel (n + 1) x) =
            fun x : ℝ =>
              wallisPartialKernel n x + wallisPairKernel n x := by
        funext x
        simp [wallisPartialKernel, Finset.sum_range_succ]
      rw [hpartial, integral_add (wallisPartialKernel_integrable n)
        (wallisPairKernel_integrable n), ih,
        integral_wallisPairKernel, wallisProduct_succ,
        Real.log_mul (wallisProduct_pos n).ne'
          (wallisPairFactor_pos n).ne']

def wallisLaplaceKernel (x : ℝ) : ℝ :=
  Real.exp (-x) * (1 - Real.exp (-x)) /
    (x * (1 + Real.exp (-x)))

theorem wallisPartialKernel_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    wallisPartialKernel n x =
      wallisLaplaceKernel x *
        (1 - Real.exp (-(2 * (n : ℝ)) * x)) := by
  induction n with
  | zero => simp [wallisPartialKernel]
  | succ n ih =>
      rw [show wallisPartialKernel (n + 1) x =
          wallisPartialKernel n x + wallisPairKernel n x by
        simp [wallisPartialKernel, Finset.sum_range_succ],
        ih, wallisPairKernel_eq]
      have htwo :
          Real.exp (-(2 * ((n + 1 : ℕ) : ℝ)) * x) =
            Real.exp (-(2 * (n : ℝ)) * x) *
              Real.exp (-x) ^ 2 := by
        push_cast
        rw [show -(2 * ((n : ℝ) + 1)) * x =
          (-(2 * (n : ℝ)) * x + -x) + -x by ring,
          Real.exp_add, Real.exp_add]
        ring
      have hone :
          Real.exp (-(2 * (n : ℝ) + 1) * x) =
            Real.exp (-(2 * (n : ℝ)) * x) *
              Real.exp (-x) := by
        rw [show -(2 * (n : ℝ) + 1) * x =
          -(2 * (n : ℝ)) * x + -x by ring, Real.exp_add]
      rw [htwo, hone]
      unfold wallisLaplaceKernel
      have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
      field_simp [hx, hden]
      ring

theorem wallisLaplaceKernel_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ wallisLaplaceKernel x := by
  unfold wallisLaplaceKernel
  have hq : Real.exp (-x) ≤ 1 :=
    (Real.exp_le_one_iff).2 (neg_nonpos.mpr hx.le)
  exact div_nonneg
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hq))
    (mul_nonneg hx.le (by positivity))

theorem wallisLaplaceKernel_abs_le {x : ℝ} (hx : 0 < x) :
    |wallisLaplaceKernel x| ≤ Real.exp (-x) := by
  rw [abs_of_nonneg (wallisLaplaceKernel_nonneg hx)]
  unfold wallisLaplaceKernel
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have hsub : 1 - Real.exp (-x) ≤ x := by
    linarith [Real.add_one_le_exp (-x)]
  have hden : 0 < x * (1 + Real.exp (-x)) := by positivity
  apply (div_le_iff₀ hden).2
  have hmul : 0 ≤ x * Real.exp (-x) :=
    mul_nonneg hx.le hq.le
  nlinarith

theorem wallisLaplaceKernel_integrable :
    IntegrableOn wallisLaplaceKernel (Ioi 0) := by
  have hbound :
      IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by
    simpa using! laplaceKernel_integrable (a := (1 : ℝ)) zero_lt_one
  refine hbound.mono' ?_ ?_
  · unfold wallisLaplaceKernel
    exact (by fun_prop : Measurable
      (fun x : ℝ => Real.exp (-x) * (1 - Real.exp (-x)) /
        (x * (1 + Real.exp (-x))))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa only [Real.norm_eq_abs] using! wallisLaplaceKernel_abs_le hx

theorem wallisPartialKernel_abs_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |wallisPartialKernel n x| ≤ wallisLaplaceKernel x := by
  rw [wallisPartialKernel_eq n hx.ne']
  have hexp : Real.exp (-(2 * (n : ℝ)) * x) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hfactor : 0 ≤ 1 - Real.exp (-(2 * (n : ℝ)) * x) :=
    sub_nonneg.mpr hexp
  have hfactor_le : 1 - Real.exp (-(2 * (n : ℝ)) * x) ≤ 1 := by
    linarith [Real.exp_pos (-(2 * (n : ℝ)) * x)]
  rw [abs_of_nonneg
    (mul_nonneg (wallisLaplaceKernel_nonneg hx) hfactor)]
  exact mul_le_of_le_one_right (wallisLaplaceKernel_nonneg hx) hfactor_le

theorem tendsto_wallisPartialKernel {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => wallisPartialKernel n x)
      atTop (nhds (wallisLaplaceKernel x)) := by
  have hlinear :
      Tendsto (fun n : ℕ => (2 * x) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hexp :
      Tendsto (fun n : ℕ =>
        Real.exp (-(2 * (n : ℝ)) * x)) atTop (nhds 0) := by
    convert! Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear using 1
    funext n
    congr 1
    ring
  have hfactor :
      Tendsto (fun n : ℕ =>
        1 - Real.exp (-(2 * (n : ℝ)) * x)) atTop (nhds 1) := by
    simpa using! tendsto_const_nhds.sub hexp
  have hproduct :=
    (tendsto_const_nhds (x := wallisLaplaceKernel x)).mul hfactor
  simpa only [mul_one, wallisPartialKernel_eq _ hx.ne'] using! hproduct

theorem tendsto_integral_wallisPartialKernel :
    Tendsto
      (fun n : ℕ => ∫ x : ℝ in Ioi 0, wallisPartialKernel n x)
      atTop (nhds (∫ x : ℝ in Ioi 0, wallisLaplaceKernel x)) := by
  apply tendsto_integral_of_dominated_convergence
    wallisLaplaceKernel
    (fun n => (wallisPartialKernel_integrable n).aestronglyMeasurable)
    wallisLaplaceKernel_integrable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_eq_abs] using!
      wallisPartialKernel_abs_le n hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact tendsto_wallisPartialKernel hx

theorem integral_wallisLaplaceKernel :
    (∫ x : ℝ in Ioi 0, wallisLaplaceKernel x) =
      Real.log (Real.pi / 2) := by
  have hproduct :
      Tendsto
        (fun n : ℕ => ∫ x : ℝ in Ioi 0, wallisPartialKernel n x)
        atTop (nhds (Real.log (Real.pi / 2))) := by
    simpa only [integral_wallisPartialKernel] using!
      tendsto_log_wallisProduct
  exact tendsto_nhds_unique tendsto_integral_wallisPartialKernel
    hproduct

end

noncomputable section

open Filter MeasureTheory
open scoped Topology

theorem tendsto_cubic_gaussian_atTop :
    Tendsto (fun x : ℝ => (x ^ 3 + 1) * Real.exp (-(x ^ 2) / 8))
      atTop (nhds 0) := by
  have hpoly :
      Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-(1 / 8 : ℝ) * x))
        atTop (nhds 0) := by
    simpa [Real.rpow_natCast] using!
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (3 : ℝ) (1 / 8 : ℝ) (by norm_num))
  have hone :
      Tendsto (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * x))
        atTop (nhds 0) := by
    simpa using!
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (0 : ℝ) (1 / 8 : ℝ) (by norm_num))
  have hlinear :
      Tendsto
        (fun x : ℝ => (x ^ 3 + 1) * Real.exp (-(1 / 8 : ℝ) * x))
        atTop (nhds 0) := by
    convert! hpoly.add hone using 1
    · ext x
      ring
    · norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hlinear ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpoly : 0 ≤ x ^ 3 + 1 := by positivity
    apply mul_le_mul_of_nonneg_left _ hxpoly
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ x)
      (by linarith : 0 ≤ x - 1)]

def shellRadiusMajorant (ε : ℝ) : ℝ :=
  (shellLocation ε + 1) * shellWeight ε *
    Real.exp ((ε / 4) * (shellLocation ε + 1))

theorem shellRadiusMajorant_inv {x : ℝ} (hx : x ≠ 0) :
    shellRadiusMajorant x⁻¹ =
      ((x ^ 3 + 1) * Real.exp (-(x ^ 2) / 8)) *
        Real.exp (x⁻¹ / 4) := by
  unfold shellRadiusMajorant shellWeight shellLocation
  simp only [inv_inv]
  simp only [mul_assoc]
  congr 1
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem tendsto_shellRadiusMajorant :
    Tendsto shellRadiusMajorant (𝓝[>] (0 : ℝ)) (nhds 0) := by
  apply tendsto_nhdsGT_zero_of_comp_inv_tendsto_atTop
  have hsmall :
      Tendsto (fun x : ℝ => x⁻¹ / 4) atTop (nhds 0) := by
    convert! tendsto_inv_atTop_zero.div_const (4 : ℝ) using 1; norm_num
  have hexp :
      Tendsto (fun x : ℝ => Real.exp (x⁻¹ / 4)) atTop (nhds 1) := by
    simpa using! hsmall.rexp
  have hproduct := tendsto_cubic_gaussian_atTop.mul hexp
  have hzero :
      Tendsto
        (fun x : ℝ =>
          ((x ^ 3 + 1) * Real.exp (-(x ^ 2) / 8)) *
            Real.exp (x⁻¹ / 4))
        atTop (nhds 0) := by
    simpa using! hproduct
  refine hzero.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  exact (shellRadiusMajorant_inv hx).symm

theorem tendsto_positiveShellRadiusContribution :
    Tendsto positiveShellRadiusContribution
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ)))
    tendsto_shellRadiusMajorant ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (positiveShellRadiusContribution_bounds hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (positiveShellRadiusContribution_bounds hε).2

theorem sinh_le_mul_cosh {a : ℝ} (ha : 0 ≤ a) :
    Real.sinh a ≤ a * Real.cosh a := by
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv (x : ℝ) :
      HasDerivAt f (x * Real.sinh x) x := by
    try dsimp [f]
    convert! ((hasDerivAt_id x).mul
      (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x) using 1;
      simp [id]
  have hdiff : Differentiable ℝ f :=
    fun x => (hderiv x).differentiableAt
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
  have h := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show a ∈ Set.Ici 0 from ha) ha
  try dsimp [f] at h
  norm_num at h
  linarith

def shortShellRadiusIntegrand (ε a : ℝ) : ℝ :=
  shortShellDensity ε a * a * Real.sinh ((1 + ε / 4) * a)

def wallisRadiusIntegrand (a : ℝ) : ℝ :=
  -(Real.exp (-2 * a) * Real.tanh a / (2 * a))

theorem tendsto_shortShellRadiusIntegrand {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => shortShellRadiusIntegrand ε a)
      (𝓝[>] (0 : ℝ)) (nhds (wallisRadiusIntegrand a)) := by
  have hc : Continuous (fun ε : ℝ => shortShellRadiusIntegrand ε a) := by
    unfold shortShellRadiusIntegrand shortShellDensity shortMargin
    fun_prop
  have ht :
      Tendsto (fun ε : ℝ => shortShellRadiusIntegrand ε a)
        (𝓝[>] (0 : ℝ)) (nhds (shortShellRadiusIntegrand 0 a)) :=
    (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hvalue : shortShellRadiusIntegrand 0 a =
      wallisRadiusIntegrand a := by
    unfold shortShellRadiusIntegrand shortShellDensity shortMargin
      wallisRadiusIntegrand
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [ha.ne', (Real.cosh_pos a).ne']
    ring_nf
  simpa [hvalue] using! ht

theorem shortMargin_abs_le_exp {ε a : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) :
    |shortMargin ε a| ≤ 11 * Real.exp a := by
  have hterm : 0 ≤ 10 * ε * (1 + a) := by positivity
  calc
    |shortMargin ε a| = |1 - 10 * ε * (1 + a)| := rfl
    _ ≤ |(1 : ℝ)| + |10 * ε * (1 + a)| := abs_sub _ _
    _ = 1 + 10 * ε * (1 + a) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1),
        abs_of_nonneg hterm]
    _ ≤ 11 * (1 + a) := by
      nlinarith [mul_le_mul_of_nonneg_right hε1
        (show 0 ≤ 1 + a by linarith)]
    _ ≤ 11 * Real.exp a := by
      gcongr
      nlinarith [Real.add_one_le_exp a]

theorem shortShellHyperbolicRatio_le {ε a : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) :
    Real.sinh ((1 + ε / 4) * a) / Real.cosh a ≤
      (5 / 4 : ℝ) * a * Real.exp (a / 4) := by
  have hδ : 0 ≤ ε / 4 := by positivity
  have harg : 0 ≤ (1 + ε / 4) * a := by positivity
  calc
    Real.sinh ((1 + ε / 4) * a) / Real.cosh a
        ≤ ((1 + ε / 4) * a) *
          (Real.cosh ((1 + ε / 4) * a) / Real.cosh a) := by
          rw [← mul_div_assoc]
          exact (div_le_div_iff_of_pos_right (Real.cosh_pos a)).2
            (sinh_le_mul_cosh harg)
    _ ≤ ((5 / 4 : ℝ) * a) * Real.exp ((ε / 4) * a) := by
          gcongr
          · nlinarith
          · exact cosh_ratio_upper ha hδ
    _ ≤ ((5 / 4 : ℝ) * a) * Real.exp (a / 4) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_right hε1 ha]

theorem shortShellRadiusIntegrand_eq_ratio {ε a : ℝ} (ha : a ≠ 0) :
    shortShellRadiusIntegrand ε a =
      -(shortMargin ε a * Real.exp (-2 * a) *
        (Real.sinh ((1 + ε / 4) * a) / Real.cosh a) /
          (2 * a)) := by
  unfold shortShellRadiusIntegrand shortShellDensity
  field_simp [ha, (Real.cosh_pos a).ne']

theorem shortShellRadiusIntegrand_abs_le {ε a : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 0 < a) :
    |shortShellRadiusIntegrand ε a| ≤
      7 * Real.exp (-(3 / 4 : ℝ) * a) := by
  have harg : 0 ≤ (1 + ε / 4) * a := by positivity
  have hratio0 :
      0 ≤ Real.sinh ((1 + ε / 4) * a) / Real.cosh a :=
    div_nonneg (Real.sinh_nonneg_iff.mpr harg)
      (Real.cosh_pos a).le
  rw [shortShellRadiusIntegrand_eq_ratio ha.ne', abs_neg,
    abs_div, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos (-2 * a)), abs_of_nonneg hratio0,
    abs_of_pos (by positivity : 0 < (2 : ℝ) * a)]
  calc
    |shortMargin ε a| * Real.exp (-2 * a) *
        (Real.sinh ((1 + ε / 4) * a) / Real.cosh a) / (2 * a)
      ≤ (11 * Real.exp a) * Real.exp (-2 * a) *
          ((5 / 4 : ℝ) * a * Real.exp (a / 4)) / (2 * a) := by
            gcongr
            · exact shortMargin_abs_le_exp hε0 hε1 ha.le
            · exact shortShellHyperbolicRatio_le hε0 hε1 ha.le
    _ = (55 / 8 : ℝ) * Real.exp (-(3 / 4 : ℝ) * a) := by
          rw [show -(3 / 4 : ℝ) * a =
            (a + -2 * a) + a / 4 by ring,
            Real.exp_add, Real.exp_add]
          field_simp [ha.ne']
          ring
    _ ≤ 7 * Real.exp (-(3 / 4 : ℝ) * a) :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (Real.exp_pos _).le

def shortShellRadiusMajorant (a : ℝ) : ℝ :=
  7 * Real.exp (-(3 / 4 : ℝ) * a)

theorem shortShellRadiusMajorant_integrable :
    IntegrableOn shortShellRadiusMajorant (Set.Ioi (0 : ℝ)) := by
  change Integrable
    (fun a : ℝ => 7 * Real.exp (-(3 / 4 : ℝ) * a))
    (volume.restrict (Set.Ioi (0 : ℝ)))
  simpa only [neg_div] using!
    (integrableOn_exp_mul_Ioi (a := (-3 / 4 : ℝ))
      (by norm_num) 0).const_mul 7

theorem shortShellRadiusIntegrand_measurable (ε : ℝ) :
    Measurable (shortShellRadiusIntegrand ε) := by
  have hn : Measurable (fun a : ℝ =>
      shortMargin ε a * Real.exp (-2 * a)) := by
    unfold shortMargin
    fun_prop
  have hd : Measurable (fun a : ℝ =>
      2 * a ^ 2 * Real.cosh a) := by
    fun_prop
  have hs : Measurable (fun a : ℝ =>
      Real.sinh ((1 + ε / 4) * a)) := by
    fun_prop
  exact ((hn.div hd).neg.mul measurable_id).mul hs

theorem tendsto_shortCutoff :
    Tendsto shortCutoff (𝓝[>] (0 : ℝ)) (nhds 0) := by
  have ht : Tendsto (fun ε : ℝ => ε)
      (𝓝[>] (0 : ℝ)) (nhds 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [shortCutoff] using! ht.pow 3

theorem tendsto_shortEndpoint :
    Tendsto shortEndpoint (𝓝[>] (0 : ℝ)) atTop := by
  have ht : Tendsto (fun ε : ℝ => Real.log ε⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  change Tendsto (fun ε : ℝ => 10 * Real.log (1 / ε))
    (𝓝[>] (0 : ℝ)) atTop
  simpa only [one_div] using!
    ht.const_mul_atTop (by norm_num : (0 : ℝ) < 10)

def shortShellRadiusContribution (ε : ℝ) : ℝ :=
  ∫ a in shortCutoff ε..shortEndpoint ε,
    shortShellRadiusIntegrand ε a

def supportedShortShellRadiusIntegrand (ε a : ℝ) : ℝ :=
  (Set.Ioc (shortCutoff ε) (shortEndpoint ε)).indicator
    (shortShellRadiusIntegrand ε) a

theorem supportedShortShellRadiusIntegrand_measurable (ε : ℝ) :
    Measurable (supportedShortShellRadiusIntegrand ε) := by
  exact (shortShellRadiusIntegrand_measurable ε).indicator
    measurableSet_Ioc

theorem tendsto_supportedShortShellRadiusIntegrand {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => supportedShortShellRadiusIntegrand ε a)
      (𝓝[>] (0 : ℝ)) (nhds (wallisRadiusIntegrand a)) := by
  refine (tendsto_shortShellRadiusIntegrand ha).congr' ?_
  filter_upwards
    [tendsto_shortCutoff.eventually (Iio_mem_nhds ha),
      tendsto_shortEndpoint.eventually_ge_atTop a]
    with ε hlower hupper
  have hmem : a ∈ Set.Ioc (shortCutoff ε) (shortEndpoint ε) :=
    ⟨hlower, hupper⟩
  simp [supportedShortShellRadiusIntegrand, Set.indicator_of_mem hmem]

theorem tendsto_supportedShortShellRadiusIntegral :
    Tendsto
      (fun ε : ℝ => ∫ a in Set.Ioi (0 : ℝ),
        supportedShortShellRadiusIntegrand ε a)
      (𝓝[>] (0 : ℝ))
      (nhds (∫ a in Set.Ioi (0 : ℝ), wallisRadiusIntegrand a)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    shortShellRadiusMajorant
  · exact Eventually.of_forall fun ε =>
      (supportedShortShellRadiusIntegrand_measurable ε).aestronglyMeasurable
  · filter_upwards
      [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with ε hε hsmall
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    by_cases hmem : a ∈ Set.Ioc (shortCutoff ε) (shortEndpoint ε)
    · rw [show supportedShortShellRadiusIntegrand ε a =
        shortShellRadiusIntegrand ε a by
          exact Set.indicator_of_mem hmem (shortShellRadiusIntegrand ε)]
      rw [Real.norm_eq_abs]
      exact shortShellRadiusIntegrand_abs_le hε.le hsmall.le ha
    · rw [show supportedShortShellRadiusIntegrand ε a = 0 by
        exact Set.indicator_of_notMem hmem (shortShellRadiusIntegrand ε),
        norm_zero]
      unfold shortShellRadiusMajorant
      positivity
  · exact shortShellRadiusMajorant_integrable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact tendsto_supportedShortShellRadiusIntegrand ha

theorem shortShellRadiusContribution_eq_supported {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    shortShellRadiusContribution ε =
      ∫ a in Set.Ioi (0 : ℝ),
        supportedShortShellRadiusIntegrand ε a := by
  have hcutoff : 0 ≤ shortCutoff ε := by
    unfold shortCutoff
    positivity
  have hsubset :
      Set.Ioc (shortCutoff ε) (shortEndpoint ε) ⊆
        Set.Ioi (0 : ℝ) := by
    intro a ha
    exact lt_of_le_of_lt hcutoff ha.1
  unfold shortShellRadiusContribution supportedShortShellRadiusIntegrand
  rw [intervalIntegral.integral_of_le horder,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hsubset]

theorem tendsto_shortShellRadiusContribution :
    Tendsto shortShellRadiusContribution
      (𝓝[>] (0 : ℝ))
      (nhds (∫ a in Set.Ioi (0 : ℝ), wallisRadiusIntegrand a)) := by
  refine tendsto_supportedShortShellRadiusIntegral.congr' ?_
  filter_upwards
    [self_mem_nhdsWithin,
      tendsto_shortCutoff.eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      tendsto_shortEndpoint.eventually_ge_atTop (1 : ℝ)]
    with ε hε hcutoff hendpoint
  have horder : shortCutoff ε ≤ shortEndpoint ε :=
    hcutoff.le.trans hendpoint
  exact (shortShellRadiusContribution_eq_supported hε horder).symm

theorem wallisRadiusIntegrand_eq_laplace (a : ℝ) :
    wallisRadiusIntegrand a = -wallisLaplaceKernel (2 * a) := by
  by_cases ha : a = 0
  · simp [wallisRadiusIntegrand, wallisLaplaceKernel, ha]
  · have hexp :
        Real.exp (-2 * a) = Real.exp (-a) / Real.exp a := by
        rw [← Real.exp_sub]
        congr 1
        ring
    have hplus : Real.exp a + Real.exp (-a) ≠ 0 := by
      positivity
    have hratio : 1 + Real.exp (-a) / Real.exp a ≠ 0 := by
      positivity
    unfold wallisRadiusIntegrand wallisLaplaceKernel
    rw [Real.tanh_eq a]
    simp only [show -(2 * a) = -2 * a by ring]
    rw [hexp]
    field_simp [ha, (Real.exp_pos a).ne', hplus, hratio]

theorem integral_wallisRadiusIntegrand :
    (∫ a in Set.Ioi (0 : ℝ), wallisRadiusIntegrand a) =
      -(1 / 2 : ℝ) * Real.log (Real.pi / 2) := by
  have hscale :
      (∫ a in Set.Ioi (0 : ℝ), wallisLaplaceKernel (2 * a)) =
        (2 : ℝ)⁻¹ * Real.log (Real.pi / 2) := by
    simpa [smul_eq_mul, integral_wallisLaplaceKernel] using!
      (integral_comp_mul_left_Ioi wallisLaplaceKernel 0
        (by norm_num : (0 : ℝ) < 2))
  calc
    (∫ a in Set.Ioi (0 : ℝ), wallisRadiusIntegrand a) =
        ∫ a in Set.Ioi (0 : ℝ), -wallisLaplaceKernel (2 * a) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro a _
          exact wallisRadiusIntegrand_eq_laplace a
    _ = -(∫ a in Set.Ioi (0 : ℝ), wallisLaplaceKernel (2 * a)) := by
          rw [integral_neg]
    _ = -(1 / 2 : ℝ) * Real.log (Real.pi / 2) := by
          rw [hscale]
          ring

def limitingSaddleRadius (ε : ℝ) : ℝ :=
  Real.sqrt ((2 + ε / 4) / (4 * Real.pi)) *
    Real.exp (shortShellRadiusContribution ε +
      positiveShellRadiusContribution ε)

theorem tendsto_limitingSaddleRadius_wallisIntegral :
    Tendsto limitingSaddleRadius (𝓝[>] (0 : ℝ))
      (nhds (Real.sqrt (1 / (2 * Real.pi)) *
        Real.exp (∫ a in Set.Ioi (0 : ℝ), wallisRadiusIntegrand a))) := by
  have hε : Tendsto (fun ε : ℝ => ε)
      (𝓝[>] (0 : ℝ)) (nhds 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hnum : Tendsto (fun ε : ℝ => 2 + ε / 4)
      (𝓝[>] (0 : ℝ)) (nhds (2 : ℝ)) := by
    simpa using! (tendsto_const_nhds (x := (2 : ℝ))).add
      (hε.div_const 4)
  have hratio : Tendsto
      (fun ε : ℝ => (2 + ε / 4) / (4 * Real.pi))
      (𝓝[>] (0 : ℝ)) (nhds (1 / (2 * Real.pi))) := by
    have hvalue : (2 : ℝ) / (4 * Real.pi) =
        1 / (2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
      norm_num
    simpa only [hvalue] using! hnum.div_const (4 * Real.pi)
  have hfactor : Tendsto
      (fun ε : ℝ => Real.sqrt ((2 + ε / 4) / (4 * Real.pi)))
      (𝓝[>] (0 : ℝ)) (nhds (Real.sqrt (1 / (2 * Real.pi)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  have hshell : Tendsto
      (fun ε : ℝ => shortShellRadiusContribution ε +
        positiveShellRadiusContribution ε)
      (𝓝[>] (0 : ℝ))
      (nhds (∫ a in Set.Ioi (0 : ℝ), wallisRadiusIntegrand a)) := by
    simpa using! tendsto_shortShellRadiusContribution.add
      tendsto_positiveShellRadiusContribution
  exact hfactor.mul hshell.rexp

theorem saddleRadius_wallis_constant :
    Real.sqrt (1 / (2 * Real.pi)) *
      Real.exp (-(1 / 2 : ℝ) * Real.log (Real.pi / 2)) =
        criticalRadius := by
  have hhalfpi : 0 < Real.pi / 2 := by positivity
  have hexpsq :
      (Real.exp (-(1 / 2 : ℝ) * Real.log (Real.pi / 2))) ^ 2 =
        (Real.pi / 2)⁻¹ := by
    calc
      (Real.exp (-(1 / 2 : ℝ) * Real.log (Real.pi / 2))) ^ 2 =
          Real.exp
            (-(1 / 2 : ℝ) * Real.log (Real.pi / 2) +
              -(1 / 2 : ℝ) * Real.log (Real.pi / 2)) := by
            rw [Real.exp_add]
            ring
      _ = Real.exp (-Real.log (Real.pi / 2)) := by
            congr 1
            ring
      _ = (Real.pi / 2)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hhalfpi]
  have hsquare :
      (Real.sqrt (1 / (2 * Real.pi)) *
        Real.exp (-(1 / 2 : ℝ) * Real.log (Real.pi / 2))) ^ 2 =
          (Real.pi⁻¹) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hexpsq]
    field_simp [Real.pi_ne_zero]
  have hleft : 0 ≤
      Real.sqrt (1 / (2 * Real.pi)) *
        Real.exp (-(1 / 2 : ℝ) * Real.log (Real.pi / 2)) := by
    positivity
  have hright : 0 ≤ Real.pi⁻¹ := (inv_pos.mpr Real.pi_pos).le
  unfold criticalRadius
  nlinarith

theorem tendsto_limitingSaddleRadius :
    Tendsto limitingSaddleRadius (𝓝[>] (0 : ℝ))
      (nhds criticalRadius) := by
  have h := tendsto_limitingSaddleRadius_wallisIntegral
  rw [integral_wallisRadiusIntegrand] at h
  simpa only [saddleRadius_wallis_constant] using! h

end

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology ENNReal

def radialL1Mass {d : ℕ} (g : TestFunction d) : ℝ :=
  ∫ x : Euclidean d, ‖g x‖

theorem radialL1Mass_pos {d : ℕ} (g : TestFunction d)
    (hg : g ≠ 0) : 0 < radialL1Mass g := by
  obtain ⟨x, hx⟩ : ∃ x : Euclidean d, g x ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext x
    simpa using! h x
  unfold radialL1Mass
  exact integral_pos_of_integrable_nonneg_nonzero
    g.continuous.norm g.integrable.norm (fun _ => norm_nonneg _)
    (norm_ne_zero_iff.mpr hx)

theorem integral_scaled_exp_change_Ioi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (f : ℝ → E) :
    (∫ r : ℝ in Ioi 0, f r) =
      ∫ v : ℝ, (R * Real.exp v) • f (R * Real.exp v) := by
  let F : ℝ → ℝ := fun v => R * Real.exp v
  have himage : F '' (Set.univ : Set ℝ) = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨v, _, rfl⟩
      exact mul_pos hR (Real.exp_pos v)
    · intro hr
      refine ⟨Real.log (r / R), Set.mem_univ _, ?_⟩
      try dsimp [F]
      rw [Real.exp_log (div_pos hr hR)]
      field_simp
  have hderiv :
      ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt F (R * Real.exp x) Set.univ x := by
    intro x _
    exact ((Real.hasDerivAt_exp x).const_mul R).hasDerivWithinAt
  have hinj : Set.InjOn F (Set.univ : Set ℝ) := by
    intro x _ y _ hxy
    exact Real.exp_injective (mul_left_cancel₀ hR.ne' hxy)
  have h :=
    integral_image_eq_integral_abs_deriv_smul
      (f := F) (f' := fun x => R * Real.exp x)
      MeasurableSet.univ hderiv hinj f
  simpa [himage, F, abs_of_pos (mul_pos hR (Real.exp_pos _))] using! h

theorem integrable_scaled_exp_change_Ioi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (f : ℝ → E) :
    IntegrableOn f (Ioi 0) ↔
      Integrable (fun v : ℝ =>
        (R * Real.exp v) • f (R * Real.exp v)) := by
  let F : ℝ → ℝ := fun v => R * Real.exp v
  have himage : F '' (Set.univ : Set ℝ) = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨v, _, rfl⟩
      exact mul_pos hR (Real.exp_pos v)
    · intro hr
      refine ⟨Real.log (r / R), Set.mem_univ _, ?_⟩
      try dsimp [F]
      rw [Real.exp_log (div_pos hr hR)]
      field_simp
  have hderiv :
      ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt F (R * Real.exp x) Set.univ x := by
    intro x _
    exact ((Real.hasDerivAt_exp x).const_mul R).hasDerivWithinAt
  have hinj : Set.InjOn F (Set.univ : Set ℝ) := by
    intro x _ y _ hxy
    exact Real.exp_injective (mul_left_cancel₀ hR.ne' hxy)
  simpa [himage, F, abs_of_pos (mul_pos hR (Real.exp_pos _))] using!
      (integrableOn_image_iff_integrableOn_abs_deriv_smul
        (f := F) (f' := fun x => R * Real.exp x)
        MeasurableSet.univ hderiv hinj f)

theorem radialL1Mass_eq {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hg : IsRadial g) :
    radialL1Mass g =
      radialSurfaceArea d *
        ∫ r : ℝ in Ioi 0,
          r ^ (d - 1) * ‖radialProfile hd g r‖ := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  unfold radialL1Mass
  calc
    (∫ x : Euclidean d, ‖g x‖) =
        ∫ x : Euclidean d, ‖radialProfile hd g ‖x‖‖ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [radialProfile_norm hd g hg x]
    _ = radialSurfaceArea d *
        ∫ r : ℝ in Ioi 0,
          r ^ (d - 1) * ‖radialProfile hd g r‖ := by
      simpa [radialSurfaceArea, volume_real_unitBall hd,
        nsmul_eq_mul, finrank_euclideanSpace_fin, mul_assoc,
        smul_eq_mul] using!
        (integral_fun_norm_addHaar
          (volume : Measure (Euclidean d))
          (fun r : ℝ => ‖radialProfile hd g r‖))

def normalizedRadialLogProfile {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (R v : ℝ) : ℝ :=
  radialSurfaceArea d / radialL1Mass g *
    (R * Real.exp v) ^ d *
    (radialProfile hd g (R * Real.exp v)).re

theorem norm_radialProfile_eq_abs_re {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hg : IsRealValued g) (r : ℝ) :
    ‖radialProfile hd g r‖ =
      |(radialProfile hd g r).re| := by
  have hvalue :
      radialProfile hd g r =
        ((radialProfile hd g r).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using! radialProfile_real hd g hg r
  calc
    ‖radialProfile hd g r‖ =
        ‖((radialProfile hd g r).re : ℂ)‖ :=
      congrArg Norm.norm hvalue
    _ = |(radialProfile hd g r).re| := by
      simp [Complex.norm_real, Real.norm_eq_abs]

theorem radialProfile_re_weight_integrable {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hg : IsRadial g) :
    IntegrableOn
      (fun r : ℝ => r ^ (d - 1) * (radialProfile hd g r).re)
      (Ioi 0) := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hre :
      Integrable
        (fun x : Euclidean d => (radialProfile hd g ‖x‖).re) := by
    apply g.integrable.re.congr
    filter_upwards [] with x
    change (g x).re = (radialProfile hd g ‖x‖).re
    rw [radialProfile_norm hd g hg x]
  simpa [finrank_euclideanSpace_fin, smul_eq_mul] using!
    (integrable_fun_norm_addHaar
      (volume : Measure (Euclidean d))
      (f := fun r : ℝ => (radialProfile hd g r).re)).mp hre

theorem integral_radialProfile_re {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hg : IsRadial g) :
    (∫ x : Euclidean d, (g x).re) =
      radialSurfaceArea d *
        ∫ r : ℝ in Ioi 0,
          r ^ (d - 1) * (radialProfile hd g r).re := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  calc
    (∫ x : Euclidean d, (g x).re) =
        ∫ x : Euclidean d, (radialProfile hd g ‖x‖).re := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [radialProfile_norm hd g hg x]
    _ = radialSurfaceArea d *
        ∫ r : ℝ in Ioi 0,
          r ^ (d - 1) * (radialProfile hd g r).re := by
      simpa [radialSurfaceArea, volume_real_unitBall hd,
        nsmul_eq_mul, finrank_euclideanSpace_fin, mul_assoc,
        smul_eq_mul] using!
        (integral_fun_norm_addHaar
          (volume : Measure (Euclidean d))
          (fun r : ℝ => (radialProfile hd g r).re))

theorem radialLogRadius_pow {d : ℕ} (hd : 0 < d) (r : ℝ) :
    r ^ d = r * r ^ (d - 1) := by
  have hindex : d - 1 + 1 = d := Nat.sub_add_cancel hd
  conv_lhs => rw [← hindex, pow_succ]
  ring

theorem normalizedRadialLogProfile_eq {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (R v : ℝ) :
    normalizedRadialLogProfile hd g R v =
      (radialSurfaceArea d / radialL1Mass g) *
        ((R * Real.exp v) *
          ((R * Real.exp v) ^ (d - 1) *
            (radialProfile hd g (R * Real.exp v)).re)) := by
  unfold normalizedRadialLogProfile
  rw [radialLogRadius_pow hd]
  ring

theorem normalizedRadialLogProfile_integrable {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hg : IsRadial g)
    {R : ℝ} (hR : 0 < R) :
    Integrable (normalizedRadialLogProfile hd g R) := by
  have hweight := radialProfile_re_weight_integrable hd g hg
  have hexp :=
    (integrable_scaled_exp_change_Ioi hR
      (fun r : ℝ => r ^ (d - 1) *
        (radialProfile hd g r).re)).mp hweight
  have hscaled :=
    hexp.const_mul (radialSurfaceArea d / radialL1Mass g)
  apply hscaled.congr
  filter_upwards [] with v
  simpa [smul_eq_mul] using!
    (normalizedRadialLogProfile_eq hd g R v).symm

theorem integral_normalizedRadialLogProfile {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hg : IsRadial g)
    {R : ℝ} (hR : 0 < R) :
    (∫ v : ℝ, normalizedRadialLogProfile hd g R v) =
      (∫ x : Euclidean d, (g x).re) / radialL1Mass g := by
  calc
    (∫ v : ℝ, normalizedRadialLogProfile hd g R v) =
        ∫ v : ℝ,
          (radialSurfaceArea d / radialL1Mass g) *
            ((R * Real.exp v) *
              ((R * Real.exp v) ^ (d - 1) *
                (radialProfile hd g (R * Real.exp v)).re)) := by
      apply integral_congr_ae
      filter_upwards [] with v
      exact normalizedRadialLogProfile_eq hd g R v
    _ = (radialSurfaceArea d / radialL1Mass g) *
          ∫ v : ℝ,
            (R * Real.exp v) *
              ((R * Real.exp v) ^ (d - 1) *
                (radialProfile hd g (R * Real.exp v)).re) := by
      rw [integral_const_mul]
    _ = (radialSurfaceArea d / radialL1Mass g) *
          ∫ r : ℝ in Ioi 0,
            r ^ (d - 1) * (radialProfile hd g r).re := by
      rw [integral_scaled_exp_change_Ioi hR
        (fun r : ℝ => r ^ (d - 1) *
          (radialProfile hd g r).re)]
      simp [smul_eq_mul]
    _ = (∫ x : Euclidean d, (g x).re) / radialL1Mass g := by
      rw [integral_radialProfile_re hd g hg]
      ring

theorem abs_normalizedRadialLogProfile {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hreal : IsRealValued g)
    (hnonzero : g ≠ 0) {R : ℝ} (hR : 0 < R) (v : ℝ) :
    |normalizedRadialLogProfile hd g R v| =
      (radialSurfaceArea d / radialL1Mass g) *
        ((R * Real.exp v) *
          ((R * Real.exp v) ^ (d - 1) *
            ‖radialProfile hd g (R * Real.exp v)‖)) := by
  have hcoefficient : 0 < radialSurfaceArea d / radialL1Mass g :=
    div_pos (radialSurfaceArea_pos hd) (radialL1Mass_pos g hnonzero)
  have hradius : 0 < R * Real.exp v :=
    mul_pos hR (Real.exp_pos v)
  calc
    |normalizedRadialLogProfile hd g R v| =
        |radialSurfaceArea d / radialL1Mass g| *
          |(R * Real.exp v) ^ d| *
            |(radialProfile hd g (R * Real.exp v)).re| := by
      simp [normalizedRadialLogProfile, abs_mul, mul_assoc]
    _ = (radialSurfaceArea d / radialL1Mass g) *
          ((R * Real.exp v) *
            ((R * Real.exp v) ^ (d - 1) *
              ‖radialProfile hd g (R * Real.exp v)‖)) := by
      rw [abs_of_pos hcoefficient, abs_pow, abs_of_pos hradius,
        ← norm_radialProfile_eq_abs_re hd g hreal,
        radialLogRadius_pow hd]
      ring

theorem integral_abs_normalizedRadialLogProfile {d : ℕ} (hd : 0 < d)
    (g : TestFunction d) (hradial : IsRadial g)
    (hreal : IsRealValued g) (hnonzero : g ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    (∫ v : ℝ, |normalizedRadialLogProfile hd g R v|) = 1 := by
  have hmass : 0 < radialL1Mass g := radialL1Mass_pos g hnonzero
  calc
    (∫ v : ℝ, |normalizedRadialLogProfile hd g R v|) =
        ∫ v : ℝ,
          (radialSurfaceArea d / radialL1Mass g) *
            ((R * Real.exp v) *
              ((R * Real.exp v) ^ (d - 1) *
                ‖radialProfile hd g (R * Real.exp v)‖)) := by
      apply integral_congr_ae
      filter_upwards [] with v
      exact abs_normalizedRadialLogProfile hd g hreal hnonzero hR v
    _ = (radialSurfaceArea d / radialL1Mass g) *
          ∫ v : ℝ,
            (R * Real.exp v) *
              ((R * Real.exp v) ^ (d - 1) *
                ‖radialProfile hd g (R * Real.exp v)‖) := by
      rw [integral_const_mul]
    _ = (radialSurfaceArea d / radialL1Mass g) *
          ∫ r : ℝ in Ioi 0,
            r ^ (d - 1) * ‖radialProfile hd g r‖ := by
      rw [integral_scaled_exp_change_Ioi hR
        (fun r : ℝ => r ^ (d - 1) * ‖radialProfile hd g r‖)]
      simp [smul_eq_mul]
    _ = (radialSurfaceArea d *
          ∫ r : ℝ in Ioi 0,
            r ^ (d - 1) * ‖radialProfile hd g r‖) /
            radialL1Mass g := by
      ring
    _ = 1 := by
      rw [← radialL1Mass_eq hd g hradial]
      exact div_self hmass.ne'

theorem integral_re_eq_zero_of_antiFourier {d : ℕ}
    (g : TestFunction d)
    (hanti : (𝓕 g : TestFunction d) = -g)
    (hzero : g (0 : Euclidean d) = 0) :
    (∫ x : Euclidean d, (g x).re) = 0 := by
  have hfourierzero :
      ((𝓕 g : TestFunction d) (0 : Euclidean d)) = 0 := by
    rw [hanti]
    simpa using! hzero
  have hfourier_integral :
      ((𝓕 g : TestFunction d) (0 : Euclidean d)) =
        ∫ x : Euclidean d, g x := by
    change (𝓕 (g : Euclidean d → ℂ)) 0 = _
    rw [Real.fourier_eq']
    simp
  calc
    (∫ x : Euclidean d, (g x).re) =
        (∫ x : Euclidean d, g x).re :=
      integral_re g.integrable
    _ = ((𝓕 g : TestFunction d) (0 : Euclidean d)).re := by
      rw [hfourier_integral]
    _ = 0 := by
      rw [hfourierzero]
      rfl

theorem integral_normalizedRadialLogProfile_eq_zero_of_antiFourier
    {d : ℕ} (hd : 0 < d) (g : TestFunction d)
    (hradial : IsRadial g)
    (hanti : (𝓕 g : TestFunction d) = -g)
    (hzero : g (0 : Euclidean d) = 0)
    {R : ℝ} (hR : 0 < R) :
    (∫ v : ℝ, normalizedRadialLogProfile hd g R v) = 0 := by
  rw [integral_normalizedRadialLogProfile hd g hradial hR,
    integral_re_eq_zero_of_antiFourier g hanti hzero]
  simp

theorem normalizedRadialLogProfile_nonneg_of_exterior
    {d : ℕ} (hd : 0 < d) (g : TestFunction d)
    (hnonzero : g ≠ 0) {R : ℝ} (hR : 0 < R)
    (houtside : ∀ x : Euclidean d,
      R ≤ ‖x‖ → 0 ≤ (g x).re)
    (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ normalizedRadialLogProfile hd g R v := by
  have hexp : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv
  have hradius : 0 < R * Real.exp v :=
    mul_pos hR (Real.exp_pos v)
  have hpoint :
      R ≤ ‖(R * Real.exp v) • radialUnitDirection hd‖ := by
    rw [norm_smul, norm_radialUnitDirection hd, mul_one,
      Real.norm_eq_abs, abs_of_pos hradius]
    calc
      R = R * 1 := (mul_one R).symm
      _ ≤ R * Real.exp v :=
        mul_le_mul_of_nonneg_left hexp hR.le
  unfold normalizedRadialLogProfile
  refine mul_nonneg (mul_nonneg ?_ (pow_nonneg hradius.le _)) ?_
  · exact (div_pos (radialSurfaceArea_pos hd)
      (radialL1Mass_pos g hnonzero)).le
  · exact houtside _ hpoint

theorem antiFourierWitness_normalizedRadialLogProfile
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (w : AntiFourierWitness d R) :
    let φ := normalizedRadialLogProfile hd w.function R
    Integrable φ ∧
      (∫ v : ℝ, φ v) = 0 ∧
      (∫ v : ℝ, |φ v|) = 1 ∧
      (∀ v : ℝ, 0 ≤ v → 0 ≤ φ v) := by
  try dsimp
  refine ⟨normalizedRadialLogProfile_integrable
      hd w.function w.radial hR, ?_, ?_, ?_⟩
  · exact integral_normalizedRadialLogProfile_eq_zero_of_antiFourier
      hd w.function w.radial w.anti_fourier w.zero_value hR
  · exact integral_abs_normalizedRadialLogProfile hd w.function
      w.radial w.real w.nonzero hR
  · intro v hv
    exact normalizedRadialLogProfile_nonneg_of_exterior
      hd w.function w.nonzero hR w.eventually_nonneg v hv

#print axioms antiFourierWitness_normalizedRadialLogProfile

end


end CohnElkies

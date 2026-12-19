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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 28567–34524.
import OpenCE05

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace
  SchwartzMap Topology

theorem saddleRightHalfPlane_boundary_rectangle
    {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (T : ℝ) :
    (∫ a in A..B,
      F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ a in A..B,
      F ((a : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I *
      (∫ t in -T..T,
        F ((B : ℂ) + (t : ℂ) * Complex.I)) -
    Complex.I *
      (∫ t in -T..T,
        F ((A : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  let z : ℂ :=
    (A : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ :=
    (B : ℂ) + (T : ℂ) * Complex.I
  have hrect :
      DifferentiableOn ℂ F
        (Complex.reProdIm
          [[z.re, w.re]] [[z.im, w.im]]) := by
    apply hF.mono
    intro u hu
    have hre : u.re ∈ [[z.re, w.re]] :=
      (Complex.mem_reProdIm.mp hu).1
    rcases Set.mem_uIcc.mp hre with hleft | hright
    · have hza : z.re = A := by
        simp [z, Complex.mul_re]
      rw [hza] at hleft
      exact hA.trans_le hleft.1
    · have hwb : w.re = B := by
        simp [w, Complex.mul_re]
      rw [hwb] at hright
      exact hB.trans_le hright.1
  have h :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F z w hrect
  simpa [z, w, Complex.mul_re, Complex.mul_im,
    smul_eq_mul] using! h

theorem plusSaddleMellinData_positive_vertical_integral_eq
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r)
    (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B) :
    (∫ t : ℝ,
      saddleMellinInversePower r
          ((B : ℂ) + (t : ℂ) * Complex.I) *
        plusSaddleMellinData ε ℓ
          ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      saddleMellinInversePower r
          ((A : ℂ) + (t : ℂ) * Complex.I) *
        plusSaddleMellinData ε ℓ
          ((A : ℂ) + (t : ℂ) * Complex.I)) := by
  let F : ℂ → ℂ := fun z =>
    saddleMellinInversePower r z *
      plusSaddleMellinData ε ℓ z
  have hhol :
      DifferentiableOn ℂ F {z : ℂ | 0 < z.re} :=
    (saddleMellinInversePower_differentiable
      hr).differentiableOn.mul
        (plusSaddleMellinData_differentiableOn_rightHalfPlane
          hε horder ℓ)
  have hleft :
      Integrable (fun t : ℝ =>
        F ((A : ℂ) + (t : ℂ) * Complex.I)) :=
    plusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder
      (fun n => saddlePositiveContour_ne_pole hA n) hr
  have hright :
      Integrable (fun t : ℝ =>
        F ((B : ℂ) + (t : ℂ) * Complex.I)) :=
    plusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder
      (fun n => saddlePositiveContour_ne_pole hB n) hr
  have hlower :
      Tendsto
        (fun T : ℝ =>
          ∫ a in A..B,
            F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        Filter.atTop (𝓝 0) := by
    simpa only [neg_one_mul,one_mul] using!
      plusSaddleMellinData_weighted_horizontalIntegral_tendsto_zero
        hε hℓ horder hr hAB (-1) (by norm_num)
  have hupper :
      Tendsto
        (fun T : ℝ =>
          ∫ a in A..B,
            F ((a : ℂ) + (T : ℂ) * Complex.I))
        Filter.atTop (𝓝 0) := by
    simpa only [neg_one_mul,one_mul] using!
      plusSaddleMellinData_weighted_horizontalIntegral_tendsto_zero
        hε hℓ horder hr hAB 1 (by norm_num)
  exact saddleInfiniteRectangle_vertical_integral_eq (F := F) (A := A) (B := B)
    hleft hright hlower hupper
    (fun T => saddleRightHalfPlane_boundary_rectangle
      hhol hA hB T)

theorem minusSaddleMellinData_positive_vertical_integral_eq
    {ε ℓ r A B : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r)
    (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B) :
    (∫ t : ℝ,
      saddleMellinInversePower r
          ((B : ℂ) + (t : ℂ) * Complex.I) *
        minusSaddleMellinData ε ℓ
          ((B : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ,
      saddleMellinInversePower r
          ((A : ℂ) + (t : ℂ) * Complex.I) *
        minusSaddleMellinData ε ℓ
          ((A : ℂ) + (t : ℂ) * Complex.I)) := by
  let F : ℂ → ℂ := fun z =>
    saddleMellinInversePower r z *
      minusSaddleMellinData ε ℓ z
  have hhol :
      DifferentiableOn ℂ F {z : ℂ | 0 < z.re} :=
    (saddleMellinInversePower_differentiable
      hr).differentiableOn.mul
        (minusSaddleMellinData_differentiableOn_rightHalfPlane
          hε horder ℓ)
  have hleft :
      Integrable (fun t : ℝ =>
        F ((A : ℂ) + (t : ℂ) * Complex.I)) :=
    minusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder
      (fun n => saddlePositiveContour_ne_pole hA n) hr
  have hright :
      Integrable (fun t : ℝ =>
        F ((B : ℂ) + (t : ℂ) * Complex.I)) :=
    minusSaddleMellinData_shiftedLine_weighted_integrable
      hε hℓ horder
      (fun n => saddlePositiveContour_ne_pole hB n) hr
  have hlower :
      Tendsto
        (fun T : ℝ =>
          ∫ a in A..B,
            F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        Filter.atTop (𝓝 0) := by
    simpa only [neg_one_mul,one_mul] using!
      minusSaddleMellinData_weighted_horizontalIntegral_tendsto_zero
        hε hℓ horder hr hAB (-1) (by norm_num)
  have hupper :
      Tendsto
        (fun T : ℝ =>
          ∫ a in A..B,
            F ((a : ℂ) + (T : ℂ) * Complex.I))
        Filter.atTop (𝓝 0) := by
    simpa only [neg_one_mul,one_mul] using!
      minusSaddleMellinData_weighted_horizontalIntegral_tendsto_zero
        hε hℓ horder hr hAB 1 (by norm_num)
  exact saddleInfiniteRectangle_vertical_integral_eq (F := F) (A := A) (B := B)
    hleft hright hlower hupper
    (fun T => saddleRightHalfPlane_boundary_rectangle
      hhol hA hB T)

theorem plusSaddleProfile_eq_positive_contour
    {ε ℓ r a : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (ha : 0 < a) :
    plusSaddleProfile ε ℓ r =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ,
          saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
            plusSaddleMellinData ε ℓ
              ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [plusSaddleProfile_eq_normalized_vertical_integral hr]
  apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
  rcases le_total ℓ a with hleft | hright
  · exact
      (plusSaddleMellinData_positive_vertical_integral_eq
        hε hℓ horder hr hℓ ha hleft).symm
  · exact
      plusSaddleMellinData_positive_vertical_integral_eq
        hε hℓ horder hr ha hℓ hright

theorem minusSaddleProfile_eq_positive_contour
    {ε ℓ r a : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (ha : 0 < a) :
    minusSaddleProfile ε ℓ r =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ,
          saddleMellinInversePower r
              ((a : ℂ) + (t : ℂ) * Complex.I) *
            minusSaddleMellinData ε ℓ
              ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [minusSaddleProfile_eq_normalized_vertical_integral hr]
  apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
  rcases le_total ℓ a with hleft | hright
  · exact
      (minusSaddleMellinData_positive_vertical_integral_eq
        hε hℓ horder hr hℓ ha hleft).symm
  · exact
      minusSaddleMellinData_positive_vertical_integral_eq
        hε hℓ horder hr ha hℓ hright

def plusSaddlePositiveSquaredContour
    (ε ℓ a u : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    saddlePositiveContourMoment a 0
      (fun t : ℝ =>
        plusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I)) u

def minusSaddlePositiveSquaredContour
    (ε ℓ a u : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    saddlePositiveContourMoment a 0
      (fun t : ℝ =>
        minusSaddleMellinData ε ℓ
          ((a : ℂ) + (t : ℂ) * Complex.I)) u

theorem plusSaddleProfile_eq_positive_squaredContour
    {ε ℓ r a : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (ha : 0 < a) :
    plusSaddleProfile ε ℓ r =
      plusSaddlePositiveSquaredContour ε ℓ a (r ^ 2) := by
  rw [plusSaddleProfile_eq_positive_contour
    hε hℓ horder hr ha]
  unfold plusSaddlePositiveSquaredContour
    saddlePositiveContourMoment
  apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  rw [saddleMellinInversePower_eq_squaredPositiveCpow
    hr ((a : ℂ) + (t : ℂ) * Complex.I)]
  have hq :
      -((a : ℂ) + (t : ℂ) * Complex.I) / 2 =
        saddleContourExponent a t := by
    unfold saddleContourExponent
    ring
  rw [hq]
  simp [saddleContourFallingPolynomial]

theorem minusSaddleProfile_eq_positive_squaredContour
    {ε ℓ r a : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (ha : 0 < a) :
    minusSaddleProfile ε ℓ r =
      minusSaddlePositiveSquaredContour ε ℓ a (r ^ 2) := by
  rw [minusSaddleProfile_eq_positive_contour
    hε hℓ horder hr ha]
  unfold minusSaddlePositiveSquaredContour
    saddlePositiveContourMoment
  apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  rw [saddleMellinInversePower_eq_squaredPositiveCpow
    hr ((a : ℂ) + (t : ℂ) * Complex.I)]
  have hq :
      -((a : ℂ) + (t : ℂ) * Complex.I) / 2 =
        saddleContourExponent a t := by
    unfold saddleContourExponent
    ring
  rw [hq]
  simp [saddleContourFallingPolynomial]

theorem saddlePositiveCpow_hasDerivAt_of_pos
    {z : ℂ} (hz : z ≠ 0)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (saddlePositiveCpow z)
      (z * saddlePositiveCpow (z - 1) u) u := by
  have hevent :
      saddlePositiveCpow z =ᶠ[𝓝 u]
        (fun v : ℝ => (v : ℂ) ^ z) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    change 0 < v at hv
    simp [saddlePositiveCpow, max_eq_left hv.le]
  have hvalue :
      saddlePositiveCpow (z - 1) u =
        (u : ℂ) ^ (z - 1) := by
    simp [saddlePositiveCpow, max_eq_left hu.le]
  rw [hvalue]
  exact
    (hasDerivAt_ofReal_cpow_const hu.ne' hz).congr_of_eventuallyEq
      hevent

theorem saddlePositiveContourPower_frequency_continuous_of_pos
    (a : ℝ) (j : ℕ) {u : ℝ} (hu : 0 < u) :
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
  left
  rw [max_eq_left hu.le]
  exact Complex.ofReal_ne_zero.mpr hu.ne'

theorem saddlePositiveCpow_norm_le_one_of_nonpos
    {z : ℂ} (hz : z.re ≤ 0)
    {u : ℝ} (hu : u ∈ Set.Ioi (1 : ℝ)) :
    ‖saddlePositiveCpow z u‖ ≤ 1 := by
  have hupos : 0 < u := lt_trans zero_lt_one hu
  unfold saddlePositiveCpow
  rw [max_eq_left hupos.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hupos]
  exact Real.rpow_le_one_of_one_le_of_nonpos hu.le hz

theorem saddlePositiveContourMoment_hasDerivAt_of_positiveContour
    {D : ℝ → ℂ}
    (hD : ∀ k : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ k * D t))
    {a : ℝ} (ha : 0 < a) (j : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioi (1 : ℝ)) :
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
  have hupos : 0 < u := lt_trans zero_lt_one hu
  have hkernel (k : ℕ) (v : ℝ) (hv : 0 < v) :
      AEStronglyMeasurable
        (fun t : ℝ =>
          saddlePositiveCpow
              (saddleContourExponent a t - (k : ℂ)) v *
            W k t) :=
    (saddlePositiveContourPower_frequency_continuous_of_pos
      a k hv).aestronglyMeasurable.mul
        (hW k).aestronglyMeasurable
  have hpower (k : ℕ) (t : ℝ) :
      (saddleContourExponent a t - (k : ℂ)).re ≤ 0 := by
    rw [saddleContourExponent_sub_nat_re]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hpoint (v : ℝ)
      (hv : v ∈ Set.Ioi (1 : ℝ)) :
      Integrable
        (fun t : ℝ =>
          saddlePositiveCpow
              (saddleContourExponent a t - (j : ℂ)) v *
            W j t) := by
    apply (hW j).norm.mono'
      (hkernel j v (lt_trans zero_lt_one hv))
    filter_upwards [] with t
    rw [norm_mul]
    calc
      ‖saddlePositiveCpow
            (saddleContourExponent a t - (j : ℂ)) v‖ *
          ‖W j t‖ ≤ 1 * ‖W j t‖ := by
        gcongr
        exact saddlePositiveCpow_norm_le_one_of_nonpos
          (hpower j t) hv
      _ = ‖W j t‖ := one_mul _
  have hdiff (t v : ℝ)
      (hv : v ∈ Set.Ioi (1 : ℝ)) :
      HasDerivAt
        (fun x : ℝ =>
          saddlePositiveCpow
              (saddleContourExponent a t - (j : ℂ)) x *
            W j t)
        (saddlePositiveCpow
            (saddleContourExponent a t - ((j + 1 : ℕ) : ℂ)) v *
          W (j + 1) t) v := by
    have hnonzero :
        saddleContourExponent a t - (j : ℂ) ≠ 0 := by
      apply ne_of_apply_ne Complex.re
      rw [saddleContourExponent_sub_nat_re]
      have hk : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hneg : -a / 2 - (j : ℝ) < 0 := by
        linarith
      simpa using! hneg.ne
    have hderiv :=
      (saddlePositiveCpow_hasDerivAt_of_pos
        hnonzero (lt_trans zero_lt_one hv)).mul_const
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
  have hmeas :
      ∀ᶠ v in 𝓝 u,
        AEStronglyMeasurable
          (fun t : ℝ =>
            saddlePositiveCpow
                (saddleContourExponent a t - (j : ℂ)) v *
              W j t) := by
    filter_upwards [Ioi_mem_nhds hupos] with v hv
    exact hkernel j v hv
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
      (isOpen_Ioi.mem_nhds hu)
      hmeas
      (hpoint u hu)
      (hkernel (j + 1) u hupos)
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
              exact saddlePositiveCpow_norm_le_one_of_nonpos
                (hpower (j + 1) t) hv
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

theorem saddlePositiveContourMoment_contDiffOn_of_positiveContour
    {D : ℝ → ℂ}
    (hD : ∀ k : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ k * D t))
    {a : ℝ} (ha : 0 < a) (n j : ℕ) :
    ContDiffOn ℝ n
      (saddlePositiveContourMoment a j D)
      (Set.Ioi (1 : ℝ)) := by
  induction n generalizing j with
  | zero =>
      change ContDiffOn ℝ 0
        (saddlePositiveContourMoment a j D)
        (Set.Ioi (1 : ℝ))
      rw [contDiffOn_zero]
      intro u hu
      exact
        (saddlePositiveContourMoment_hasDerivAt_of_positiveContour
          hD ha j hu).continuousAt.continuousWithinAt
  | succ n ih =>
      rw [show (↑(n + 1) : WithTop ℕ∞) =
          (↑n : WithTop ℕ∞) + 1 by simp,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        exact
          (saddlePositiveContourMoment_hasDerivAt_of_positiveContour
            hD ha j hu).differentiableAt.differentiableWithinAt
      · simp
      · exact (ih (j + 1)).congr
          (fun u hu =>
            (saddlePositiveContourMoment_hasDerivAt_of_positiveContour
              hD ha j hu).deriv)

theorem saddlePositiveContourMoment_contDiffOn_infty_of_positiveContour
    {D : ℝ → ℂ}
    (hD : ∀ k : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ k * D t))
    {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ContDiffOn ℝ ∞
      (saddlePositiveContourMoment a j D)
      (Set.Ioi (1 : ℝ)) := by
  rw [contDiffOn_infty]
  exact fun n =>
    saddlePositiveContourMoment_contDiffOn_of_positiveContour
      hD ha n j

theorem saddlePositiveContourMoment_iteratedDeriv_of_positiveContour
    {D : ℝ → ℂ}
    (hD : ∀ k : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ k * D t))
    {a : ℝ} (ha : 0 < a) (n j : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioi (1 : ℝ)) :
    iteratedDeriv n (saddlePositiveContourMoment a j D) u =
      saddlePositiveContourMoment a (j + n) D u := by
  induction n generalizing j u with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ']
      have hevent :
          deriv (saddlePositiveContourMoment a j D) =ᶠ[𝓝 u]
            saddlePositiveContourMoment a (j + 1) D := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
        exact
          (saddlePositiveContourMoment_hasDerivAt_of_positiveContour
            hD ha j hv).deriv
      rw [hevent.iteratedDeriv_eq n]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using! ih (j + 1) hu

def saddleContourMomentL1
    (a : ℝ) (j : ℕ) (D : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ,
    ‖(saddleContourFallingPolynomial a j).eval
        (t : ℂ) * D t‖

theorem saddlePositiveContourMoment_norm_le
    {D : ℝ → ℂ}
    (hD : ∀ k : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ k * D t))
    (a : ℝ) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    ‖saddlePositiveContourMoment a j D u‖ ≤
      u ^ (-a / 2 - (j : ℝ)) *
        saddleContourMomentL1 a j D := by
  let W : ℝ → ℂ := fun t =>
    (saddleContourFallingPolynomial a j).eval
      (t : ℂ) * D t
  have hW : Integrable W := by
    exact saddlePolynomialWeightedData_integrable hD
      (saddleContourFallingPolynomial a j)
  unfold saddlePositiveContourMoment saddleContourMomentL1
  calc
    ‖∫ t : ℝ,
      saddlePositiveCpow
        (saddleContourExponent a t - (j : ℂ)) u *
        ((saddleContourFallingPolynomial a j).eval
          (t : ℂ) * D t)‖ ≤
      ∫ t : ℝ,
        ‖saddlePositiveCpow
          (saddleContourExponent a t - (j : ℂ)) u *
          ((saddleContourFallingPolynomial a j).eval
            (t : ℂ) * D t)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t : ℝ,
        u ^ (-a / 2 - (j : ℝ)) *
          ‖(saddleContourFallingPolynomial a j).eval
            (t : ℂ) * D t‖ := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          rw [norm_mul]
          congr 1
          unfold saddlePositiveCpow
          rw [max_eq_left hu.le,
            Complex.norm_cpow_eq_rpow_re_of_pos hu,
            saddleContourExponent_sub_nat_re]
    _ = u ^ (-a / 2 - (j : ℝ)) *
          (∫ t : ℝ,
            ‖(saddleContourFallingPolynomial a j).eval
              (t : ℂ) * D t‖) := by
          exact integral_const_mul_of_integrable hW.norm

theorem plusSaddlePositiveSquaredContour_contDiffOn
    {ε ℓ a : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ha : 0 < a) :
    ContDiffOn ℝ ∞
      (plusSaddlePositiveSquaredContour ε ℓ a)
      (Set.Ioi (1 : ℝ)) := by
  unfold plusSaddlePositiveSquaredContour
  apply contDiffOn_const.mul
  apply saddlePositiveContourMoment_contDiffOn_infty_of_positiveContour
      (a := a) (j := 0) _ ha
  intro k
  exact plusSaddleMellinData_shiftedLine_moment_integrable
    hε hℓ horder
    (fun n => saddlePositiveContour_ne_pole ha n) k

theorem minusSaddlePositiveSquaredContour_contDiffOn
    {ε ℓ a : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ha : 0 < a) :
    ContDiffOn ℝ ∞
      (minusSaddlePositiveSquaredContour ε ℓ a)
      (Set.Ioi (1 : ℝ)) := by
  unfold minusSaddlePositiveSquaredContour
  apply contDiffOn_const.mul
  apply saddlePositiveContourMoment_contDiffOn_infty_of_positiveContour
      (a := a) (j := 0) _ ha
  intro k
  exact minusSaddleMellinData_shiftedLine_moment_integrable
    hε hℓ horder
    (fun n => saddlePositiveContour_ne_pole ha n) k

theorem plusSaddlePositiveSquaredContour_eq_of_pos
    {ε ℓ a b u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    plusSaddlePositiveSquaredContour ε ℓ a u =
      plusSaddlePositiveSquaredContour ε ℓ b u := by
  have hroot : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsquare : (Real.sqrt u) ^ 2 = u :=
    Real.sq_sqrt hu.le
  calc
    plusSaddlePositiveSquaredContour ε ℓ a u =
      plusSaddlePositiveSquaredContour ε ℓ a
        ((Real.sqrt u) ^ 2) := by rw [hsquare]
    _ = plusSaddleProfile ε ℓ (Real.sqrt u) :=
      (plusSaddleProfile_eq_positive_squaredContour
        hε hℓ horder hroot ha).symm
    _ = plusSaddlePositiveSquaredContour ε ℓ b
        ((Real.sqrt u) ^ 2) :=
      plusSaddleProfile_eq_positive_squaredContour
        hε hℓ horder hroot hb
    _ = plusSaddlePositiveSquaredContour ε ℓ b u := by
      rw [hsquare]

theorem minusSaddlePositiveSquaredContour_eq_of_pos
    {ε ℓ a b u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    minusSaddlePositiveSquaredContour ε ℓ a u =
      minusSaddlePositiveSquaredContour ε ℓ b u := by
  have hroot : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsquare : (Real.sqrt u) ^ 2 = u :=
    Real.sq_sqrt hu.le
  calc
    minusSaddlePositiveSquaredContour ε ℓ a u =
      minusSaddlePositiveSquaredContour ε ℓ a
        ((Real.sqrt u) ^ 2) := by rw [hsquare]
    _ = minusSaddleProfile ε ℓ (Real.sqrt u) :=
      (minusSaddleProfile_eq_positive_squaredContour
        hε hℓ horder hroot ha).symm
    _ = minusSaddlePositiveSquaredContour ε ℓ b
        ((Real.sqrt u) ^ 2) :=
      minusSaddleProfile_eq_positive_squaredContour
        hε hℓ horder hroot hb
    _ = minusSaddlePositiveSquaredContour ε ℓ b u := by
      rw [hsquare]

def saddleOuterCutoff (u : ℝ) : ℂ :=
  (Real.smoothTransition (u - 2) : ℂ)

theorem saddleOuterCutoff_contDiff :
    ContDiff ℝ ∞ saddleOuterCutoff := by
  unfold saddleOuterCutoff
  exact Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))

def plusSaddleOuterSquaredProfile (ε ℓ u : ℝ) : ℂ :=
  saddleOuterCutoff u *
    plusSaddlePositiveSquaredContour ε ℓ 2 u

def minusSaddleOuterSquaredProfile (ε ℓ u : ℝ) : ℂ :=
  saddleOuterCutoff u *
    minusSaddlePositiveSquaredContour ε ℓ 2 u

theorem plusSaddleOuterSquaredProfile_contDiff
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiff ℝ ∞ (plusSaddleOuterSquaredProfile ε ℓ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u < (2 : ℝ)
  · have hevent :
        plusSaddleOuterSquaredProfile ε ℓ =ᶠ[𝓝 u]
          (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      change v < 2 at hv
      have hvzero :
          Real.smoothTransition (v - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [plusSaddleOuterSquaredProfile,
        saddleOuterCutoff, hvzero]
    exact contDiffAt_const.congr_of_eventuallyEq hevent
  · have hone : u ∈ Set.Ioi (1 : ℝ) := by
      change 1 < u
      linarith
    have hcontour :
        ContDiffAt ℝ ∞
          (plusSaddlePositiveSquaredContour ε ℓ 2) u :=
      (plusSaddlePositiveSquaredContour_contDiffOn
        hε hℓ horder (by norm_num)).contDiffAt
          (isOpen_Ioi.mem_nhds hone)
    exact saddleOuterCutoff_contDiff.contDiffAt.mul hcontour

theorem minusSaddleOuterSquaredProfile_contDiff
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    ContDiff ℝ ∞ (minusSaddleOuterSquaredProfile ε ℓ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u < (2 : ℝ)
  · have hevent :
        minusSaddleOuterSquaredProfile ε ℓ =ᶠ[𝓝 u]
          (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      change v < 2 at hv
      have hvzero :
          Real.smoothTransition (v - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [minusSaddleOuterSquaredProfile,
        saddleOuterCutoff, hvzero]
    exact contDiffAt_const.congr_of_eventuallyEq hevent
  · have hone : u ∈ Set.Ioi (1 : ℝ) := by
      change 1 < u
      linarith
    have hcontour :
        ContDiffAt ℝ ∞
          (minusSaddlePositiveSquaredContour ε ℓ 2) u :=
      (minusSaddlePositiveSquaredContour_contDiffOn
        hε hℓ horder (by norm_num)).contDiffAt
          (isOpen_Ioi.mem_nhds hone)
    exact saddleOuterCutoff_contDiff.contDiffAt.mul hcontour

theorem plusSaddleOuterSquaredProfile_eq_zero
    (ε ℓ : ℝ) {u : ℝ} (hu : u < 2) :
    plusSaddleOuterSquaredProfile ε ℓ u = 0 := by
  have hcut : Real.smoothTransition (u - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [plusSaddleOuterSquaredProfile, saddleOuterCutoff, hcut]

theorem minusSaddleOuterSquaredProfile_eq_zero
    (ε ℓ : ℝ) {u : ℝ} (hu : u < 2) :
    minusSaddleOuterSquaredProfile ε ℓ u = 0 := by
  have hcut : Real.smoothTransition (u - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [minusSaddleOuterSquaredProfile, saddleOuterCutoff, hcut]

theorem plusSaddleOuterSquaredProfile_eq_positiveContour
    {ε ℓ a u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ha : 0 < a) (hu : 3 < u) :
    plusSaddleOuterSquaredProfile ε ℓ u =
      plusSaddlePositiveSquaredContour ε ℓ a u := by
  have hcut : Real.smoothTransition (u - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold plusSaddleOuterSquaredProfile saddleOuterCutoff
  rw [hcut]
  norm_num
  exact plusSaddlePositiveSquaredContour_eq_of_pos
    hε hℓ horder (by norm_num) ha (by linarith)

theorem minusSaddleOuterSquaredProfile_eq_positiveContour
    {ε ℓ a u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ha : 0 < a) (hu : 3 < u) :
    minusSaddleOuterSquaredProfile ε ℓ u =
      minusSaddlePositiveSquaredContour ε ℓ a u := by
  have hcut : Real.smoothTransition (u - 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold minusSaddleOuterSquaredProfile saddleOuterCutoff
  rw [hcut]
  norm_num
  exact minusSaddlePositiveSquaredContour_eq_of_pos
    hε hℓ horder (by norm_num) ha (by linarith)

theorem saddleOuterSquaredProfile_schwartz_decay
    {G : ℝ → ℂ}
    (hG : ContDiff ℝ ∞ G)
    (hzero : ∀ u : ℝ, u < 2 → G u = 0)
    (D : ℝ → ℝ → ℂ)
    (hD : ∀ a : ℝ, 0 < a → ∀ j : ℕ,
      Integrable (fun t : ℝ => (t : ℂ) ^ j * D a t))
    (htail : ∀ a : ℝ, 0 < a → ∀ u : ℝ, 3 < u →
      G u =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          saddlePositiveContourMoment a 0 (D a) u)
    (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      ‖u‖ ^ k * ‖iteratedFDeriv ℝ n G u‖ ≤ C := by
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let a : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := by
    try dsimp [a]
    positivity
  have hcontinuous :
      Continuous (fun u : ℝ =>
        ‖u‖ ^ k * ‖iteratedFDeriv ℝ n G u‖) := by
    refine Continuous.mul (continuous_id.norm.pow k) ?_
    exact
      (hG.of_le (mod_cast le_top)).continuous_iteratedFDeriv'.norm
  have hbounded :
      BddAbove
        ((fun u : ℝ =>
          ‖u‖ ^ k * ‖iteratedFDeriv ℝ n G u‖) ''
            Set.Icc (2 : ℝ) 4) :=
    isCompact_Icc.bddAbove_image hcontinuous.continuousOn
  obtain ⟨B, hB⟩ := hbounded
  let L : ℝ := saddleContourMomentL1 a n (D a)
  have hL : 0 ≤ L := by
    unfold L saddleContourMomentL1
    exact integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨max 0 (max B (‖c‖ * L)), ?_⟩
  intro u
  by_cases hlow : u < (2 : ℝ)
  · have hevent : G =ᶠ[𝓝 u]
          (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hlow] with v hv
      exact hzero v hv
    have hiter :=
      (hevent.iteratedFDeriv ℝ n).eq_of_nhds
    rw [hiter]
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply,
      norm_zero, mul_zero] using!
      (le_max_left (0 : ℝ) (max B (‖c‖ * L)))
  · by_cases hupper : u ≤ (4 : ℝ)
    · have hmem : u ∈ Set.Icc (2 : ℝ) 4 :=
        ⟨le_of_not_gt hlow, hupper⟩
      have hinner :
          ‖u‖ ^ k * ‖iteratedFDeriv ℝ n G u‖ ≤ B :=
        hB ⟨u, hmem, rfl⟩
      exact hinner.trans
        ((le_max_left B (‖c‖ * L)).trans
          (le_max_right 0 _))
    · have hu4 : (4 : ℝ) < u := lt_of_not_ge hupper
      have hu3 : (3 : ℝ) < u := by linarith
      have hu0 : (0 : ℝ) < u := by linarith
      have hu1 : (1 : ℝ) ≤ u := by linarith
      have huoi : u ∈ Set.Ioi (1 : ℝ) := by
        change 1 < u
        linarith
      have hevent :
          G =ᶠ[𝓝 u]
            (fun v : ℝ =>
              c * saddlePositiveContourMoment a 0 (D a) v) := by
        filter_upwards [Ioi_mem_nhds hu3] with v hv
        exact htail a ha v hv
      have hiter :
          iteratedDeriv n G u =
            c * saddlePositiveContourMoment a n (D a) u := by
        rw [hevent.iteratedDeriv_eq n,
          iteratedDeriv_const_mul_field,
          saddlePositiveContourMoment_iteratedDeriv_of_positiveContour
            (hD a ha) ha n 0 huoi]
        simp
      have hmoment :
          ‖saddlePositiveContourMoment a n (D a) u‖ ≤
            u ^ (-a / 2 - (n : ℝ)) * L := by
        exact saddlePositiveContourMoment_norm_le
          (hD a ha) a n hu0
      have hexponent :
          -a / 2 - (n : ℝ) ≤ -(k : ℝ) := by
        try dsimp [a]
        push_cast
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hpower :
          u ^ (-a / 2 - (n : ℝ)) ≤
            u ^ (-(k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hu1 hexponent
      have hcancel :
          u ^ k * u ^ (-(k : ℝ)) = 1 := by
        rw [Real.rpow_neg hu0.le, Real.rpow_natCast]
        exact mul_inv_cancel₀ (pow_ne_zero _ hu0.ne')
      have htailbound :
          ‖u‖ ^ k * ‖iteratedFDeriv ℝ n G u‖ ≤
            ‖c‖ * L := by
        calc
          ‖u‖ ^ k * ‖iteratedFDeriv ℝ n G u‖ =
              u ^ k *
                (‖c‖ *
                  ‖saddlePositiveContourMoment a n (D a) u‖) := by
                rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
                  hiter, norm_mul, Real.norm_of_nonneg hu0.le]
          _ ≤ u ^ k *
              (‖c‖ *
                (u ^ (-a / 2 - (n : ℝ)) * L)) := by
                gcongr
          _ ≤ u ^ k *
              (‖c‖ * (u ^ (-(k : ℝ)) * L)) := by
                gcongr
          _ = (u ^ k * u ^ (-(k : ℝ))) *
                (‖c‖ * L) := by ring
          _ = ‖c‖ * L := by rw [hcancel, one_mul]
      exact htailbound.trans
        ((le_max_right B (‖c‖ * L)).trans
          (le_max_right 0 _))

theorem plusSaddleOuterSquaredProfile_schwartz_decay
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      ‖u‖ ^ k *
        ‖iteratedFDeriv ℝ n
          (plusSaddleOuterSquaredProfile ε ℓ) u‖ ≤ C := by
  apply saddleOuterSquaredProfile_schwartz_decay
    (plusSaddleOuterSquaredProfile_contDiff hε hℓ horder)
    (fun u hu =>
      plusSaddleOuterSquaredProfile_eq_zero ε ℓ hu)
    (fun a t =>
      plusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I))
    _ _ k n
  · intro a ha j
    exact plusSaddleMellinData_shiftedLine_moment_integrable
      hε hℓ horder
      (fun m => saddlePositiveContour_ne_pole ha m) j
  · intro a ha u hu
    simpa [plusSaddlePositiveSquaredContour] using!
      plusSaddleOuterSquaredProfile_eq_positiveContour
        hε hℓ horder ha hu

theorem minusSaddleOuterSquaredProfile_schwartz_decay
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      ‖u‖ ^ k *
        ‖iteratedFDeriv ℝ n
          (minusSaddleOuterSquaredProfile ε ℓ) u‖ ≤ C := by
  apply saddleOuterSquaredProfile_schwartz_decay
    (minusSaddleOuterSquaredProfile_contDiff hε hℓ horder)
    (fun u hu =>
      minusSaddleOuterSquaredProfile_eq_zero ε ℓ hu)
    (fun a t =>
      minusSaddleMellinData ε ℓ
        ((a : ℂ) + (t : ℂ) * Complex.I))
    _ _ k n
  · intro a ha j
    exact minusSaddleMellinData_shiftedLine_moment_integrable
      hε hℓ horder
      (fun m => saddlePositiveContour_ne_pole ha m) j
  · intro a ha u hu
    simpa [minusSaddlePositiveSquaredContour] using!
      minusSaddleOuterSquaredProfile_eq_positiveContour
        hε hℓ horder ha hu

def plusSaddleOuterScalarSchwartz
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    𝓢(ℝ, ℂ) where
  toFun := plusSaddleOuterSquaredProfile ε ℓ
  smooth' := plusSaddleOuterSquaredProfile_contDiff
    hε hℓ horder
  decay' := plusSaddleOuterSquaredProfile_schwartz_decay
    hε hℓ horder

def minusSaddleOuterScalarSchwartz
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    𝓢(ℝ, ℂ) where
  toFun := minusSaddleOuterSquaredProfile ε ℓ
  smooth' := minusSaddleOuterSquaredProfile_contDiff
    hε hℓ horder
  decay' := minusSaddleOuterSquaredProfile_schwartz_decay
    hε hℓ horder

def saddleSquaredSchwartzPullback (d : ℕ) :
    𝓢(ℝ, ℂ) →L[ℂ] TestFunction d := by
  apply SchwartzMap.compCLM ℂ
    (Function.hasTemperateGrowth_norm_sq (Euclidean d))
  refine ⟨1, 1, ?_⟩
  intro x
  change ‖x‖ ≤ 1 * (1 + ‖‖x‖ ^ 2‖) ^ 1
  rw [one_mul, pow_one, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖x‖ - (1 / 2 : ℝ))]

def plusSaddleOuterSchwartz
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (d : ℕ) : TestFunction d :=
  saddleSquaredSchwartzPullback d
    (plusSaddleOuterScalarSchwartz hε hℓ horder)

def minusSaddleOuterSchwartz
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (d : ℕ) : TestFunction d :=
  saddleSquaredSchwartzPullback d
    (minusSaddleOuterScalarSchwartz hε hℓ horder)

@[simp] theorem plusSaddleOuterSchwartz_apply
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (d : ℕ) (x : Euclidean d) :
    plusSaddleOuterSchwartz hε hℓ horder d x =
      plusSaddleOuterSquaredProfile ε ℓ (‖x‖ ^ 2) := rfl

@[simp] theorem minusSaddleOuterSchwartz_apply
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (d : ℕ) (x : Euclidean d) :
    minusSaddleOuterSchwartz hε hℓ horder d x =
      minusSaddleOuterSquaredProfile ε ℓ (‖x‖ ^ 2) := rfl

theorem plusSaddleOuterDifference_hasCompactSupport
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (d : ℕ) :
    HasCompactSupport (fun x : Euclidean d =>
      plusSaddleProfile ε ℓ ‖x‖ -
        plusSaddleOuterSchwartz hε hℓ horder d x) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euclidean d) 2)
  intro x hx
  by_contra houtside
  have hr2 : (2 : ℝ) < ‖x‖ := by
    by_contra hnot
    apply houtside
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt hnot)
  have hr : 0 < ‖x‖ := by linarith
  have hsquare : (3 : ℝ) < ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - 2)]
  change
    plusSaddleProfile ε ℓ ‖x‖ -
      plusSaddleOuterSchwartz hε hℓ horder d x ≠ 0 at hx
  have houter :
      plusSaddleOuterSchwartz hε hℓ horder d x =
        plusSaddlePositiveSquaredContour ε ℓ 2 (‖x‖ ^ 2) := by
    rw [plusSaddleOuterSchwartz_apply]
    exact plusSaddleOuterSquaredProfile_eq_positiveContour
      (a := (2 : ℝ)) hε hℓ horder (by norm_num) hsquare
  have hsource :
      plusSaddleProfile ε ℓ ‖x‖ =
        plusSaddlePositiveSquaredContour ε ℓ 2 (‖x‖ ^ 2) :=
    plusSaddleProfile_eq_positive_squaredContour
      (a := (2 : ℝ)) hε hℓ horder hr (by norm_num)
  exact hx (by rw [hsource, houter, sub_self])

theorem minusSaddleOuterDifference_hasCompactSupport
    {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (d : ℕ) :
    HasCompactSupport (fun x : Euclidean d =>
      minusSaddleProfile ε ℓ ‖x‖ -
        minusSaddleOuterSchwartz hε hℓ horder d x) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euclidean d) 2)
  intro x hx
  by_contra houtside
  have hr2 : (2 : ℝ) < ‖x‖ := by
    by_contra hnot
    apply houtside
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt hnot)
  have hr : 0 < ‖x‖ := by linarith
  have hsquare : (3 : ℝ) < ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - 2)]
  change
    minusSaddleProfile ε ℓ ‖x‖ -
      minusSaddleOuterSchwartz hε hℓ horder d x ≠ 0 at hx
  have houter :
      minusSaddleOuterSchwartz hε hℓ horder d x =
        minusSaddlePositiveSquaredContour ε ℓ 2 (‖x‖ ^ 2) := by
    rw [minusSaddleOuterSchwartz_apply]
    exact minusSaddleOuterSquaredProfile_eq_positiveContour
      (a := (2 : ℝ)) hε hℓ horder (by norm_num) hsquare
  have hsource :
      minusSaddleProfile ε ℓ ‖x‖ =
        minusSaddlePositiveSquaredContour ε ℓ 2 (‖x‖ ^ 2) :=
    minusSaddleProfile_eq_positive_squaredContour
      (a := (2 : ℝ)) hε hℓ horder hr (by norm_num)
  exact hx (by rw [hsource, houter, sub_self])

def plusSaddleSchwartz
    {ε : ℝ} (hε : 0 < ε)
    {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    TestFunction d where
  toFun := plusSaddleFunction ε d
  smooth' := plusSaddleFunction_contDiff hε hd horder
  decay' := by
    intro k n
    let ℓ : ℝ := (d : ℝ) / 2
    have hℓ : 0 < ℓ := by
      try dsimp [ℓ]
      exact div_pos (by exact_mod_cast hd) (by norm_num)
    let tail : TestFunction d :=
      plusSaddleOuterSchwartz hε hℓ horder d
    have hcompact :
        HasCompactSupport (fun x : Euclidean d =>
          plusSaddleFunction ε d x - tail x) := by
      simpa [plusSaddleFunction, ℓ, tail] using!
        plusSaddleOuterDifference_hasCompactSupport
          hε hℓ horder d
    have hsmooth :
        ContDiff ℝ ∞ (fun x : Euclidean d =>
          plusSaddleFunction ε d x - tail x) :=
      (plusSaddleFunction_contDiff hε hd horder).sub
        (tail.smooth ⊤)
    let correction : TestFunction d :=
      hcompact.toSchwartzMap hsmooth
    let full : TestFunction d := tail + correction
    have hfun :
        plusSaddleFunction ε d =
          (fun x : Euclidean d => full x) := by
      funext x
      change
        plusSaddleFunction ε d x =
          tail x +
            (plusSaddleFunction ε d x - tail x)
      ring
    rw [hfun]
    exact full.decay' k n

def minusSaddleSchwartz
    {ε : ℝ} (hε : 0 < ε)
    {d : ℕ} (hd : 0 < d)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    TestFunction d where
  toFun := minusSaddleFunction ε d
  smooth' := minusSaddleFunction_contDiff hε hd horder
  decay' := by
    intro k n
    let ℓ : ℝ := (d : ℝ) / 2
    have hℓ : 0 < ℓ := by
      try dsimp [ℓ]
      exact div_pos (by exact_mod_cast hd) (by norm_num)
    let tail : TestFunction d :=
      minusSaddleOuterSchwartz hε hℓ horder d
    have hcompact :
        HasCompactSupport (fun x : Euclidean d =>
          minusSaddleFunction ε d x - tail x) := by
      simpa [minusSaddleFunction, ℓ, tail] using!
        minusSaddleOuterDifference_hasCompactSupport
          hε hℓ horder d
    have hsmooth :
        ContDiff ℝ ∞ (fun x : Euclidean d =>
          minusSaddleFunction ε d x - tail x) :=
      (minusSaddleFunction_contDiff hε hd horder).sub
        (tail.smooth ⊤)
    let correction : TestFunction d :=
      hcompact.toSchwartzMap hsmooth
    let full : TestFunction d := tail + correction
    have hfun :
        minusSaddleFunction ε d =
          (fun x : Euclidean d => full x) := by
      funext x
      change
        minusSaddleFunction ε d x =
          tail x +
            (minusSaddleFunction ε d x - tail x)
      ring
    rw [hfun]
    exact full.decay' k n

def saddleSourceContourEnvelopeScale
    (ε ℓ u : ℝ) : ℝ :=
  Real.exp (-(ℓ * u) * Real.log Real.pi / 2) *
    Real.Gamma (ℓ * (1 + u) / 2) *
      Real.exp (ℓ * realHyperbolicShellPhase ε u)

def saddleSourceContourDamping
    (ε ℓ u T : ℝ) : ℝ :=
  upperGammaDamping ℓ (1 + u) T +
    positiveShellDamping ε ℓ (u - 1) T -
      upperShortShellDamping ε ℓ (u - 1) T

theorem saddleSourceContourEnvelopeScale_pos
    {ε ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : -1 < u) :
    0 < saddleSourceContourEnvelopeScale ε ℓ u := by
  have hη : 0 < 1 + u := by linarith
  unfold saddleSourceContourEnvelopeScale
  exact mul_pos
    (mul_pos (Real.exp_pos _)
      (Real.Gamma_pos_of_pos (by positivity)))
    (Real.exp_pos _)

theorem saddleSourceContour_piExponential_norm
    (ℓ u T : ℝ) :
    ‖Complex.exp
        (((ℓ : ℂ) - saddleSourceMellinContour ℓ u T) *
          (Real.log Real.pi : ℂ) / 2)‖ =
      Real.exp (-(ℓ * u) * Real.log Real.pi / 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [saddleSourceMellinContour, Complex.mul_re]
  ring

theorem saddleSourceContour_gamma_norm
    {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : -1 < u)
    (T : ℝ) :
    ‖Complex.Gamma
      (saddleSourceMellinContour ℓ u T / 2)‖ =
      Real.Gamma (ℓ * (1 + u) / 2) *
        Real.exp (-upperGammaDamping ℓ (1 + u) T) := by
  rw [saddleSourceMellinContour_gammaArgument]
  exact upperGammaShifted_modulus_eq_exp_neg_damping
    hℓ (by linarith) T

theorem saddleSourceContour_shellExponential_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (T : ℝ) :
    ‖Complex.exp
      ((ℓ : ℂ) * mellinShellPhase ε
        (Complex.I *
          (saddleSourceMellinContour ℓ u T - (ℓ : ℂ)) /
            (ℓ : ℂ)))‖ =
      Real.exp (ℓ * realHyperbolicShellPhase ε u) *
        Real.exp
          (-(positiveShellDamping ε ℓ (u - 1) T -
            upperShortShellDamping ε ℓ (u - 1) T)) := by
  rw [saddleSourceMellinContour_shellArgument hℓ]
  exact norm_saddleShellExponential_eq_exp_neg_damping
    hε horder ℓ T u

theorem saddleSourceContour_mellinEnvelope_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (T : ℝ) :
    ‖saddleMellinEnvelope ε ℓ
        (saddleSourceMellinContour ℓ u T)‖ =
      saddleSourceContourEnvelopeScale ε ℓ u *
        Real.exp (-saddleSourceContourDamping ε ℓ u T) := by
  have hπ := saddleSourceContour_piExponential_norm ℓ u T
  have hΓ := saddleSourceContour_gamma_norm hℓ hu T
  have hshell := saddleSourceContour_shellExponential_norm
    hε hℓ horder (u := u) T
  have hexp :
      Real.exp (-upperGammaDamping ℓ (1 + u) T) *
          Real.exp
            (-(positiveShellDamping ε ℓ (u - 1) T -
              upperShortShellDamping ε ℓ (u - 1) T)) =
        Real.exp (-saddleSourceContourDamping ε ℓ u T) := by
    rw [← Real.exp_add]
    congr 1
    unfold saddleSourceContourDamping
    ring
  unfold saddleMellinEnvelope
  rw [norm_mul, norm_mul, hπ, hΓ, hshell]
  unfold saddleSourceContourEnvelopeScale
  rw [← hexp]
  ring

def saddleSourceNormalizedEnvelope
    (ε ℓ u T : ℝ) : ℂ :=
  saddleMellinEnvelope ε ℓ
      (saddleSourceMellinContour ℓ u T) /
    (saddleSourceContourEnvelopeScale ε ℓ u : ℂ)

theorem saddleSourceNormalizedEnvelope_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (T : ℝ) :
    ‖saddleSourceNormalizedEnvelope ε ℓ u T‖ =
      Real.exp (-saddleSourceContourDamping ε ℓ u T) := by
  unfold saddleSourceNormalizedEnvelope
  rw [norm_div,
    saddleSourceContour_mellinEnvelope_norm
      hε hℓ hu horder T,
    Complex.norm_of_nonneg
      (saddleSourceContourEnvelopeScale_pos
        (ε := ε) hℓ hu).le,
    mul_div_cancel_left₀ _
      (saddleSourceContourEnvelopeScale_pos
        (ε := ε) hℓ hu).ne']

def saddleSourceCenteredEnvelope
    (ε ℓ u v T : ℝ) : ℂ :=
  saddleSourceNormalizedEnvelope ε ℓ u T *
    Complex.exp (Complex.I * ((ℓ * T * v : ℝ) : ℂ))

theorem saddleSourceCenteredEnvelope_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (v T : ℝ) :
    ‖saddleSourceCenteredEnvelope ε ℓ u v T‖ =
      Real.exp (-saddleSourceContourDamping ε ℓ u T) := by
  unfold saddleSourceCenteredEnvelope
  rw [norm_mul,
    saddleSourceNormalizedEnvelope_norm
      hε hℓ hu horder T,
    Complex.norm_exp_I_mul_ofReal, mul_one]

def saddleSourceCenteredPlusIntegrand
    (ε ℓ u v T : ℝ) : ℂ :=
  saddleSourceCenteredEnvelope ε ℓ u v T *
    plusPolynomial ε ((T : ℂ) + Complex.I * (u : ℂ))

def saddleSourceCenteredMinusIntegrand
    (ε ℓ u v T : ℝ) : ℂ :=
  saddleSourceCenteredEnvelope ε ℓ u v T *
    minusPolynomial ε ((T : ℂ) + Complex.I * (u : ℂ))

theorem saddleSourceCenteredPlusIntegrand_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (v T : ℝ) :
    ‖saddleSourceCenteredPlusIntegrand ε ℓ u v T‖ =
      Real.exp (-saddleSourceContourDamping ε ℓ u T) *
        ‖plusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ))‖ := by
  unfold saddleSourceCenteredPlusIntegrand
  rw [norm_mul,
    saddleSourceCenteredEnvelope_norm hε hℓ hu horder]

theorem saddleSourceCenteredMinusIntegrand_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (v T : ℝ) :
    ‖saddleSourceCenteredMinusIntegrand ε ℓ u v T‖ =
      Real.exp (-saddleSourceContourDamping ε ℓ u T) *
        ‖minusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ))‖ := by
  unfold saddleSourceCenteredMinusIntegrand
  rw [norm_mul,
    saddleSourceCenteredEnvelope_norm hε hℓ hu horder]

@[simp] theorem saddleSourceContourDamping_eq_firstBranch
    (ε ℓ u T : ℝ) :
    saddleSourceContourDamping ε ℓ u T =
      upperFirstBranchSaddleDamping ε ℓ u T := rfl

@[simp] theorem saddleSourceContourDamping_eq_secondBranch
    (ε ℓ δ T : ℝ) :
    saddleSourceContourDamping ε ℓ (1 + δ) T =
      upperSaddleDamping ε ℓ δ T := by
  have hη : 1 + (1 + δ) = 2 + δ := by ring
  have hδ : (1 + δ) - 1 = δ := by ring
  simp [saddleSourceContourDamping, upperSaddleDamping,
    hη, hδ]

theorem saddleSourceMellinContour_integral_change
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (u : ℝ) (F : ℂ → ℂ) :
    (∫ t : ℝ,
      F (((ℓ * (1 + u) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I)) =
      (ℓ : ℂ) *
        (∫ T : ℝ,
          F (saddleSourceMellinContour ℓ u T)) := by
  let a : ℝ := ℓ * (1 + u)
  let G : ℝ → ℂ := fun t =>
    F ((a : ℂ) + (t : ℂ) * Complex.I)
  have harg (T : ℝ) :
      (a : ℂ) + (((-ℓ) * T : ℝ) : ℂ) * Complex.I =
        saddleSourceMellinContour ℓ u T := by
    try dsimp [a]
    unfold saddleSourceMellinContour
    push_cast
    ring
  have habs : |(-ℓ)⁻¹| = ℓ⁻¹ := by
    rw [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hℓ)]
  have hchange :
      (∫ T : ℝ,
        F (saddleSourceMellinContour ℓ u T)) =
        ((ℓ⁻¹ : ℝ) : ℂ) *
          (∫ t : ℝ,
            F ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    calc
      (∫ T : ℝ,
        F (saddleSourceMellinContour ℓ u T)) =
          ∫ T : ℝ, G ((-ℓ) * T) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with T
            try dsimp [G]
            rw [harg]
      _ = |(-ℓ)⁻¹| • ∫ t : ℝ, G t :=
        MeasureTheory.Measure.integral_comp_mul_left G (-ℓ)
      _ = ((ℓ⁻¹ : ℝ) : ℂ) *
          (∫ t : ℝ,
            F ((a : ℂ) + (t : ℂ) * Complex.I)) := by
          rw [habs]
          simp [G, Complex.real_smul]
  change
    (∫ t : ℝ,
      F ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (ℓ : ℂ) *
        (∫ T : ℝ,
          F (saddleSourceMellinContour ℓ u T))
  rw [hchange]
  push_cast
  rw [← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hℓ.ne'), one_mul]

theorem plusSaddleProfile_eq_sourceContourIntegral
    {ε ℓ r u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (hu : -1 < u) :
    plusSaddleProfile ε ℓ r =
      ((ℓ / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ T : ℝ,
          saddleMellinInversePower r
              (saddleSourceMellinContour ℓ u T) *
            plusSaddleMellinData ε ℓ
              (saddleSourceMellinContour ℓ u T)) := by
  have ha : 0 < ℓ * (1 + u) := by
    have hη : 0 < 1 + u := by linarith
    positivity
  rw [plusSaddleProfile_eq_positive_contour
    (a := ℓ * (1 + u)) hε hℓ horder hr ha]
  rw [saddleSourceMellinContour_integral_change
    hℓ u (fun z : ℂ =>
      saddleMellinInversePower r z *
        plusSaddleMellinData ε ℓ z)]
  push_cast
  ring

theorem minusSaddleProfile_eq_sourceContourIntegral
    {ε ℓ r u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hr : 0 < r) (hu : -1 < u) :
    minusSaddleProfile ε ℓ r =
      ((ℓ / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ T : ℝ,
          saddleMellinInversePower r
              (saddleSourceMellinContour ℓ u T) *
            minusSaddleMellinData ε ℓ
              (saddleSourceMellinContour ℓ u T)) := by
  have ha : 0 < ℓ * (1 + u) := by
    have hη : 0 < 1 + u := by linarith
    positivity
  rw [minusSaddleProfile_eq_positive_contour
    (a := ℓ * (1 + u)) hε hℓ horder hr ha]
  rw [saddleSourceMellinContour_integral_change
    hℓ u (fun z : ℂ =>
      saddleMellinInversePower r z *
        minusSaddleMellinData ε ℓ z)]
  push_cast
  ring

theorem saddleSourceContour_inversePower_exp
    (ℓ u v T : ℝ) :
    saddleMellinInversePower (Real.exp v)
        (saddleSourceMellinContour ℓ u T) =
      ((Real.exp (-(ℓ * (1 + u) * v)) : ℝ) : ℂ) *
        Complex.exp
          (Complex.I * ((ℓ * T * v : ℝ) : ℂ)) := by
  unfold saddleMellinInversePower
  rw [Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos v).le,
    Real.log_exp,
    Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  unfold saddleSourceMellinContour
  push_cast
  ring

def saddleSourceCenteredPrefactor
    (ε ℓ u v : ℝ) : ℝ :=
  (ℓ / (2 * Real.pi)) *
    Real.exp (-(ℓ * (1 + u) * v)) *
      saddleSourceContourEnvelopeScale ε ℓ u

theorem saddleSourceCenteredPrefactor_pos
    {ε ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : -1 < u)
    (v : ℝ) :
    0 < saddleSourceCenteredPrefactor ε ℓ u v := by
  unfold saddleSourceCenteredPrefactor
  exact mul_pos
    (mul_pos (div_pos hℓ (by positivity))
      (Real.exp_pos _))
    (saddleSourceContourEnvelopeScale_pos
      (ε := ε) hℓ hu)

theorem saddleSourceContour_envelope_eq_scale_mul_normalized
    {ε ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : -1 < u)
    (T : ℝ) :
    saddleMellinEnvelope ε ℓ
        (saddleSourceMellinContour ℓ u T) =
      (saddleSourceContourEnvelopeScale ε ℓ u : ℂ) *
        saddleSourceNormalizedEnvelope ε ℓ u T := by
  unfold saddleSourceNormalizedEnvelope
  have hn : (saddleSourceContourEnvelopeScale ε ℓ u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (saddleSourceContourEnvelopeScale_pos
        (ε := ε) hℓ hu).ne'
  field_simp [hn]

theorem plusSaddleProfile_exp_eq_centeredIntegral
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (v : ℝ) :
    plusSaddleProfile ε ℓ (Real.exp v) =
      (saddleSourceCenteredPrefactor ε ℓ u v : ℂ) *
        (∫ T : ℝ,
          saddleSourceCenteredPlusIntegrand ε ℓ u v T) := by
  rw [plusSaddleProfile_eq_sourceContourIntegral
    hε hℓ horder (Real.exp_pos v) hu]
  have hpoint (T : ℝ) :
      saddleMellinInversePower (Real.exp v)
          (saddleSourceMellinContour ℓ u T) *
        plusSaddleMellinData ε ℓ
          (saddleSourceMellinContour ℓ u T) =
      ((Real.exp (-(ℓ * (1 + u) * v)) *
          saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
        saddleSourceCenteredPlusIntegrand ε ℓ u v T := by
    rw [saddleSourceContour_inversePower_exp,
      plusSaddleMellinData,
      saddleSourceMellinContour_shellArgument hℓ,
      saddleSourceContour_envelope_eq_scale_mul_normalized
        hℓ hu T]
    unfold saddleSourceCenteredPlusIntegrand
      saddleSourceCenteredEnvelope
    push_cast
    ring
  have hintegral :
      (∫ T : ℝ,
        saddleMellinInversePower (Real.exp v)
            (saddleSourceMellinContour ℓ u T) *
          plusSaddleMellinData ε ℓ
            (saddleSourceMellinContour ℓ u T)) =
        ((Real.exp (-(ℓ * (1 + u) * v)) *
            saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
          (∫ T : ℝ,
            saddleSourceCenteredPlusIntegrand ε ℓ u v T) := by
    calc
      (∫ T : ℝ,
        saddleMellinInversePower (Real.exp v)
            (saddleSourceMellinContour ℓ u T) *
          plusSaddleMellinData ε ℓ
            (saddleSourceMellinContour ℓ u T)) =
        ∫ T : ℝ,
          ((Real.exp (-(ℓ * (1 + u) * v)) *
              saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
            saddleSourceCenteredPlusIntegrand ε ℓ u v T := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards [] with T
              exact hpoint T
      _ = _ := integral_const_mul _ _
  rw [hintegral]
  unfold saddleSourceCenteredPrefactor
  push_cast
  ring

theorem minusSaddleProfile_exp_eq_centeredIntegral
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (v : ℝ) :
    minusSaddleProfile ε ℓ (Real.exp v) =
      (saddleSourceCenteredPrefactor ε ℓ u v : ℂ) *
        (∫ T : ℝ,
          saddleSourceCenteredMinusIntegrand ε ℓ u v T) := by
  rw [minusSaddleProfile_eq_sourceContourIntegral
    hε hℓ horder (Real.exp_pos v) hu]
  have hpoint (T : ℝ) :
      saddleMellinInversePower (Real.exp v)
          (saddleSourceMellinContour ℓ u T) *
        minusSaddleMellinData ε ℓ
          (saddleSourceMellinContour ℓ u T) =
      ((Real.exp (-(ℓ * (1 + u) * v)) *
          saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
        saddleSourceCenteredMinusIntegrand ε ℓ u v T := by
    rw [saddleSourceContour_inversePower_exp,
      minusSaddleMellinData,
      saddleSourceMellinContour_shellArgument hℓ,
      saddleSourceContour_envelope_eq_scale_mul_normalized
        hℓ hu T]
    unfold saddleSourceCenteredMinusIntegrand
      saddleSourceCenteredEnvelope
    push_cast
    ring
  have hintegral :
      (∫ T : ℝ,
        saddleMellinInversePower (Real.exp v)
            (saddleSourceMellinContour ℓ u T) *
          minusSaddleMellinData ε ℓ
            (saddleSourceMellinContour ℓ u T)) =
        ((Real.exp (-(ℓ * (1 + u) * v)) *
            saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
          (∫ T : ℝ,
            saddleSourceCenteredMinusIntegrand ε ℓ u v T) := by
    calc
      (∫ T : ℝ,
        saddleMellinInversePower (Real.exp v)
            (saddleSourceMellinContour ℓ u T) *
          minusSaddleMellinData ε ℓ
            (saddleSourceMellinContour ℓ u T)) =
        ∫ T : ℝ,
          ((Real.exp (-(ℓ * (1 + u) * v)) *
              saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
            saddleSourceCenteredMinusIntegrand ε ℓ u v T := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards [] with T
              exact hpoint T
      _ = _ := integral_const_mul _ _
  rw [hintegral]
  unfold saddleSourceCenteredPrefactor
  push_cast
  ring

def saddleSourceGaussianVariance
    (ε ℓ u : ℝ) : ℝ :=
  upperSaddleVariance ε ℓ (u - 1)

def saddleSourceGaussianKernel
    (ε ℓ u T : ℝ) : ℝ :=
  Real.exp
    (-(ℓ * saddleSourceGaussianVariance ε ℓ u / 2) * T ^ 2)

def saddleSourceGaussianPlusIntegrand
    (ε ℓ u T : ℝ) : ℂ :=
  (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
    plusPolynomial ε (Complex.I * (u : ℂ))

def saddleSourceGaussianMinusIntegrand
    (ε ℓ u T : ℝ) : ℂ :=
  (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
    minusPolynomial ε (Complex.I * (u : ℂ))

theorem saddleSourceGaussianKernel_integrable
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u) :
    Integrable (saddleSourceGaussianKernel ε ℓ u) := by
  unfold saddleSourceGaussianKernel
  exact integrable_exp_neg_mul_sq (by positivity)

theorem saddleSourceGaussianKernel_integral
    (ε ℓ u : ℝ) :
    (∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T) =
      Real.sqrt
        (Real.pi /
          (ℓ * saddleSourceGaussianVariance ε ℓ u / 2)) := by
  exact integral_gaussian
    (ℓ * saddleSourceGaussianVariance ε ℓ u / 2)

theorem saddleSourceGaussianKernel_integral_pos
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u) :
    0 < ∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T := by
  rw [saddleSourceGaussianKernel_integral]
  positivity

theorem saddleSourceGaussianPlusIntegrand_integrable
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u) :
    Integrable (saddleSourceGaussianPlusIntegrand ε ℓ u) := by
  unfold saddleSourceGaussianPlusIntegrand
  exact (saddleSourceGaussianKernel_integrable hℓ hV).ofReal.mul_const _

theorem saddleSourceGaussianMinusIntegrand_integrable
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u) :
    Integrable (saddleSourceGaussianMinusIntegrand ε ℓ u) := by
  unfold saddleSourceGaussianMinusIntegrand
  exact (saddleSourceGaussianKernel_integrable hℓ hV).ofReal.mul_const _

theorem saddleSourceGaussianPlusIntegrand_integral
    (ε ℓ u : ℝ) :
    (∫ T : ℝ, saddleSourceGaussianPlusIntegrand ε ℓ u T) =
      (Real.sqrt
        (Real.pi /
          (ℓ * saddleSourceGaussianVariance ε ℓ u / 2)) : ℂ) *
        plusPolynomial ε (Complex.I * (u : ℂ)) := by
  unfold saddleSourceGaussianPlusIntegrand
  rw [MeasureTheory.integral_mul_const, integral_complex_ofReal,
    saddleSourceGaussianKernel_integral]

theorem saddleSourceGaussianMinusIntegrand_integral
    (ε ℓ u : ℝ) :
    (∫ T : ℝ, saddleSourceGaussianMinusIntegrand ε ℓ u T) =
      (Real.sqrt
        (Real.pi /
          (ℓ * saddleSourceGaussianVariance ε ℓ u / 2)) : ℂ) *
        minusPolynomial ε (Complex.I * (u : ℂ)) := by
  unfold saddleSourceGaussianMinusIntegrand
  rw [MeasureTheory.integral_mul_const, integral_complex_ofReal,
    saddleSourceGaussianKernel_integral]

theorem eventually_saddleSourceGaussianVariance_secondBranch_pos :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ ℓ : ℝ, 0 < ℓ →
        ∀ δ : ℝ, ε / 2 ≤ δ →
          0 < saddleSourceGaussianVariance ε ℓ (1 + δ) := by
  filter_upwards [eventually_upperSaddleVariance_pos]
    with ε hpositive
  intro ℓ hℓ δ hδ
  rw [saddleSourceGaussianVariance,add_sub_cancel_left]
  exact hpositive ℓ hℓ δ hδ

theorem plusSaddleProfile_exp_re_pos_of_gaussian_error
    {ε ℓ u v : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 < ℓ)
    (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u)
    (herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredPlusIntegrand ε ℓ u v T) -
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand ε ℓ u T)‖ <
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand ε ℓ u T).re) :
    0 < (plusSaddleProfile ε ℓ (Real.exp v)).re := by
  have _hV : 0 < saddleSourceGaussianVariance ε ℓ u := hV
  let J : ℂ := ∫ T : ℝ,
    saddleSourceCenteredPlusIntegrand ε ℓ u v T
  let G : ℂ := ∫ T : ℝ,
    saddleSourceGaussianPlusIntegrand ε ℓ u T
  have hreal : |(J - G).re| ≤ ‖J - G‖ :=
    Complex.abs_re_le_norm _
  have hpositive : 0 < J.re := by
    change ‖J - G‖ < G.re at herror
    have hlower : -‖J - G‖ ≤ (J - G).re := by
      have := (neg_le_of_abs_le hreal)
      exact this
    rw [Complex.sub_re] at hlower
    linarith
  rw [plusSaddleProfile_exp_eq_centeredIntegral
    hε hℓ hu horder v]
  change 0 <
    ((saddleSourceCenteredPrefactor ε ℓ u v : ℂ) * J).re
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos
    (saddleSourceCenteredPrefactor_pos hℓ hu v)
    hpositive

theorem minusSaddleProfile_exp_re_neg_of_gaussian_error
    {ε ℓ u v : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 < ℓ)
    (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u)
    (herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredMinusIntegrand ε ℓ u v T) -
        (∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand ε ℓ u T)‖ <
        -(∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand ε ℓ u T).re) :
    (minusSaddleProfile ε ℓ (Real.exp v)).re < 0 := by
  have _hV : 0 < saddleSourceGaussianVariance ε ℓ u := hV
  let J : ℂ := ∫ T : ℝ,
    saddleSourceCenteredMinusIntegrand ε ℓ u v T
  let G : ℂ := ∫ T : ℝ,
    saddleSourceGaussianMinusIntegrand ε ℓ u T
  have hreal : |(J - G).re| ≤ ‖J - G‖ :=
    Complex.abs_re_le_norm _
  have hnegative : J.re < 0 := by
    change ‖J - G‖ < -G.re at herror
    have hupper : (J - G).re ≤ ‖J - G‖ :=
      (le_abs_self _).trans hreal
    rw [Complex.sub_re] at hupper
    linarith
  rw [minusSaddleProfile_exp_eq_centeredIntegral
    hε hℓ hu horder v]
  change
    ((saddleSourceCenteredPrefactor ε ℓ u v : ℂ) * J).re < 0
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg
    (saddleSourceCenteredPrefactor_pos hℓ hu v)
    hnegative

theorem saddleSourcePositiveShellVariance_nonneg
    (ε δ : ℝ) :
    0 ≤ upperPositiveShellVariance ε δ := by
  unfold upperPositiveShellVariance
  apply intervalIntegral.integral_nonneg
    (show shellLocation ε ≤ shellLocation ε + 1 by linarith)
  intro a ha
  unfold positiveShellDensity
  exact mul_nonneg
    (mul_nonneg
      (div_nonneg (shellWeight_pos ε).le
        (Real.cosh_pos a).le)
      (sq_nonneg a))
    (Real.cosh_pos _).le

theorem upperFirstBranch_shortVariance_le_gamma
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a) :
    upperShortShellVariance ε (u - 1) ≤
      (1 - 4 * ε) * upperGammaVariance ℓ (1 + u) := by
  let a₀ : ℝ := shortCutoff ε
  let A : ℝ := shortEndpoint ε
  let η : ℝ := 1 + u
  let γ : ℝ → ℝ := fun a =>
    a ^ 2 * upperGammaMeasureDensity ℓ η a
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
  have hgamma : IntegrableOn γ (Ioi (0 : ℝ)) := by
    exact upperGammaVarianceDensity_integrable hℓ hη
  have hgammaOn : IntegrableOn γ (Ioc a₀ A) :=
    hgamma.mono_set hsubset
  have hscaledOn : IntegrableOn
      (fun a : ℝ => (1 - 4 * ε) * γ a)
      (Ioc a₀ A) :=
    hgammaOn.const_mul (1 - 4 * ε)
  have hs := shortShellDensity_intervalIntegrable hε horder
  have hcosh : Continuous
      (fun a : ℝ => Real.cosh (u * a)) := by
    fun_prop
  have hsquare : Continuous (fun a : ℝ => a ^ 2) := by
    fun_prop
  have hshortInterval : IntervalIntegrable
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (u * a) * a ^ 2)
      volume a₀ A := by
    have hneg : IntervalIntegrable
        (fun a : ℝ => -shortShellDensity ε a)
        volume a₀ A := by
      simpa [a₀, A, Pi.neg_apply] using! hs.neg
    exact ((hneg.const_mul ℓ).mul_continuousOn
      hcosh.continuousOn).mul_continuousOn
        hsquare.continuousOn
  have hshortOn : IntegrableOn
      (fun a : ℝ =>
        ℓ * (-shortShellDensity ε a) *
          Real.cosh (u * a) * a ^ 2)
      (Ioc a₀ A) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (show a₀ ≤ A by exact horder)).mp hshortInterval
  have hpoint (a : ℝ) (ha : a ∈ Ioc a₀ A) :
      ℓ * (-shortShellDensity ε a) *
          Real.cosh (u * a) * a ^ 2 ≤
        (1 - 4 * ε) * γ a := by
    have hcomparison :=
      upperFirstBranch_shortMeasure_pointwise
        hε hεsmall hℓ (ha₀.trans ha.1)
        hulower.le huupper
        (hmargin a ⟨ha.1.le, ha.2⟩)
    have hmul :=
      mul_le_mul_of_nonneg_right hcomparison (sq_nonneg a)
    simpa [γ, η, mul_assoc, mul_left_comm, mul_comm] using! hmul
  have hmono := setIntegral_mono_on
    hshortOn hscaledOn measurableSet_Ioc hpoint
  have hnonnegative :
      0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] γ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    try dsimp [γ]
    exact mul_nonneg (sq_nonneg a)
      (upperGammaMeasureDensity_pos hℓ ha).le
  have haesubset :
      Ioc a₀ A ≤ᶠ[ae (volume : Measure ℝ)] Ioi 0 :=
    Filter.Eventually.of_forall fun a ha => hsubset ha
  have hrestrict :=
    setIntegral_mono_set hgamma hnonnegative haesubset
  have hscaleRestrict :=
    mul_le_mul_of_nonneg_left hrestrict hfactor
  have hshortEq :
      ℓ * upperShortShellVariance ε (u - 1) =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (u * a) * a ^ 2 := by
    unfold upperShortShellVariance
    have hu : 1 + (u - 1) = u := by ring
    rw [hu, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le horder]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a ha
    ring
  have hmain :
      ℓ * upperShortShellVariance ε (u - 1) ≤
        (1 - 4 * ε) *
          ∫ a : ℝ in Ioi 0, γ a := by
    calc
      ℓ * upperShortShellVariance ε (u - 1) =
        ∫ a : ℝ in Ioc a₀ A,
          ℓ * (-shortShellDensity ε a) *
            Real.cosh (u * a) * a ^ 2 := hshortEq
      _ ≤ ∫ a : ℝ in Ioc a₀ A,
          (1 - 4 * ε) * γ a := hmono
      _ = (1 - 4 * ε) *
          ∫ a : ℝ in Ioc a₀ A, γ a := by
        rw [MeasureTheory.integral_const_mul]
      _ ≤ (1 - 4 * ε) *
          ∫ a : ℝ in Ioi 0, γ a := hscaleRestrict
  calc
    upperShortShellVariance ε (u - 1) =
      ℓ⁻¹ * (ℓ * upperShortShellVariance ε (u - 1)) := by
        field_simp [hℓ.ne']
    _ ≤ ℓ⁻¹ *
      ((1 - 4 * ε) * ∫ a : ℝ in Ioi 0, γ a) :=
        mul_le_mul_of_nonneg_left hmain
          (inv_pos.mpr hℓ).le
    _ = (1 - 4 * ε) * upperGammaVariance ℓ (1 + u) := by
      unfold upperGammaVariance
      try dsimp [γ, η]
      ring

theorem upperFirstBranch_saddleSourceGaussianVariance_lower_bound
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a) :
    4 * ε * upperGammaVariance ℓ (1 + u) ≤
      saddleSourceGaussianVariance ε ℓ u := by
  have hshort := upperFirstBranch_shortVariance_le_gamma
    hε hεsmall hℓ hulower huupper horder hmargin
  have hpositive :=
    saddleSourcePositiveShellVariance_nonneg ε (u - 1)
  unfold saddleSourceGaussianVariance
    upperSaddleVariance upperNetShellVariance
  have hη : 2 + (u - 1) = 1 + u := by ring
  rw [hη]
  nlinarith

theorem eventually_saddleSourceGaussianVariance_firstBranch_pos :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ ℓ : ℝ, 0 < ℓ →
        ∀ u : ℝ, -1 < u → u ≤ 1 + ε / 2 →
          0 < saddleSourceGaussianVariance ε ℓ u := by
  have hsmall :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 / 4 := by
    have htendsto : Tendsto (fun ε : ℝ => ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards
      [htendsto.eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with ε hε
    exact hε.le
  filter_upwards [self_mem_nhdsWithin, hsmall,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_upper_shortMargin_positive]
    with ε hε hεsmall horder hmargin
  change 0 < ε at hε
  intro ℓ hℓ u hulower huupper
  have hη : 0 < 1 + u := by linarith
  have hgamma :=
    (upperGammaVariance_bounds hℓ hη).1
  have hgammaPos : 0 < upperGammaVariance ℓ (1 + u) :=
    (show 0 < 1 / (2 * (1 + u)) by positivity).trans_le hgamma
  have hbound :=
    upperFirstBranch_saddleSourceGaussianVariance_lower_bound
      hε hεsmall hℓ hulower huupper horder
      (fun a ha =>
        (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans
          (hmargin a ha))
  exact (mul_pos (by positivity : 0 < 4 * ε)
    hgammaPos).trans_le hbound

theorem saddleSourceCenteredPlusIntegrand_sourcePointwise
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ) (hu : -1 < u)
    (v T : ℝ) :
    saddleMellinInversePower (Real.exp v)
        (saddleSourceMellinContour ℓ u T) *
      plusSaddleMellinData ε ℓ
        (saddleSourceMellinContour ℓ u T) =
    ((Real.exp (-(ℓ * (1 + u) * v)) *
        saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
      saddleSourceCenteredPlusIntegrand ε ℓ u v T := by
  rw [saddleSourceContour_inversePower_exp,
    plusSaddleMellinData,
    saddleSourceMellinContour_shellArgument hℓ,
    saddleSourceContour_envelope_eq_scale_mul_normalized
      hℓ hu T]
  unfold saddleSourceCenteredPlusIntegrand
    saddleSourceCenteredEnvelope
  push_cast
  ring

theorem saddleSourceCenteredMinusIntegrand_sourcePointwise
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ) (hu : -1 < u)
    (v T : ℝ) :
    saddleMellinInversePower (Real.exp v)
        (saddleSourceMellinContour ℓ u T) *
      minusSaddleMellinData ε ℓ
        (saddleSourceMellinContour ℓ u T) =
    ((Real.exp (-(ℓ * (1 + u) * v)) *
        saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ) *
      saddleSourceCenteredMinusIntegrand ε ℓ u v T := by
  rw [saddleSourceContour_inversePower_exp,
    minusSaddleMellinData,
    saddleSourceMellinContour_shellArgument hℓ,
    saddleSourceContour_envelope_eq_scale_mul_normalized
      hℓ hu T]
  unfold saddleSourceCenteredMinusIntegrand
    saddleSourceCenteredEnvelope
  push_cast
  ring

theorem saddleSourceCenteredPlusIntegrand_integrable
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (v : ℝ) :
    Integrable (saddleSourceCenteredPlusIntegrand ε ℓ u v) := by
  let a : ℝ := ℓ * (1 + u)
  let c : ℂ :=
    ((Real.exp (-(ℓ * (1 + u) * v)) *
      saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ)
  have ha : 0 < a := by
    try dsimp [a]
    have : 0 < 1 + u := by linarith
    positivity
  have hline :=
    plusSaddleMellinData_shiftedLine_weighted_integrable
      (a := a) (r := Real.exp v)
      hε hℓ horder
      (fun n => saddlePositiveContour_ne_pole ha n)
      (Real.exp_pos v)
  have hcomp := hline.comp_mul_left'
    (neg_ne_zero.mpr hℓ.ne')
  have hcontour : Integrable (fun T : ℝ =>
      saddleMellinInversePower (Real.exp v)
          (saddleSourceMellinContour ℓ u T) *
        plusSaddleMellinData ε ℓ
          (saddleSourceMellinContour ℓ u T)) := by
    apply hcomp.congr
    filter_upwards [] with T
    have harg :
        (a : ℂ) + (((-ℓ) * T : ℝ) : ℂ) * Complex.I =
          saddleSourceMellinContour ℓ u T := by
      try dsimp [a]
      unfold saddleSourceMellinContour
      push_cast
      ring
    rw [harg]
  have hscaled : Integrable
      (fun T : ℝ => c *
        saddleSourceCenteredPlusIntegrand ε ℓ u v T) := by
    apply hcontour.congr
    filter_upwards [] with T
    exact saddleSourceCenteredPlusIntegrand_sourcePointwise
      hℓ hu v T
  have hc : c ≠ 0 := by
    try dsimp [c]
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (Real.exp_pos _)
      (saddleSourceContourEnvelopeScale_pos
        (ε := ε) hℓ hu)).ne'
  have hinverse := hscaled.const_mul c⁻¹
  apply hinverse.congr
  filter_upwards [] with T
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem saddleSourceCenteredMinusIntegrand_integrable
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (v : ℝ) :
    Integrable (saddleSourceCenteredMinusIntegrand ε ℓ u v) := by
  let a : ℝ := ℓ * (1 + u)
  let c : ℂ :=
    ((Real.exp (-(ℓ * (1 + u) * v)) *
      saddleSourceContourEnvelopeScale ε ℓ u : ℝ) : ℂ)
  have ha : 0 < a := by
    try dsimp [a]
    have : 0 < 1 + u := by linarith
    positivity
  have hline :=
    minusSaddleMellinData_shiftedLine_weighted_integrable
      (a := a) (r := Real.exp v)
      hε hℓ horder
      (fun n => saddlePositiveContour_ne_pole ha n)
      (Real.exp_pos v)
  have hcomp := hline.comp_mul_left'
    (neg_ne_zero.mpr hℓ.ne')
  have hcontour : Integrable (fun T : ℝ =>
      saddleMellinInversePower (Real.exp v)
          (saddleSourceMellinContour ℓ u T) *
        minusSaddleMellinData ε ℓ
          (saddleSourceMellinContour ℓ u T)) := by
    apply hcomp.congr
    filter_upwards [] with T
    have harg :
        (a : ℂ) + (((-ℓ) * T : ℝ) : ℂ) * Complex.I =
          saddleSourceMellinContour ℓ u T := by
      try dsimp [a]
      unfold saddleSourceMellinContour
      push_cast
      ring
    rw [harg]
  have hscaled : Integrable
      (fun T : ℝ => c *
        saddleSourceCenteredMinusIntegrand ε ℓ u v T) := by
    apply hcontour.congr
    filter_upwards [] with T
    exact saddleSourceCenteredMinusIntegrand_sourcePointwise
      hℓ hu v T
  have hc : c ≠ 0 := by
    try dsimp [c]
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (Real.exp_pos _)
      (saddleSourceContourEnvelopeScale_pos
        (ε := ε) hℓ hu)).ne'
  have hinverse := hscaled.const_mul c⁻¹
  apply hinverse.congr
  filter_upwards [] with T
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

def upperImaginaryExp (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ))

theorem upperImaginaryExp_hasDerivAt (x : ℝ) :
    HasDerivAt upperImaginaryExp
      (Complex.I * upperImaginaryExp x) x := by
  have hreal :
      HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
    simpa using! Complex.ofRealCLM.hasDerivAt
  have hlinear :
      HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ))
        Complex.I x := by
    convert! hreal.const_mul Complex.I using 1
    all_goals simp
  convert! hlinear.cexp using 1
  all_goals simp [upperImaginaryExp, mul_comm]

theorem upperImaginaryExp_iteratedDeriv
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n upperImaginaryExp x =
      Complex.I ^ n * upperImaginaryExp x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have heq :
          iteratedDeriv n upperImaginaryExp =
            fun t : ℝ => Complex.I ^ n * upperImaginaryExp t := by
        funext t
        exact ih t
      rw [heq]
      have hderiv :=
        (upperImaginaryExp_hasDerivAt x).const_mul
          (Complex.I ^ n)
      rw [hderiv.deriv]
      rw [pow_succ]
      ring

theorem upperImaginaryExp_norm (x : ℝ) :
    ‖upperImaginaryExp x‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal x

theorem upperImaginaryExp_contDiff :
    ContDiff ℝ (⊤ : WithTop ℕ∞) upperImaginaryExp := by
  unfold upperImaginaryExp
  have hreal :
      ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun x : ℝ => (x : ℂ)) :=
    Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul hreal).cexp

theorem upperImaginaryExp_iteratedDeriv_norm
    (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n upperImaginaryExp x‖ = 1 := by
  rw [upperImaginaryExp_iteratedDeriv,
    norm_mul, norm_pow, upperImaginaryExp_norm]
  simp

theorem upperImaginaryExp_iteratedDerivWithin_Icc
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (n : ℕ) :
    iteratedDerivWithin n upperImaginaryExp (Icc a b) x =
      Complex.I ^ n * upperImaginaryExp x := by
  have hdiff :
      ContDiffAt ℝ (n : WithTop ℕ∞)
        upperImaginaryExp x :=
    upperImaginaryExp_contDiff.contDiffAt.of_le le_top
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc hab) hdiff hx,
    upperImaginaryExp_iteratedDeriv]

theorem upperImaginaryExp_taylorWithinEval_two
    {x : ℝ} (hx : 0 < x) :
    taylorWithinEval upperImaginaryExp 2
      (Icc (0 : ℝ) x) 0 x =
        1 + Complex.I * (x : ℂ) -
          ((x ^ 2 / 2 : ℝ) : ℂ) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) x :=
    ⟨le_rfl, hx.le⟩
  rw [show (2 : ℕ) = 1 + 1 by norm_num,
    taylorWithinEval_succ,
    taylorWithinEval_succ,
    taylor_within_zero_eval,
    upperImaginaryExp_iteratedDerivWithin_Icc hx hzero 1,
    upperImaginaryExp_iteratedDerivWithin_Icc hx hzero 2]
  simp [upperImaginaryExp, Complex.real_smul]
  ring

theorem upperImaginaryExp_cubicIntegral_norm_le
    {x : ℝ} (hx : 0 ≤ x) :
    ‖∫ t in (0 : ℝ)..x,
        ((x - t) ^ 2 / 2 : ℝ) •
          iteratedDeriv 3 upperImaginaryExp t‖ ≤
      x ^ 3 / 6 := by
  have hcont :
      Continuous (fun t : ℝ => (x - t) ^ 2 / 2) := by
    fun_prop
  have hint :
      IntervalIntegrable
        (fun t : ℝ => (x - t) ^ 2 / 2)
        volume 0 x := hcont.intervalIntegrable 0 x
  have hnorm :
      ‖∫ t in (0 : ℝ)..x,
          ((x - t) ^ 2 / 2 : ℝ) •
            iteratedDeriv 3 upperImaginaryExp t‖ ≤
        ∫ t in (0 : ℝ)..x, (x - t) ^ 2 / 2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hx
    · filter_upwards [] with t ht
      rw [norm_smul, Real.norm_eq_abs,
        upperImaginaryExp_iteratedDeriv_norm, mul_one,
        abs_of_nonneg (by positivity)]
    · exact hint
  have hprimitive (t : ℝ) :
      HasDerivAt (fun z : ℝ => -(x - z) ^ 3 / 6)
        ((x - t) ^ 2 / 2) t := by
    convert! (((hasDerivAt_const t x).sub
      (hasDerivAt_id t)).pow 3).neg.div_const 6 using 1
    all_goals
      simp [Pi.sub_apply, id]
      ring
  calc
    ‖∫ t in (0 : ℝ)..x,
        ((x - t) ^ 2 / 2 : ℝ) •
          iteratedDeriv 3 upperImaginaryExp t‖ ≤
      ∫ t in (0 : ℝ)..x, (x - t) ^ 2 / 2 := hnorm
    _ = x ^ 3 / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hprimitive t) hint]
      ring

theorem upperImaginaryExp_neg (x : ℝ) :
    upperImaginaryExp (-x) =
      starRingEnd ℂ (upperImaginaryExp x) := by
  apply Complex.ext <;>
    simp [upperImaginaryExp, Complex.exp_re, Complex.exp_im,
      Real.cos_neg, Real.sin_neg]

theorem upperImaginaryExp_quadratic_remainder_norm_le_of_nonneg
    {x : ℝ} (hx : 0 ≤ x) :
    ‖upperImaginaryExp x - 1 -
        Complex.I * (x : ℂ) +
          ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      x ^ 3 / 6 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [upperImaginaryExp]
  have hcont :
      ContDiffOn ℝ (3 : ℕ)
        upperImaginaryExp (Set.uIcc 0 x) :=
    (upperImaginaryExp_contDiff.of_le
      (by simp : (3 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  have htaylor :=
    taylor_integral_remainder
      (f := upperImaginaryExp) (x := x)
      (x₀ := 0) (n := 2) hcont
  rw [Set.uIcc_of_le hx,
    upperImaginaryExp_taylorWithinEval_two hxpos]
    at htaylor
  have hremainder :
      upperImaginaryExp x - 1 -
          Complex.I * (x : ℂ) +
            ((x ^ 2 / 2 : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..x,
          ((x - t) ^ 2 / 2 : ℝ) •
            iteratedDeriv 3 upperImaginaryExp t := by
    calc
      upperImaginaryExp x - 1 -
          Complex.I * (x : ℂ) +
            ((x ^ 2 / 2 : ℝ) : ℂ) =
          upperImaginaryExp x -
            (1 + Complex.I * (x : ℂ) -
              ((x ^ 2 / 2 : ℝ) : ℂ)) := by ring
      _ = ∫ t in (0 : ℝ)..x,
          ((x - t) ^ 2 / (Nat.factorial 2 : ℝ)) •
            iteratedDerivWithin 3 upperImaginaryExp
              (Icc (0 : ℝ) x) t := htaylor
      _ = ∫ t in (0 : ℝ)..x,
          ((x - t) ^ 2 / 2 : ℝ) •
            iteratedDeriv 3 upperImaginaryExp t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        change
          ((x - t) ^ 2 / (Nat.factorial 2 : ℝ)) •
              iteratedDerivWithin 3 upperImaginaryExp
                (Icc (0 : ℝ) x) t =
            ((x - t) ^ 2 / 2 : ℝ) •
              iteratedDeriv 3 upperImaginaryExp t
        rw [upperImaginaryExp_iteratedDerivWithin_Icc
          hxpos ht 3,
          ← upperImaginaryExp_iteratedDeriv 3 t]
        norm_num
  rw [hremainder]
  exact upperImaginaryExp_cubicIntegral_norm_le hx

theorem upperImaginaryExp_quadratic_remainder_norm_le
    (x : ℝ) :
    ‖upperImaginaryExp x - 1 -
        Complex.I * (x : ℂ) +
          ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      |x| ^ 3 / 6 := by
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using!
      upperImaginaryExp_quadratic_remainder_norm_le_of_nonneg hx
  · have hxnegative : x < 0 := lt_of_not_ge hx
    have hf :
        upperImaginaryExp x =
          starRingEnd ℂ (upperImaginaryExp (-x)) := by
      simpa using! upperImaginaryExp_neg (-x)
    have hconj :
        upperImaginaryExp x - 1 -
            Complex.I * (x : ℂ) +
              ((x ^ 2 / 2 : ℝ) : ℂ) =
          starRingEnd ℂ
            (upperImaginaryExp (-x) - 1 -
              Complex.I * ((-x : ℝ) : ℂ) +
                (((-x) ^ 2 / 2 : ℝ) : ℂ)) := by
      have htwo : starRingEnd ℂ (2 : ℂ) = 2 := by
        simpa using! Complex.conj_ofReal (2 : ℝ)
      rw [hf]
      simp [htwo]
      ring
    calc
      ‖upperImaginaryExp x - 1 -
          Complex.I * (x : ℂ) +
            ((x ^ 2 / 2 : ℝ) : ℂ)‖ =
        ‖upperImaginaryExp (-x) - 1 -
          Complex.I * ((-x : ℝ) : ℂ) +
            (((-x) ^ 2 / 2 : ℝ) : ℂ)‖ := by
          rw [hconj, Complex.norm_conj]
      _ ≤ (-x) ^ 3 / 6 :=
        upperImaginaryExp_quadratic_remainder_norm_le_of_nonneg
          (by linarith)
      _ = |x| ^ 3 / 6 := by
        rw [abs_of_neg hxnegative]

def upperGammaCenteredKernel
    (ℓ η T a : ℝ) : ℂ :=
  (upperImaginaryExp (a * T) - 1 -
    Complex.I * ((a * T : ℝ) : ℂ)) *
      (upperGammaMeasureDensity ℓ η a : ℂ)

def upperGammaCenteredPhase
    (ℓ η T : ℝ) : ℂ :=
  ∫ a : ℝ in Ioi 0, upperGammaCenteredKernel ℓ η T a

end

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

theorem saddleSourceShiftedCosine_eq_imaginaryExponentials
    (a u T : ℝ) :
    Complex.cos
        ((a : ℂ) * ((T : ℂ) + Complex.I * (u : ℂ))) =
      ((Real.exp (-(u * a)) / 2 : ℝ) : ℂ) *
          upperImaginaryExp (a * T) +
        ((Real.exp (u * a) / 2 : ℝ) : ℂ) *
          upperImaginaryExp (-(a * T)) := by
  have hfirst :
      Complex.exp
          (((a : ℂ) *
            ((T : ℂ) + Complex.I * (u : ℂ))) * Complex.I) =
        (Real.exp (-(u * a)) : ℂ) *
          upperImaginaryExp (a * T) := by
    unfold upperImaginaryExp
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hsecond :
      Complex.exp
          (-((a : ℂ) *
            ((T : ℂ) + Complex.I * (u : ℂ))) * Complex.I) =
        (Real.exp (u * a) : ℂ) *
          upperImaginaryExp (-(a * T)) := by
    unfold upperImaginaryExp
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  unfold Complex.cos
  rw [hfirst, hsecond]
  push_cast
  ring

def saddleSourceCosineQuadraticRemainder
    (a u T : ℝ) : ℂ :=
  Complex.cos
      ((a : ℂ) * ((T : ℂ) + Complex.I * (u : ℂ))) -
    (Real.cosh (u * a) : ℂ) +
    Complex.I * ((a * T * Real.sinh (u * a) : ℝ) : ℂ) +
    ((a ^ 2 * T ^ 2 / 2 * Real.cosh (u * a) : ℝ) : ℂ)

theorem saddleSourceCosineQuadraticRemainder_eq
    (a u T : ℝ) :
    saddleSourceCosineQuadraticRemainder a u T =
      ((Real.exp (-(u * a)) / 2 : ℝ) : ℂ) *
        (upperImaginaryExp (a * T) - 1 -
          Complex.I * ((a * T : ℝ) : ℂ) +
            (((a * T) ^ 2 / 2 : ℝ) : ℂ)) +
      ((Real.exp (u * a) / 2 : ℝ) : ℂ) *
        (upperImaginaryExp (-(a * T)) - 1 -
          Complex.I * ((-(a * T) : ℝ) : ℂ) +
            (((-(a * T)) ^ 2 / 2 : ℝ) : ℂ)) := by
  unfold saddleSourceCosineQuadraticRemainder
  rw [saddleSourceShiftedCosine_eq_imaginaryExponentials,
    Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

theorem saddleSourceCosineQuadraticRemainder_norm_le
    (a u T : ℝ) :
    ‖saddleSourceCosineQuadraticRemainder a u T‖ ≤
      Real.cosh (u * a) * |a * T| ^ 3 / 6 := by
  rw [saddleSourceCosineQuadraticRemainder_eq]
  have hfirst := upperImaginaryExp_quadratic_remainder_norm_le
    (a * T)
  have hsecond := upperImaginaryExp_quadratic_remainder_norm_le
    (-(a * T))
  have hwfirst : 0 ≤ Real.exp (-(u * a)) / 2 := by
    positivity
  have hwsecond : 0 ≤ Real.exp (u * a) / 2 := by
    positivity
  calc
    ‖((Real.exp (-(u * a)) / 2 : ℝ) : ℂ) *
          (upperImaginaryExp (a * T) - 1 -
            Complex.I * ((a * T : ℝ) : ℂ) +
              (((a * T) ^ 2 / 2 : ℝ) : ℂ)) +
        ((Real.exp (u * a) / 2 : ℝ) : ℂ) *
          (upperImaginaryExp (-(a * T)) - 1 -
            Complex.I * ((-(a * T) : ℝ) : ℂ) +
              (((-(a * T)) ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      ‖((Real.exp (-(u * a)) / 2 : ℝ) : ℂ) *
          (upperImaginaryExp (a * T) - 1 -
            Complex.I * ((a * T : ℝ) : ℂ) +
              (((a * T) ^ 2 / 2 : ℝ) : ℂ))‖ +
        ‖((Real.exp (u * a) / 2 : ℝ) : ℂ) *
          (upperImaginaryExp (-(a * T)) - 1 -
            Complex.I * ((-(a * T) : ℝ) : ℂ) +
              (((-(a * T)) ^ 2 / 2 : ℝ) : ℂ))‖ :=
        norm_add_le _ _
    _ = (Real.exp (-(u * a)) / 2) *
          ‖upperImaginaryExp (a * T) - 1 -
            Complex.I * ((a * T : ℝ) : ℂ) +
              (((a * T) ^ 2 / 2 : ℝ) : ℂ)‖ +
        (Real.exp (u * a) / 2) *
          ‖upperImaginaryExp (-(a * T)) - 1 -
            Complex.I * ((-(a * T) : ℝ) : ℂ) +
              (((-(a * T)) ^ 2 / 2 : ℝ) : ℂ)‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hwfirst, abs_of_nonneg hwsecond]
    _ ≤ (Real.exp (-(u * a)) / 2) *
          (|a * T| ^ 3 / 6) +
        (Real.exp (u * a) / 2) *
          (|a * T| ^ 3 / 6) := by
        have hsecond' :
            ‖upperImaginaryExp (-(a * T)) - 1 -
              Complex.I * ((-(a * T) : ℝ) : ℂ) +
                (((-(a * T)) ^ 2 / 2 : ℝ) : ℂ)‖ ≤
              |a * T| ^ 3 / 6 := by
          simpa [abs_neg] using! hsecond
        gcongr
    _ = Real.cosh (u * a) * |a * T| ^ 3 / 6 := by
      rw [Real.cosh_eq]
      ring

theorem saddleSourceWeightedCosineQuadraticRemainder_norm_le
    (w : ℝ → ℝ) {b c : ℝ}
    (hbc : b ≤ c)
    (hb : 0 ≤ b)
    (hw : ContinuousOn w (Icc b c))
    (hwnonneg : ∀ a ∈ Icc b c, 0 ≤ w a)
    (u T : ℝ) :
    ‖∫ a in b..c,
        (w a : ℂ) * saddleSourceCosineQuadraticRemainder a u T‖ ≤
      (|T| ^ 3 / 6) *
        ∫ a in b..c,
          w a * a ^ 3 * Real.cosh (u * a) := by
  let g : ℝ → ℝ := fun a =>
    (|T| ^ 3 / 6) *
      (w a * a ^ 3 * Real.cosh (u * a))
  have hbase : ContinuousOn
      (fun a : ℝ => w a * a ^ 3 * Real.cosh (u * a))
      (Icc b c) :=
    (hw.mul (continuous_id.pow 3).continuousOn).mul
      (by fun_prop)
  have hg : IntervalIntegrable g volume b c := by
    try dsimp [g]
    exact (continuousOn_const.mul hbase).intervalIntegrable_of_Icc
      hbc
  have hpoint (a : ℝ) (ha : a ∈ Ioc b c) :
      ‖(w a : ℂ) *
          saddleSourceCosineQuadraticRemainder a u T‖ ≤
        g a := by
    have hmem : a ∈ Icc b c := ⟨ha.1.le, ha.2⟩
    have hwa : 0 ≤ w a := hwnonneg a hmem
    have haa : 0 ≤ a := hb.trans ha.1.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hwa]
    calc
      w a * ‖saddleSourceCosineQuadraticRemainder a u T‖ ≤
        w a *
          (Real.cosh (u * a) * |a * T| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left
              (saddleSourceCosineQuadraticRemainder_norm_le
                a u T)
              hwa
      _ = g a := by
        try dsimp [g]
        rw [abs_mul, abs_of_nonneg haa]
        ring
  calc
    ‖∫ a in b..c,
        (w a : ℂ) *
          saddleSourceCosineQuadraticRemainder a u T‖ ≤
      ∫ a in b..c, g a := by
        apply intervalIntegral.norm_integral_le_of_norm_le
          hbc _ hg
        filter_upwards [] with a ha
        exact hpoint a ha
    _ = (|T| ^ 3 / 6) *
      ∫ a in b..c,
        w a * a ^ 3 * Real.cosh (u * a) := by
        try dsimp [g]
        rw [intervalIntegral.integral_const_mul]

theorem saddleSourcePositiveShellQuadraticRemainder_norm_le
    {ε : ℝ} (hε : 0 < ε)
    (u T : ℝ) :
    ‖∫ a in shellLocation ε..shellLocation ε + 1,
        (positiveShellDensity ε a : ℂ) *
          saddleSourceCosineQuadraticRemainder a u T‖ ≤
      (|T| ^ 3 / 6) *
        upperPositiveShellThirdMoment ε (u - 1) := by
  have hB : 0 ≤ shellLocation ε := by
    unfold shellLocation
    positivity
  have hbound :=
    saddleSourceWeightedCosineQuadraticRemainder_norm_le
      (positiveShellDensity ε)
      (show shellLocation ε ≤ shellLocation ε + 1 by linarith)
      hB
      (positiveShellDensity_continuous ε).continuousOn
      (fun a ha => by
        unfold positiveShellDensity
        exact div_nonneg (shellWeight_pos ε).le
          (Real.cosh_pos a).le)
      u T
  unfold upperPositiveShellThirdMoment
  rw [show 1 + (u - 1) = u by ring]
  exact hbound

theorem saddleSourceShortShellQuadraticRemainder_norm_le
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (u T : ℝ) :
    ‖∫ a in shortCutoff ε..shortEndpoint ε,
        (shortShellDensity ε a : ℂ) *
          saddleSourceCosineQuadraticRemainder a u T‖ ≤
      (|T| ^ 3 / 6) *
        upperShortShellThirdMoment ε (u - 1) := by
  have ha₀ : 0 ≤ shortCutoff ε := by
    unfold shortCutoff
    positivity
  have hnegative :
      ContinuousOn (fun a : ℝ => -shortShellDensity ε a)
        (Icc (shortCutoff ε) (shortEndpoint ε)) :=
    (shortShellDensity_continuousOn_support hε).neg
  have hnonnegative (a : ℝ)
      (ha : a ∈ Icc (shortCutoff ε) (shortEndpoint ε)) :
      0 ≤ -shortShellDensity ε a := by
    have hapos : 0 < a := by
      have : 0 < shortCutoff ε := by
        unfold shortCutoff
        positivity
      exact this.trans_le ha.1
    unfold shortShellDensity
    have hm : 0 ≤ shortMargin ε a := hmargin a ha
    have hd : 0 < 2 * a ^ 2 * Real.cosh a := by
      positivity
    simpa using!
      div_nonneg
        (mul_nonneg hm (Real.exp_pos _).le)
        hd.le
  have hbound :=
    saddleSourceWeightedCosineQuadraticRemainder_norm_le
      (fun a : ℝ => -shortShellDensity ε a)
      horder ha₀ hnegative hnonnegative u T
  have hnorm :
      ‖∫ a in shortCutoff ε..shortEndpoint ε,
          (shortShellDensity ε a : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T‖ =
      ‖∫ a in shortCutoff ε..shortEndpoint ε,
          ((-shortShellDensity ε a : ℝ) : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T‖ := by
    have heq :
        (∫ a in shortCutoff ε..shortEndpoint ε,
          ((-shortShellDensity ε a : ℝ) : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T) =
        -(∫ a in shortCutoff ε..shortEndpoint ε,
          (shortShellDensity ε a : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro a ha
      push_cast
      ring
    rw [heq, norm_neg]
  rw [hnorm]
  unfold upperShortShellThirdMoment
  rw [show 1 + (u - 1) = u by ring]
  exact hbound

theorem saddleSourceWeightedCosineQuadraticRemainder_integral_eq
    (w : ℝ → ℝ) {b c : ℝ}
    (hbc : b ≤ c)
    (hw : ContinuousOn w (Icc b c))
    (u T : ℝ) :
    (∫ a in b..c,
      (w a : ℂ) * saddleSourceCosineQuadraticRemainder a u T) =
      (∫ a in b..c,
        (w a : ℂ) *
          (Complex.cos
            ((a : ℂ) *
              ((T : ℂ) + Complex.I * (u : ℂ))) - 1)) -
        (∫ a in b..c,
          (w a : ℂ) *
            ((Real.cosh (u * a) : ℂ) - 1)) +
        Complex.I *
          ((T * ∫ a in b..c,
            w a * a * Real.sinh (u * a) : ℝ) : ℂ) +
        ((T ^ 2 / 2 * ∫ a in b..c,
          w a * a ^ 2 * Real.cosh (u * a) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun a =>
    (w a : ℂ) *
      (Complex.cos
        ((a : ℂ) *
          ((T : ℂ) + Complex.I * (u : ℂ))) - 1)
  let H : ℝ → ℝ := fun a =>
    w a * (Real.cosh (u * a) - 1)
  let L : ℝ → ℝ := fun a =>
    w a * a * Real.sinh (u * a)
  let V : ℝ → ℝ := fun a =>
    w a * a ^ 2 * Real.cosh (u * a)
  have hwc : ContinuousOn (fun a : ℝ => (w a : ℂ))
      (Icc b c) :=
    Complex.ofRealCLM.continuous.comp_continuousOn hw
  have hkernel : Continuous (fun a : ℝ =>
      Complex.cos
        ((a : ℂ) *
          ((T : ℂ) + Complex.I * (u : ℂ))) - 1) := by
    fun_prop
  have hF : IntervalIntegrable F volume b c :=
    (hwc.mul hkernel.continuousOn).intervalIntegrable_of_Icc
      hbc
  have hHreal : ContinuousOn H (Icc b c) := by
    try dsimp [H]
    exact hw.mul (by fun_prop)
  have hLreal : ContinuousOn L (Icc b c) := by
    try dsimp [L]
    exact (hw.mul continuous_id.continuousOn).mul
      (by fun_prop)
  have hVreal : ContinuousOn V (Icc b c) := by
    try dsimp [V]
    exact (hw.mul (continuous_id.pow 2).continuousOn).mul
      (by fun_prop)
  have hH : IntervalIntegrable
      (fun a : ℝ => (H a : ℂ)) volume b c :=
    (Complex.ofRealCLM.continuous.comp_continuousOn
      hHreal).intervalIntegrable_of_Icc hbc
  have hL : IntervalIntegrable
      (fun a : ℝ => (L a : ℂ)) volume b c :=
    (Complex.ofRealCLM.continuous.comp_continuousOn
      hLreal).intervalIntegrable_of_Icc hbc
  have hV : IntervalIntegrable
      (fun a : ℝ => (V a : ℂ)) volume b c :=
    (Complex.ofRealCLM.continuous.comp_continuousOn
      hVreal).intervalIntegrable_of_Icc hbc
  have hlinear := hL.const_mul
    (Complex.I * (T : ℂ))
  have hquadratic := hV.const_mul
    (((T ^ 2 / 2 : ℝ) : ℂ))
  have hHcomplex :
      (∫ a in b..c, (H a : ℂ)) =
        ∫ a in b..c,
          (w a : ℂ) * ((Real.cosh (u * a) : ℂ) - 1) := by
    apply intervalIntegral.integral_congr
    intro a ha
    try dsimp [H]
    push_cast
    ring
  calc
    (∫ a in b..c,
      (w a : ℂ) *
        saddleSourceCosineQuadraticRemainder a u T) =
      ∫ a in b..c,
        (F a - (H a : ℂ) +
          (Complex.I * (T : ℂ)) * (L a : ℂ) +
          ((T ^ 2 / 2 : ℝ) : ℂ) * (V a : ℂ)) := by
        apply intervalIntegral.integral_congr
        intro a ha
        try dsimp [F, H, L, V]
        unfold saddleSourceCosineQuadraticRemainder
        push_cast
        ring
    _ = ((∫ a in b..c, F a) -
          (∫ a in b..c, (H a : ℂ)) +
            (Complex.I * (T : ℂ)) *
              (∫ a in b..c, (L a : ℂ))) +
          ((T ^ 2 / 2 : ℝ) : ℂ) *
            (∫ a in b..c, (V a : ℂ)) := by
        rw [intervalIntegral.integral_add
          ((hF.sub hH).add hlinear) hquadratic]
        rw [intervalIntegral.integral_add
          (hF.sub hH) hlinear]
        rw [intervalIntegral.integral_sub hF hH]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    _ = _ := by
        rw [hHcomplex]
        conv_lhs =>
          rw [intervalIntegral.integral_ofReal,
            intervalIntegral.integral_ofReal]
        try dsimp only [F, L, V]
        simp only [Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_pow, Complex.ofReal_ofNat]
        ring

def saddleSourceShellCenteredPhase
    (ε ℓ u T : ℝ) : ℂ :=
  (ℓ : ℂ) *
    (mellinShellPhase ε
        ((T : ℂ) + Complex.I * (u : ℂ)) -
      (realHyperbolicShellPhase ε u : ℂ) +
      Complex.I *
        ((T * saddleSourceShellDerivative ε u : ℝ) : ℂ))

def saddleSourceShellQuadraticRemainder
    (ε u T : ℝ) : ℂ :=
  (∫ a in shortCutoff ε..shortEndpoint ε,
    (shortShellDensity ε a : ℂ) *
      saddleSourceCosineQuadraticRemainder a u T) +
  (∫ a in shellLocation ε..shellLocation ε + 1,
    (positiveShellDensity ε a : ℂ) *
      saddleSourceCosineQuadraticRemainder a u T)

theorem saddleSourceShellQuadraticRemainder_eq
    {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (u T : ℝ) :
    saddleSourceShellQuadraticRemainder ε u T =
      mellinShellPhase ε
          ((T : ℂ) + Complex.I * (u : ℂ)) -
        (realHyperbolicShellPhase ε u : ℂ) +
        Complex.I *
          ((T * saddleSourceShellDerivative ε u : ℝ) : ℂ) +
        ((T ^ 2 / 2 *
          upperNetShellVariance ε (u - 1) : ℝ) : ℂ) := by
  let Fs : ℂ :=
    ∫ a in shortCutoff ε..shortEndpoint ε,
      (shortShellDensity ε a : ℂ) *
        (Complex.cos
          ((a : ℂ) *
            ((T : ℂ) + Complex.I * (u : ℂ))) - 1)
  let Fp : ℂ :=
    ∫ a in shellLocation ε..shellLocation ε + 1,
      (positiveShellDensity ε a : ℂ) *
        (Complex.cos
          ((a : ℂ) *
            ((T : ℂ) + Complex.I * (u : ℂ))) - 1)
  let Hs : ℂ :=
    ∫ a in shortCutoff ε..shortEndpoint ε,
      (shortShellDensity ε a : ℂ) *
        ((Real.cosh (u * a) : ℂ) - 1)
  let Hp : ℂ :=
    ∫ a in shellLocation ε..shellLocation ε + 1,
      (positiveShellDensity ε a : ℂ) *
        ((Real.cosh (u * a) : ℂ) - 1)
  let Ls : ℝ :=
    ∫ a in shortCutoff ε..shortEndpoint ε,
      shortShellDensity ε a * a * Real.sinh (u * a)
  let Lp : ℝ :=
    ∫ a in shellLocation ε..shellLocation ε + 1,
      positiveShellDensity ε a * a * Real.sinh (u * a)
  let Vs : ℝ := upperShortShellVariance ε (u - 1)
  let Vp : ℝ := upperPositiveShellVariance ε (u - 1)
  have hshort :=
    saddleSourceWeightedCosineQuadraticRemainder_integral_eq
      (shortShellDensity ε) horder
      (shortShellDensity_continuousOn_support hε) u T
  have hpositive :=
    saddleSourceWeightedCosineQuadraticRemainder_integral_eq
      (positiveShellDensity ε)
      (show shellLocation ε ≤ shellLocation ε + 1 by
        linarith)
      (positiveShellDensity_continuous ε).continuousOn u T
  have hvariance :
      (∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * a ^ 2 *
          Real.cosh (u * a)) =
      -Vs := by
    change
      (∫ a in shortCutoff ε..shortEndpoint ε,
        shortShellDensity ε a * a ^ 2 *
          Real.cosh (u * a)) =
        -(∫ a in shortCutoff ε..shortEndpoint ε,
          (-shortShellDensity ε a) * a ^ 2 *
            Real.cosh ((1 + (u - 1)) * a))
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro a ha
    ring_nf
  have hpositivevariance :
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * a ^ 2 *
          Real.cosh (u * a)) =
      Vp := by
    change
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * a ^ 2 *
          Real.cosh (u * a)) =
      (∫ a in shellLocation ε..shellLocation ε + 1,
        positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + (u - 1)) * a))
    apply intervalIntegral.integral_congr
    intro a ha
    ring_nf
  have hhyperbolic :
      (realHyperbolicShellPhase ε u : ℂ) = Hs + Hp := by
    rw [← mellinShellPhase_imaginary]
    unfold mellinShellPhase
    refine congrArg₂ (· + ·) ?_ ?_
    · apply intervalIntegral.integral_congr
      intro a ha
      change
        (shortShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) *
            (Complex.I * (u : ℂ))) - 1) =
          (shortShellDensity ε a : ℂ) *
            ((Real.cosh (u * a) : ℂ) - 1)
      have harg :
          (a : ℂ) * (Complex.I * (u : ℂ)) =
            ((u * a : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.cos_mul_I,
        ← Complex.ofReal_cosh]
    · apply intervalIntegral.integral_congr
      intro a ha
      change
        (positiveShellDensity ε a : ℂ) *
          (Complex.cos ((a : ℂ) *
            (Complex.I * (u : ℂ))) - 1) =
          (positiveShellDensity ε a : ℂ) *
            ((Real.cosh (u * a) : ℂ) - 1)
      have harg :
          (a : ℂ) * (Complex.I * (u : ℂ)) =
            ((u * a : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.cos_mul_I,
        ← Complex.ofReal_cosh]
  have hs :
      (∫ a in shortCutoff ε..shortEndpoint ε,
        (shortShellDensity ε a : ℂ) *
          saddleSourceCosineQuadraticRemainder a u T) =
        Fs - Hs +
          Complex.I * ((T * Ls : ℝ) : ℂ) -
          ((T ^ 2 / 2 * Vs : ℝ) : ℂ) := by
    rw [hshort]
    change
      Fs - Hs + Complex.I * ((T * Ls : ℝ) : ℂ) +
          ((T ^ 2 / 2 *
            (∫ a in shortCutoff ε..shortEndpoint ε,
              shortShellDensity ε a * a ^ 2 *
                Real.cosh (u * a)) : ℝ) : ℂ) =
        Fs - Hs + Complex.I * ((T * Ls : ℝ) : ℂ) -
          ((T ^ 2 / 2 * Vs : ℝ) : ℂ)
    rw [hvariance]
    push_cast
    ring
  have hp :
      (∫ a in shellLocation ε..shellLocation ε + 1,
        (positiveShellDensity ε a : ℂ) *
          saddleSourceCosineQuadraticRemainder a u T) =
        Fp - Hp +
          Complex.I * ((T * Lp : ℝ) : ℂ) +
          ((T ^ 2 / 2 * Vp : ℝ) : ℂ) := by
    rw [hpositive]
    change
      Fp - Hp + Complex.I * ((T * Lp : ℝ) : ℂ) +
          ((T ^ 2 / 2 *
            (∫ a in shellLocation ε..shellLocation ε + 1,
              positiveShellDensity ε a * a ^ 2 *
                Real.cosh (u * a)) : ℝ) : ℂ) =
        Fp - Hp + Complex.I * ((T * Lp : ℝ) : ℂ) +
          ((T ^ 2 / 2 * Vp : ℝ) : ℂ)
    rw [hpositivevariance]
  unfold saddleSourceShellQuadraticRemainder
  rw [hs, hp, hhyperbolic]
  change
    (Fs - Hs + Complex.I * ((T * Ls : ℝ) : ℂ) -
        ((T ^ 2 / 2 * Vs : ℝ) : ℂ)) +
      (Fp - Hp + Complex.I * ((T * Lp : ℝ) : ℂ) +
        ((T ^ 2 / 2 * Vp : ℝ) : ℂ)) =
      (Fs + Fp) - (Hs + Hp) +
        Complex.I * ((T * (Ls + Lp) : ℝ) : ℂ) +
        ((T ^ 2 / 2 * (Vp - Vs) : ℝ) : ℂ)
  push_cast
  ring

theorem saddleSourceShellCenteredPhase_cubic_remainder_norm_le
    {ε ℓ : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 ≤ ℓ)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (u T : ℝ) :
    ‖saddleSourceShellCenteredPhase ε ℓ u T +
        ((ℓ * upperNetShellVariance ε (u - 1) / 2 *
          T ^ 2 : ℝ) : ℂ)‖ ≤
      (ℓ * upperNetShellThirdMoment ε (u - 1) / 6) *
        |T| ^ 3 := by
  have hshort :=
    saddleSourceShortShellQuadraticRemainder_norm_le
      hε horder hmargin u T
  have hpositive :=
    saddleSourcePositiveShellQuadraticRemainder_norm_le
      hε u T
  have hsum :
      ‖saddleSourceShellQuadraticRemainder ε u T‖ ≤
        (|T| ^ 3 / 6) *
          upperNetShellThirdMoment ε (u - 1) := by
    unfold saddleSourceShellQuadraticRemainder
      upperNetShellThirdMoment
    calc
      ‖(∫ a in shortCutoff ε..shortEndpoint ε,
          (shortShellDensity ε a : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T) +
        (∫ a in shellLocation ε..shellLocation ε + 1,
          (positiveShellDensity ε a : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T)‖ ≤
        ‖∫ a in shortCutoff ε..shortEndpoint ε,
          (shortShellDensity ε a : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T‖ +
        ‖∫ a in shellLocation ε..shellLocation ε + 1,
          (positiveShellDensity ε a : ℂ) *
            saddleSourceCosineQuadraticRemainder a u T‖ :=
          norm_add_le _ _
      _ ≤ (|T| ^ 3 / 6) *
          upperShortShellThirdMoment ε (u - 1) +
        (|T| ^ 3 / 6) *
          upperPositiveShellThirdMoment ε (u - 1) :=
          add_le_add hshort hpositive
      _ = (|T| ^ 3 / 6) *
          (upperPositiveShellThirdMoment ε (u - 1) +
            upperShortShellThirdMoment ε (u - 1)) := by
          ring
  have heq :
      saddleSourceShellCenteredPhase ε ℓ u T +
          ((ℓ * upperNetShellVariance ε (u - 1) / 2 *
            T ^ 2 : ℝ) : ℂ) =
        (ℓ : ℂ) *
          saddleSourceShellQuadraticRemainder ε u T := by
    rw [saddleSourceShellQuadraticRemainder_eq
      hε horder u T]
    unfold saddleSourceShellCenteredPhase
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hℓ]
  calc
    ℓ * ‖saddleSourceShellQuadraticRemainder ε u T‖ ≤
      ℓ * ((|T| ^ 3 / 6) *
        upperNetShellThirdMoment ε (u - 1)) :=
        mul_le_mul_of_nonneg_left hsum hℓ
    _ = (ℓ * upperNetShellThirdMoment ε (u - 1) / 6) *
      |T| ^ 3 := by
      ring

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

theorem upperImaginaryExp_centered_norm_le
    (x : ℝ) :
    ‖upperImaginaryExp x - 1 -
        Complex.I * (x : ℂ)‖ ≤
      x ^ 2 / 2 + |x| ^ 3 / 6 := by
  let q : ℂ := ((x ^ 2 / 2 : ℝ) : ℂ)
  have hq : ‖q‖ = x ^ 2 / 2 := by
    try dsimp [q]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  calc
    ‖upperImaginaryExp x - 1 -
        Complex.I * (x : ℂ)‖ =
      ‖(upperImaginaryExp x - 1 -
          Complex.I * (x : ℂ) + q) - q‖ := by
        congr 1
        ring
    _ ≤ ‖upperImaginaryExp x - 1 -
          Complex.I * (x : ℂ) + q‖ + ‖q‖ :=
      norm_sub_le _ _
    _ ≤ |x| ^ 3 / 6 + x ^ 2 / 2 := by
      rw [hq]
      try dsimp [q]
      exact add_le_add
        (upperImaginaryExp_quadratic_remainder_norm_le x)
        (le_refl _)
    _ = x ^ 2 / 2 + |x| ^ 3 / 6 := by ring

theorem upperGammaCenteredKernel_integrable
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) :
    IntegrableOn (upperGammaCenteredKernel ℓ η T)
      (Ioi 0) := by
  have hvariance :=
    upperGammaVarianceDensity_integrable hℓ hη
  have hthird :=
    upperGammaThirdMomentDensity_integrable hℓ hη
  have hmajor : IntegrableOn
      (fun a : ℝ =>
        (T ^ 2 / 2) *
            (a ^ 2 * upperGammaMeasureDensity ℓ η a) +
          (|T| ^ 3 / 6) *
            (a ^ 3 * upperGammaMeasureDensity ℓ η a))
      (Ioi 0) :=
    (hvariance.const_mul (T ^ 2 / 2)).add
      (hthird.const_mul (|T| ^ 3 / 6))
  have hmeas : Measurable
      (upperGammaCenteredKernel ℓ η T) := by
    unfold upperGammaCenteredKernel upperImaginaryExp
      upperGammaMeasureDensity
    fun_prop
  apply hmajor.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with a ha
  have hdensity :=
    upperGammaMeasureDensity_pos (η := η) hℓ ha
  unfold upperGammaCenteredKernel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hdensity]
  calc
    ‖upperImaginaryExp (a * T) - 1 -
        Complex.I * ((a * T : ℝ) : ℂ)‖ *
          upperGammaMeasureDensity ℓ η a ≤
      ((a * T) ^ 2 / 2 + |a * T| ^ 3 / 6) *
        upperGammaMeasureDensity ℓ η a :=
      mul_le_mul_of_nonneg_right
        (upperImaginaryExp_centered_norm_le (a * T))
        hdensity.le
    _ = (T ^ 2 / 2) *
            (a ^ 2 * upperGammaMeasureDensity ℓ η a) +
          (|T| ^ 3 / 6) *
            (a ^ 3 * upperGammaMeasureDensity ℓ η a) := by
      rw [abs_mul, abs_of_pos ha]
      ring

def upperGammaQuadraticKernel
    (ℓ η T a : ℝ) : ℂ :=
  (((a * T) ^ 2 / 2 *
    upperGammaMeasureDensity ℓ η a : ℝ) : ℂ)

theorem upperGammaQuadraticKernel_integrable
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) :
    IntegrableOn (upperGammaQuadraticKernel ℓ η T)
      (Ioi 0) := by
  have hvariance :=
    upperGammaVarianceDensity_integrable hℓ hη
  have hreal : IntegrableOn
      (fun a : ℝ =>
        (T ^ 2 / 2) *
          (a ^ 2 * upperGammaMeasureDensity ℓ η a))
      (Ioi 0) := hvariance.const_mul (T ^ 2 / 2)
  have hcomplex : IntegrableOn
      (fun a : ℝ =>
        (((T ^ 2 / 2) *
          (a ^ 2 * upperGammaMeasureDensity ℓ η a) : ℝ) : ℂ))
      (Ioi 0) := hreal.ofReal
  apply hcomplex.congr_fun _ measurableSet_Ioi
  intro a ha
  unfold upperGammaQuadraticKernel
  apply congrArg Complex.ofReal
  ring

theorem integral_upperGammaQuadraticKernel
    {ℓ η : ℝ} (hℓ : 0 < ℓ)
    (T : ℝ) :
    (∫ a : ℝ in Ioi 0,
      upperGammaQuadraticKernel ℓ η T a) =
        ((ℓ * upperGammaVariance ℓ η / 2 * T ^ 2 : ℝ) : ℂ) := by
  calc
    (∫ a : ℝ in Ioi 0,
      upperGammaQuadraticKernel ℓ η T a) =
        ∫ a : ℝ in Ioi 0,
          (((T ^ 2 / 2) *
            (a ^ 2 * upperGammaMeasureDensity ℓ η a) : ℝ) : ℂ) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro a ha
          unfold upperGammaQuadraticKernel
          apply congrArg Complex.ofReal
          ring
    _ = ((∫ a : ℝ in Ioi 0,
          (T ^ 2 / 2) *
            (a ^ 2 * upperGammaMeasureDensity ℓ η a) : ℝ) : ℂ) :=
          integral_ofReal (𝕜 := ℂ)
    _ = (((T ^ 2 / 2) *
          (∫ a : ℝ in Ioi 0,
            a ^ 2 * upperGammaMeasureDensity ℓ η a) : ℝ) : ℂ) := by
          rw [MeasureTheory.integral_const_mul]
    _ = ((ℓ * upperGammaVariance ℓ η / 2 * T ^ 2 : ℝ) : ℂ) := by
          congr 1
          unfold upperGammaVariance
          field_simp [hℓ.ne']

def upperGammaCubicRemainderKernel
    (ℓ η T a : ℝ) : ℂ :=
  (upperImaginaryExp (a * T) - 1 -
    Complex.I * ((a * T : ℝ) : ℂ) +
      (((a * T) ^ 2 / 2 : ℝ) : ℂ)) *
        (upperGammaMeasureDensity ℓ η a : ℂ)

theorem upperGammaCubicRemainderKernel_norm_le
    {ℓ η a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a)
    (T : ℝ) :
    ‖upperGammaCubicRemainderKernel ℓ η T a‖ ≤
      (|T| ^ 3 / 6) *
        (a ^ 3 * upperGammaMeasureDensity ℓ η a) := by
  have hdensity :=
    upperGammaMeasureDensity_pos (η := η) hℓ ha
  unfold upperGammaCubicRemainderKernel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hdensity]
  calc
    ‖upperImaginaryExp (a * T) - 1 -
        Complex.I * ((a * T : ℝ) : ℂ) +
          (((a * T) ^ 2 / 2 : ℝ) : ℂ)‖ *
            upperGammaMeasureDensity ℓ η a ≤
      (|a * T| ^ 3 / 6) *
        upperGammaMeasureDensity ℓ η a :=
      mul_le_mul_of_nonneg_right
        (upperImaginaryExp_quadratic_remainder_norm_le
          (a * T)) hdensity.le
    _ = (|T| ^ 3 / 6) *
        (a ^ 3 * upperGammaMeasureDensity ℓ η a) := by
      rw [abs_mul, abs_of_pos ha]
      ring

theorem upperGammaCenteredPhase_add_quadratic_eq_integral
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) :
    upperGammaCenteredPhase ℓ η T +
        ((ℓ * upperGammaVariance ℓ η / 2 * T ^ 2 : ℝ) : ℂ) =
      ∫ a : ℝ in Ioi 0,
        upperGammaCubicRemainderKernel ℓ η T a := by
  have hcenter :=
    upperGammaCenteredKernel_integrable hℓ hη T
  have hquad :=
    upperGammaQuadraticKernel_integrable hℓ hη T
  rw [← integral_upperGammaQuadraticKernel hℓ T]
  unfold upperGammaCenteredPhase
  rw [← MeasureTheory.integral_add hcenter hquad]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  unfold upperGammaCenteredKernel
    upperGammaQuadraticKernel
    upperGammaCubicRemainderKernel
  push_cast
  ring

theorem upperGammaCenteredPhase_cubic_remainder_norm_le
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) :
    ‖upperGammaCenteredPhase ℓ η T +
        ((ℓ * upperGammaVariance ℓ η / 2 * T ^ 2 : ℝ) : ℂ)‖ ≤
      (ℓ * upperGammaThirdMoment ℓ η / 6) * |T| ^ 3 := by
  have hmajor : IntegrableOn
      (fun a : ℝ =>
        (|T| ^ 3 / 6) *
          (a ^ 3 * upperGammaMeasureDensity ℓ η a))
      (Ioi 0) :=
    (upperGammaThirdMomentDensity_integrable hℓ hη).const_mul
      (|T| ^ 3 / 6)
  have hpoint :
      ∀ᵐ a : ℝ ∂volume.restrict (Ioi 0),
        ‖upperGammaCubicRemainderKernel ℓ η T a‖ ≤
          (|T| ^ 3 / 6) *
            (a ^ 3 * upperGammaMeasureDensity ℓ η a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    exact upperGammaCubicRemainderKernel_norm_le hℓ ha T
  calc
    ‖upperGammaCenteredPhase ℓ η T +
        ((ℓ * upperGammaVariance ℓ η / 2 * T ^ 2 : ℝ) : ℂ)‖ =
      ‖∫ a : ℝ in Ioi 0,
        upperGammaCubicRemainderKernel ℓ η T a‖ := by
          rw [upperGammaCenteredPhase_add_quadratic_eq_integral
            hℓ hη T]
    _ ≤ ∫ a : ℝ in Ioi 0,
        (|T| ^ 3 / 6) *
          (a ^ 3 * upperGammaMeasureDensity ℓ η a) :=
      MeasureTheory.norm_integral_le_of_norm_le hmajor hpoint
    _ = (|T| ^ 3 / 6) *
        (∫ a : ℝ in Ioi 0,
          a ^ 3 * upperGammaMeasureDensity ℓ η a) := by
      rw [MeasureTheory.integral_const_mul]
    _ = (ℓ * upperGammaThirdMoment ℓ η / 6) * |T| ^ 3 := by
      unfold upperGammaThirdMoment
      field_simp [hℓ.ne']

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

theorem saddleDigamma_add_one
    {m : ℝ} (hm : 0 < m) :
    saddleDigamma (m + 1) =
      saddleDigamma m + m⁻¹ := by
  unfold saddleDigamma
  rw [← deriv_comp_add_const,
    ← Real.deriv_log,
    ← deriv_add
      (saddleLogGamma_differentiableAt hm)
      (Real.differentiableAt_log hm.ne')]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds hm]
    with x hx
  exact saddleLogGamma_add_one hx

theorem saddleDigamma_add_nat
    {m : ℝ} (hm : 0 < m) (n : ℕ) :
    saddleDigamma (m + (n : ℝ)) =
      saddleDigamma m +
        ∑ k ∈ Finset.range n,
          (m + (k : ℝ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc,
      saddleDigamma_add_one (by positivity),
      ih, Finset.sum_range_succ]
    ring

theorem tendsto_saddleEulerHarmonicCorrection
    {m : ℝ} (hm : 0 < m) :
    Tendsto
      (fun n : ℕ =>
        Real.log (n : ℝ) -
          ∑ k ∈ Finset.range (n + 1),
            (m + (k : ℝ))⁻¹)
      atTop (𝓝 (saddleDigamma m)) := by
  have hcast := tendsto_natCast_atTop_atTop
    (R := ℝ)
  have hscale :
      Tendsto
        (fun n : ℕ => m + (n : ℝ) + 1)
        atTop atTop := by
    have h := hcast.atTop_add
      (tendsto_const_nhds (x := m + 1))
    convert! h using 1
    funext n
    ring
  have hdigamma :=
    tendsto_saddleDigamma_sub_log.comp hscale
  have hinv :=
    (tendsto_inv_atTop_nhds_zero_nat
      (𝕜 := ℝ)).const_mul (m + 1)
  have hratio :
      Tendsto
        (fun n : ℕ =>
          (m + (n : ℝ) + 1) / (n : ℝ))
        atTop (𝓝 (1 : ℝ)) := by
    have h :=
      (tendsto_const_nhds (x := (1 : ℝ))).add
        hinv
    have h' :
        Tendsto
          (fun n : ℕ =>
            1 + (m + 1) * (n : ℝ)⁻¹)
          atTop (𝓝 (1 : ℝ)) := by
      simpa using! h
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)]
      with n hn
    have hnreal : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn.ne'
    field_simp [hnreal]
    ring
  have hlogratio := hratio.log
    (by norm_num : (1 : ℝ) ≠ 0)
  have hlogdiff :
      Tendsto
        (fun n : ℕ =>
          Real.log (m + (n : ℝ) + 1) -
            Real.log (n : ℝ))
        atTop (𝓝 0) := by
    have h :
        Tendsto
          (fun n : ℕ =>
            Real.log
              ((m + (n : ℝ) + 1) / (n : ℝ)))
          atTop (𝓝 0) := by
      simpa using! hlogratio
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)]
      with n hn
    have hnreal : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn.ne'
    have hmreal : m + (n : ℝ) + 1 ≠ 0 := by
      have : 0 < m + (n : ℝ) + 1 := by positivity
      exact this.ne'
    rw [Real.log_div hmreal hnreal]
  have hzero := (hdigamma.add hlogdiff).neg
  have hlimit := hzero.add_const (saddleDigamma m)
  have hlimit' :
      Tendsto
        (fun n : ℕ =>
          -((saddleDigamma (m + (n : ℝ) + 1) -
              Real.log (m + (n : ℝ) + 1)) +
            (Real.log (m + (n : ℝ) + 1) -
              Real.log (n : ℝ))) +
            saddleDigamma m)
        atTop (𝓝 (saddleDigamma m)) := by
    simpa [Function.comp_apply] using! hlimit
  apply hlimit'.congr'
  filter_upwards [] with n
  have hrec := saddleDigamma_add_nat hm (n + 1)
  push_cast at hrec
  rw [show m + ((n : ℝ) + 1) =
    m + (n : ℝ) + 1 by ring] at hrec
  linarith

def upperCenteredLaplaceKernel
    (c T a : ℝ) : ℂ :=
  (upperImaginaryExp (a * T) - 1 -
      Complex.I * ((a * T : ℝ) : ℂ)) *
    ((Real.exp (-c * a) / a : ℝ) : ℂ)

theorem upperCenteredLaplaceKernel_eq_frullani_sub_laplace
    (c T : ℝ) {a : ℝ} (ha : a ≠ 0) :
    upperCenteredLaplaceKernel c T a =
      complexFrullaniKernel
        ((c : ℂ) - Complex.I * (T : ℂ))
        (c : ℂ) a -
      Complex.I * (T : ℂ) *
        Complex.exp (-(c : ℂ) * (a : ℂ)) := by
  have hbase :
      Complex.exp (-(c : ℂ) * (a : ℂ)) =
        (Real.exp (-c * a) : ℂ) := by
    calc
      Complex.exp (-(c : ℂ) * (a : ℂ)) =
          Complex.exp ((-c * a : ℝ) : ℂ) := by
        congr 1
        push_cast
        ring
      _ = (Real.exp (-c * a) : ℂ) := by
        exact (Complex.ofReal_exp (-c * a)).symm
  have hosc :
      Complex.exp
          (-((c : ℂ) - Complex.I * (T : ℂ)) *
            (a : ℂ)) =
        (Real.exp (-c * a) : ℂ) *
          upperImaginaryExp (a * T) := by
    have harg :
        -((c : ℂ) - Complex.I * (T : ℂ)) *
            (a : ℂ) =
          ((-c * a : ℝ) : ℂ) +
            Complex.I * ((a * T : ℝ) : ℂ) := by
      push_cast
      ring
    unfold upperImaginaryExp
    rw [harg, Complex.exp_add,
      ← Complex.ofReal_exp]
  unfold upperCenteredLaplaceKernel
    complexFrullaniKernel
  rw [hosc, hbase]
  push_cast
  have hac : (a : ℂ) ≠ 0 := by
    exact_mod_cast ha
  field_simp [hac]

theorem upperCenteredLaplaceKernel_integrable
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    IntegrableOn (upperCenteredLaplaceKernel c T)
      (Ioi 0) := by
  let z : ℂ := (c : ℂ) - Complex.I * (T : ℂ)
  let w : ℂ := (c : ℂ)
  have hz : 0 < z.re := by simpa [z] using! hc
  have hw : 0 < w.re := by simpa [w] using! hc
  have hfrullani := complexFrullaniKernel_integrable hz hw
  have hlaplace :=
    (complexLaplaceKernel_integrable hw).const_mul
      (Complex.I * (T : ℂ))
  apply (hfrullani.sub hlaplace).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi]
    with a ha
  exact (upperCenteredLaplaceKernel_eq_frullani_sub_laplace
    c T ha.ne').symm

theorem integral_upperCenteredLaplaceKernel
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    (∫ a : ℝ in Ioi 0,
      upperCenteredLaplaceKernel c T a) =
      Complex.log (c : ℂ) -
        Complex.log ((c : ℂ) - Complex.I * (T : ℂ)) -
          Complex.I * (T : ℂ) * (c : ℂ)⁻¹ := by
  let z : ℂ := (c : ℂ) - Complex.I * (T : ℂ)
  let w : ℂ := (c : ℂ)
  have hz : 0 < z.re := by simpa [z] using! hc
  have hw : 0 < w.re := by simpa [w] using! hc
  have hfrullani := complexFrullaniKernel_integrable hz hw
  have hlaplace := complexLaplaceKernel_integrable hw
  calc
    (∫ a : ℝ in Ioi 0,
      upperCenteredLaplaceKernel c T a) =
        ∫ a : ℝ in Ioi 0,
          (complexFrullaniKernel z w a -
            Complex.I * (T : ℂ) *
              Complex.exp (-w * (a : ℂ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      exact upperCenteredLaplaceKernel_eq_frullani_sub_laplace
        c T ha.ne'
    _ = (∫ a : ℝ in Ioi 0,
          complexFrullaniKernel z w a) -
        Complex.I * (T : ℂ) *
          (∫ a : ℝ in Ioi 0,
            Complex.exp (-w * (a : ℂ))) := by
      rw [integral_sub hfrullani
        (hlaplace.const_mul (Complex.I * (T : ℂ))),
        integral_const_mul]
    _ = Complex.log (c : ℂ) -
        Complex.log ((c : ℂ) - Complex.I * (T : ℂ)) -
          Complex.I * (T : ℂ) * (c : ℂ)⁻¹ := by
      rw [integral_complexFrullaniKernel hz hw,
        integral_complexLaplaceKernel hw]

def upperGammaCenteredTruncatedKernel
    (ℓ η T : ℝ) (n : ℕ) (a : ℝ) : ℂ :=
  upperCenteredLaplaceKernel η T a *
    ((∑ k ∈ Finset.range (n + 1),
      Real.exp (-(2 * a / ℓ)) ^ k : ℝ) : ℂ)

theorem upperGammaCenteredTruncatedKernel_eq_sum
    (ℓ η T : ℝ) (n : ℕ) (a : ℝ) :
    upperGammaCenteredTruncatedKernel ℓ η T n a =
      ∑ k ∈ Finset.range (n + 1),
        upperCenteredLaplaceKernel
          (η + 2 * (k : ℝ) / ℓ) T a := by
  classical
  unfold upperGammaCenteredTruncatedKernel
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he :
      Complex.exp (-(η : ℂ) * (a : ℂ)) *
          Complex.exp (-(2 * (a : ℂ) / (ℓ : ℂ))) ^ k =
        Complex.exp
          (-((η : ℂ) + 2 * (k : ℂ) / (ℓ : ℂ)) *
            (a : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  unfold upperCenteredLaplaceKernel
  push_cast
  rw [← he]
  ring

theorem upperGammaCenteredGeometricLimit_eq_kernel
    (ℓ η T a : ℝ) :
    upperCenteredLaplaceKernel η T a *
        (((1 - Real.exp (-(2 * a / ℓ)))⁻¹ : ℝ) : ℂ) =
      upperGammaCenteredKernel ℓ η T a := by
  simp [upperCenteredLaplaceKernel, upperGammaCenteredKernel,
    upperGammaMeasureDensity, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc]

theorem tendsto_integral_upperGammaCenteredTruncatedKernel
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ∫ a : ℝ in Ioi 0,
          upperGammaCenteredTruncatedKernel ℓ η T n a)
      atTop (𝓝 (upperGammaCenteredPhase ℓ η T)) := by
  unfold upperGammaCenteredPhase
  refine tendsto_integral_of_dominated_convergence
    (fun a => ‖upperGammaCenteredKernel ℓ η T a‖) ?_
    ((upperGammaCenteredKernel_integrable hℓ hη T).norm) ?_ ?_
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold upperGammaCenteredTruncatedKernel
      upperCenteredLaplaceKernel upperImaginaryExp
    fun_prop
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    have hq0 : 0 ≤ Real.exp (-(2 * a / ℓ)) :=
      (Real.exp_pos _).le
    have hq1 : Real.exp (-(2 * a / ℓ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have hp : 0 < 2 * a / ℓ :=
        div_pos (mul_pos (by norm_num) ha) hℓ
      linarith
    have hsum :
        (∑ k ∈ Finset.range (n + 1),
          Real.exp (-(2 * a / ℓ)) ^ k) ≤
          (1 - Real.exp (-(2 * a / ℓ)))⁻¹ :=
      sum_le_hasSum (Finset.range (n + 1))
        (fun k hk => pow_nonneg hq0 k)
        (hasSum_geometric_of_lt_one hq0 hq1)
    have hsum0 :
        0 ≤ ∑ k ∈ Finset.range (n + 1),
          Real.exp (-(2 * a / ℓ)) ^ k :=
      Finset.sum_nonneg
        (fun k hk => pow_nonneg hq0 k)
    have hinv0 :
        0 ≤ (1 - Real.exp (-(2 * a / ℓ)))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
    change
      ‖upperCenteredLaplaceKernel η T a *
          ((∑ k ∈ Finset.range (n + 1),
            Real.exp (-(2 * a / ℓ)) ^ k : ℝ) : ℂ)‖ ≤
        ‖upperGammaCenteredKernel ℓ η T a‖
    rw [← upperGammaCenteredGeometricLimit_eq_kernel,
      norm_mul, norm_mul,
      Complex.norm_of_nonneg hsum0,
      Complex.norm_of_nonneg hinv0]
    exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi]
      with a ha
    have hq0 : 0 ≤ Real.exp (-(2 * a / ℓ)) :=
      (Real.exp_pos _).le
    have hq1 : Real.exp (-(2 * a / ℓ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have hp : 0 < 2 * a / ℓ :=
        div_pos (mul_pos (by norm_num) ha) hℓ
      linarith
    have hgeo :=
      (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat
    have hshift := hgeo.comp (tendsto_add_atTop_nat 1)
    have hlimit :=
      (tendsto_const_nhds
        (x := upperCenteredLaplaceKernel η T a)).mul
          hshift.ofReal
    simpa only [upperGammaCenteredTruncatedKernel,
      upperGammaCenteredGeometricLimit_eq_kernel,
      Function.comp_apply] using! hlimit

theorem exp_integral_upperCenteredLaplaceKernel
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    Complex.exp
      (∫ a : ℝ in Ioi 0,
        upperCenteredLaplaceKernel c T a) =
      ((c : ℂ) / ((c : ℂ) - Complex.I * (T : ℂ))) *
        Complex.exp
          (-Complex.I * ((T / c : ℝ) : ℂ)) := by
  have hcn : (c : ℂ) ≠ 0 := by
    exact_mod_cast hc.ne'
  have hzn : (c : ℂ) - Complex.I * (T : ℂ) ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    simpa using! hc.ne'
  have hphase :
      -(Complex.I * (T : ℂ) * (c : ℂ)⁻¹) =
        -Complex.I * ((T / c : ℝ) : ℂ) := by
    push_cast
    ring
  rw [integral_upperCenteredLaplaceKernel hc T]
  calc
    Complex.exp
        (Complex.log (c : ℂ) -
          Complex.log ((c : ℂ) - Complex.I * (T : ℂ)) -
          Complex.I * (T : ℂ) * (c : ℂ)⁻¹) =
        Complex.exp
          (Complex.log (c : ℂ) -
            Complex.log ((c : ℂ) - Complex.I * (T : ℂ))) *
          Complex.exp
            (-Complex.I * ((T / c : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [← hphase]
      ring
    _ = ((c : ℂ) / ((c : ℂ) - Complex.I * (T : ℂ))) *
        Complex.exp
          (-Complex.I * ((T / c : ℝ) : ℂ)) := by
      rw [Complex.exp_sub,
        Complex.exp_log hcn, Complex.exp_log hzn]

theorem upperGammaEuler_centered_cpow_ratio
    (m b : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ ((m : ℂ) - Complex.I * (b : ℂ)) /
        (n : ℂ) ^ (m : ℂ) =
      Complex.exp
        (-Complex.I * ((b * Real.log (n : ℝ) : ℝ) : ℂ)) := by
  have hncomplex : (n : ℂ) ≠ 0 := by
    exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hncomplex,
    Complex.cpow_def_of_ne_zero hncomplex,
    ← Complex.exp_sub]
  rw [← Complex.natCast_log]
  congr 1
  push_cast
  ring

theorem exp_integral_upperCenteredLaplaceKernel_scale
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (T : ℝ) :
    Complex.exp
      (∫ a : ℝ in Ioi 0,
        upperCenteredLaplaceKernel c T a) =
      (((s * c : ℝ) : ℂ) /
          (((s * c : ℝ) : ℂ) -
            Complex.I * ((s * T : ℝ) : ℂ))) *
        Complex.exp
          (-Complex.I *
            (((s * T / (s * c) : ℝ) : ℂ))) := by
  have hcn : (c : ℂ) ≠ 0 := by
    exact_mod_cast hc.ne'
  have hsn : (s : ℂ) ≠ 0 := by
    exact_mod_cast hs.ne'
  have hzn : (c : ℂ) - Complex.I * (T : ℂ) ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    simpa using! hc.ne'
  have hratio :
      (c : ℂ) / ((c : ℂ) - Complex.I * (T : ℂ)) =
        (((s * c : ℝ) : ℂ) /
          (((s * c : ℝ) : ℂ) -
            Complex.I * ((s * T : ℝ) : ℂ))) := by
    push_cast
    field_simp [hcn, hsn, hzn]
  have hphase : T / c = s * T / (s * c) := by
    field_simp [hc.ne', hs.ne']
  rw [exp_integral_upperCenteredLaplaceKernel hc T,
    hratio, hphase]

theorem exp_integral_upperGammaCenteredLaplaceRate
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) (k : ℕ) :
    Complex.exp
      (∫ a : ℝ in Ioi 0,
        upperCenteredLaplaceKernel
          (η + 2 * (k : ℝ) / ℓ) T a) =
      ((((ℓ * η / 2 + (k : ℝ) : ℝ) : ℂ) /
        (((ℓ * η / 2 : ℝ) : ℂ) -
          Complex.I * ((ℓ * T / 2 : ℝ) : ℂ) +
            (k : ℂ)))) *
        Complex.exp
          (-Complex.I *
            (((ℓ * T / 2 /
              (ℓ * η / 2 + (k : ℝ)) : ℝ) : ℂ))) := by
  have hs : 0 < ℓ / 2 := by positivity
  have hc := upperGammaLaplaceRate_pos hℓ hη k
  have hreal :
      ℓ / 2 * (η + 2 * (k : ℝ) / ℓ) =
        ℓ * η / 2 + (k : ℝ) := by
    field_simp [hℓ.ne']
  have himag : ℓ / 2 * T = ℓ * T / 2 := by
    ring
  have harg :
      (((ℓ * η / 2 + (k : ℝ) : ℝ) : ℂ) -
        Complex.I * ((ℓ * T / 2 : ℝ) : ℂ)) =
        ((ℓ * η / 2 : ℝ) : ℂ) -
          Complex.I * ((ℓ * T / 2 : ℝ) : ℂ) +
            (k : ℂ) := by
    push_cast
    ring
  have h :=
    exp_integral_upperCenteredLaplaceKernel_scale
      hc hs T
  rw [hreal, himag, harg] at h
  exact h

theorem upperGammaEuler_centered_ratio
    {m : ℝ} (hm : 0 < m) (b : ℝ)
    {n : ℕ} (hn : 0 < n) :
    Complex.GammaSeq
        ((m : ℂ) - Complex.I * (b : ℂ)) n /
      Complex.GammaSeq (m : ℂ) n =
      Complex.exp
        (-Complex.I *
          ((b * Real.log (n : ℝ) : ℝ) : ℂ)) *
        ∏ k ∈ Finset.range (n + 1),
          (((m : ℂ) + (k : ℂ)) /
            ((m : ℂ) - Complex.I * (b : ℂ) + (k : ℂ))) := by
  classical
  let z : ℂ := (m : ℂ) - Complex.I * (b : ℂ)
  have hncomplex : (n : ℂ) ≠ 0 := by
    exact_mod_cast hn.ne'
  have hpow : (n : ℂ) ^ (m : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hncomplex]
    exact Complex.exp_ne_zero _
  have hfactorial : (n.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hreal (k : ℕ) :
      (m : ℂ) + (k : ℂ) ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    simp
    exact (add_pos_of_pos_of_nonneg hm
      (Nat.cast_nonneg k)).ne'
  have hcomplex (k : ℕ) :
      z + (k : ℂ) ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    simp [z]
    exact (add_pos_of_pos_of_nonneg hm
      (Nat.cast_nonneg k)).ne'
  have hprodreal :
      (∏ k ∈ Finset.range (n + 1),
        ((m : ℂ) + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr
      (fun k hk => hreal k)
  have hprodcomplex :
      (∏ k ∈ Finset.range (n + 1),
        (z + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr
      (fun k hk => hcomplex k)
  change
    Complex.GammaSeq z n /
      Complex.GammaSeq (m : ℂ) n = _
  rw [← upperGammaEuler_centered_cpow_ratio m b hn,
    Finset.prod_div_distrib,
    Complex.GammaSeq, Complex.GammaSeq]
  change
    ((n : ℂ) ^ z * (n.factorial : ℂ) /
      (∏ k ∈ Finset.range (n + 1), (z + (k : ℂ)))) /
        ((n : ℂ) ^ (m : ℂ) * (n.factorial : ℂ) /
          (∏ k ∈ Finset.range (n + 1),
            ((m : ℂ) + (k : ℂ)))) =
      ((n : ℂ) ^ z / (n : ℂ) ^ (m : ℂ)) *
        ((∏ k ∈ Finset.range (n + 1),
          ((m : ℂ) + (k : ℂ))) /
          (∏ k ∈ Finset.range (n + 1),
            (z + (k : ℂ))))
  field_simp [hpow, hfactorial, hprodreal, hprodcomplex]

theorem integral_upperGammaCenteredTruncatedKernel_eq_shell_sum
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) (n : ℕ) :
    (∫ a : ℝ in Ioi 0,
      upperGammaCenteredTruncatedKernel ℓ η T n a) =
      ∑ k ∈ Finset.range (n + 1),
        (∫ a : ℝ in Ioi 0,
          upperCenteredLaplaceKernel
            (η + 2 * (k : ℝ) / ℓ) T a) := by
  classical
  calc
    (∫ a : ℝ in Ioi 0,
      upperGammaCenteredTruncatedKernel ℓ η T n a) =
        ∫ a : ℝ in Ioi 0,
          ∑ k ∈ Finset.range (n + 1),
            upperCenteredLaplaceKernel
              (η + 2 * (k : ℝ) / ℓ) T a := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      exact upperGammaCenteredTruncatedKernel_eq_sum
        ℓ η T n a
    _ = ∑ k ∈ Finset.range (n + 1),
        (∫ a : ℝ in Ioi 0,
          upperCenteredLaplaceKernel
            (η + 2 * (k : ℝ) / ℓ) T a) := by
      apply integral_finsetSum
      intro k hk
      exact upperCenteredLaplaceKernel_integrable
        (upperGammaLaplaceRate_pos hℓ hη k) T

theorem exp_integral_upperGammaCenteredTruncatedKernel_eq_product
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) (n : ℕ) :
    Complex.exp
      (∫ a : ℝ in Ioi 0,
        upperGammaCenteredTruncatedKernel ℓ η T n a) =
      (∏ k ∈ Finset.range (n + 1),
        ((((ℓ * η / 2 + (k : ℝ) : ℝ) : ℂ) /
          (((ℓ * η / 2 : ℝ) : ℂ) -
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ) +
              (k : ℂ))))) *
        Complex.exp
          (-Complex.I *
            (((ℓ * T / 2 *
              (∑ k ∈ Finset.range (n + 1),
                (ℓ * η / 2 + (k : ℝ))⁻¹) : ℝ) : ℂ))) := by
  classical
  rw [integral_upperGammaCenteredTruncatedKernel_eq_shell_sum
    hℓ hη T n, Complex.exp_sum]
  simp_rw [exp_integral_upperGammaCenteredLaplaceRate
    hℓ hη T]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  congr 1
  push_cast
  simp_rw [div_eq_mul_inv]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]

theorem exp_integral_upperGammaCenteredTruncatedKernel
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (T : ℝ) {n : ℕ} (hn : 0 < n) :
    Complex.exp
      (∫ a : ℝ in Ioi 0,
        upperGammaCenteredTruncatedKernel ℓ η T n a) =
      (Complex.GammaSeq
          (((ℓ * η / 2 : ℝ) : ℂ) -
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ)) n /
        Complex.GammaSeq
          ((ℓ * η / 2 : ℝ) : ℂ) n) *
        Complex.exp
          (Complex.I *
            (((ℓ * T / 2 *
              (Real.log (n : ℝ) -
                ∑ k ∈ Finset.range (n + 1),
                  (ℓ * η / 2 + (k : ℝ))⁻¹) : ℝ) : ℂ))) := by
  classical
  let m : ℝ := ℓ * η / 2
  let b : ℝ := ℓ * T / 2
  have hm : 0 < m := by
    try dsimp [m]
    positivity
  have hproduct :
      Complex.exp
        (∫ a : ℝ in Ioi 0,
          upperGammaCenteredTruncatedKernel ℓ η T n a) =
        (∏ k ∈ Finset.range (n + 1),
          (((m : ℂ) + (k : ℂ)) /
            ((m : ℂ) - Complex.I * (b : ℂ) +
              (k : ℂ)))) *
          Complex.exp
            (-Complex.I *
              (((b *
                (∑ k ∈ Finset.range (n + 1),
                  (m + (k : ℝ))⁻¹) : ℝ) : ℂ))) := by
    simpa [m, b] using!
      exp_integral_upperGammaCenteredTruncatedKernel_eq_product
        hℓ hη T n
  have hphase :
      Complex.exp
        (-Complex.I *
          (((b *
            (∑ k ∈ Finset.range (n + 1),
              (m + (k : ℝ))⁻¹) : ℝ) : ℂ))) =
        Complex.exp
          (-Complex.I *
            ((b * Real.log (n : ℝ) : ℝ) : ℂ)) *
          Complex.exp
            (Complex.I *
              (((b *
                (Real.log (n : ℝ) -
                  ∑ k ∈ Finset.range (n + 1),
                    (m + (k : ℝ))⁻¹) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change
    Complex.exp
      (∫ a : ℝ in Ioi 0,
        upperGammaCenteredTruncatedKernel ℓ η T n a) =
      (Complex.GammaSeq
          ((m : ℂ) - Complex.I * (b : ℂ)) n /
        Complex.GammaSeq (m : ℂ) n) *
        Complex.exp
          (Complex.I *
            (((b *
              (Real.log (n : ℝ) -
                ∑ k ∈ Finset.range (n + 1),
                  (m + (k : ℝ))⁻¹) : ℝ) : ℂ)))
  calc
    Complex.exp
      (∫ a : ℝ in Ioi 0,
        upperGammaCenteredTruncatedKernel ℓ η T n a) =
        (∏ k ∈ Finset.range (n + 1),
          (((m : ℂ) + (k : ℂ)) /
            ((m : ℂ) - Complex.I * (b : ℂ) +
              (k : ℂ)))) *
          Complex.exp
            (-Complex.I *
              (((b *
                (∑ k ∈ Finset.range (n + 1),
                  (m + (k : ℝ))⁻¹) : ℝ) : ℂ))) := hproduct
    _ = (Complex.exp
          (-Complex.I *
            ((b * Real.log (n : ℝ) : ℝ) : ℂ)) *
          (∏ k ∈ Finset.range (n + 1),
            (((m : ℂ) + (k : ℂ)) /
              ((m : ℂ) - Complex.I * (b : ℂ) +
                (k : ℂ))))) *
          Complex.exp
            (Complex.I *
              (((b *
                (Real.log (n : ℝ) -
                  ∑ k ∈ Finset.range (n + 1),
                    (m + (k : ℝ))⁻¹) : ℝ) : ℂ))) := by
      rw [hphase]
      ring
    _ = (Complex.GammaSeq
          ((m : ℂ) - Complex.I * (b : ℂ)) n /
        Complex.GammaSeq (m : ℂ) n) *
        Complex.exp
          (Complex.I *
            (((b *
              (Real.log (n : ℝ) -
                ∑ k ∈ Finset.range (n + 1),
                  (m + (k : ℝ))⁻¹) : ℝ) : ℂ))) := by
      rw [upperGammaEuler_centered_ratio hm b hn]

theorem exp_upperGammaCenteredPhase
    {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (T : ℝ) :
    Complex.exp (upperGammaCenteredPhase ℓ η T) =
      (Complex.Gamma
          (((ℓ * η / 2 : ℝ) : ℂ) -
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ)) /
        (Real.Gamma (ℓ * η / 2) : ℂ)) *
        Complex.exp
          (Complex.I *
            ((ℓ * T / 2 *
              saddleDigamma (ℓ * η / 2) : ℝ) : ℂ)) := by
  classical
  let m : ℝ := ℓ * η / 2
  let b : ℝ := ℓ * T / 2
  have hm : 0 < m := by
    try dsimp [m]
    positivity
  have hden : Complex.Gamma (m : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos
      (by simpa using! hm)
  have hgamma :
      Tendsto
        (fun n : ℕ =>
          Complex.GammaSeq
              ((m : ℂ) - Complex.I * (b : ℂ)) n /
            Complex.GammaSeq (m : ℂ) n)
        atTop
        (𝓝 (Complex.Gamma
              ((m : ℂ) - Complex.I * (b : ℂ)) /
            Complex.Gamma (m : ℂ))) := by
    exact
      (Complex.GammaSeq_tendsto_Gamma
        ((m : ℂ) - Complex.I * (b : ℂ))).div
          (Complex.GammaSeq_tendsto_Gamma (m : ℂ))
          hden
  have hcorrection :
      Tendsto
        (fun n : ℕ =>
          Complex.exp
            (Complex.I *
              (((b *
                (Real.log (n : ℝ) -
                  ∑ k ∈ Finset.range (n + 1),
                    (m + (k : ℝ))⁻¹) : ℝ) : ℂ))))
        atTop
        (𝓝
          (Complex.exp
            (Complex.I *
              ((b * saddleDigamma m : ℝ) : ℂ)))) := by
    have hreal :=
      (tendsto_saddleEulerHarmonicCorrection hm).const_mul b
    have hcomplex := hreal.ofReal
    have himag := hcomplex.const_mul Complex.I
    simpa only [Function.comp_apply] using! himag.cexp
  have hright := hgamma.mul hcorrection
  have hleft :=
    (tendsto_integral_upperGammaCenteredTruncatedKernel
      hℓ hη T).cexp
  have hfinite :
      (fun n : ℕ =>
        Complex.exp
          (∫ a : ℝ in Ioi 0,
            upperGammaCenteredTruncatedKernel ℓ η T n a)) =ᶠ[atTop]
      (fun n : ℕ =>
        (Complex.GammaSeq
            ((m : ℂ) - Complex.I * (b : ℂ)) n /
          Complex.GammaSeq (m : ℂ) n) *
          Complex.exp
            (Complex.I *
              (((b *
                (Real.log (n : ℝ) -
                  ∑ k ∈ Finset.range (n + 1),
                    (m + (k : ℝ))⁻¹) : ℝ) : ℂ)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)]
      with n hn
    simpa [m, b] using!
      exp_integral_upperGammaCenteredTruncatedKernel
        hℓ hη T hn
  have hmatch :=
    Filter.Tendsto.congr' hfinite.symm hright
  have hidentity := tendsto_nhds_unique hleft hmatch
  rw [Complex.Gamma_ofReal] at hidentity
  exact hidentity

end

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

def saddleSourceStationaryLogRadius
    (ε ℓ u : ℝ) : ℝ :=
  -(Real.log Real.pi) / 2 +
    saddleDigamma (ℓ * (1 + u) / 2) / 2 +
      saddleSourceShellDerivative ε u

theorem saddleSourceStationaryLogRadius_eq_saddleLogRadius
    (ε : ℝ) (d : ℕ) (u : ℝ) :
    saddleSourceStationaryLogRadius ε ((d : ℝ) / 2) u =
      saddleLogRadius ε d u := by
  rw [saddleLogRadius_eq_digamma_add_shellDerivative]
  rfl

def saddleSourceCenteredPhase
    (ε ℓ u T : ℝ) : ℂ :=
  upperGammaCenteredPhase ℓ (1 + u) T +
    saddleSourceShellCenteredPhase ε ℓ u T

theorem saddleSourceCenteredPhase_cubic_remainder_norm_le
    {ε ℓ u : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 < ℓ)
    (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (T : ℝ) :
    ‖saddleSourceCenteredPhase ε ℓ u T +
        ((ℓ * saddleSourceGaussianVariance ε ℓ u / 2 *
          T ^ 2 : ℝ) : ℂ)‖ ≤
      (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
        |T| ^ 3 := by
  have hη : 0 < 1 + u := by linarith
  have hgamma :=
    upperGammaCenteredPhase_cubic_remainder_norm_le
      hℓ hη T
  have hshell :=
    saddleSourceShellCenteredPhase_cubic_remainder_norm_le
      hε hℓ.le horder hmargin u T
  have heq :
      saddleSourceCenteredPhase ε ℓ u T +
          ((ℓ * saddleSourceGaussianVariance ε ℓ u / 2 *
            T ^ 2 : ℝ) : ℂ) =
        (upperGammaCenteredPhase ℓ (1 + u) T +
          ((ℓ * upperGammaVariance ℓ (1 + u) / 2 *
            T ^ 2 : ℝ) : ℂ)) +
        (saddleSourceShellCenteredPhase ε ℓ u T +
          ((ℓ * upperNetShellVariance ε (u - 1) / 2 *
            T ^ 2 : ℝ) : ℂ)) := by
    unfold saddleSourceCenteredPhase
      saddleSourceGaussianVariance upperSaddleVariance
    have harg : 2 + (u - 1) = 1 + u := by ring
    rw [harg]
    push_cast
    ring
  rw [heq]
  calc
    ‖(upperGammaCenteredPhase ℓ (1 + u) T +
          ((ℓ * upperGammaVariance ℓ (1 + u) / 2 *
            T ^ 2 : ℝ) : ℂ)) +
        (saddleSourceShellCenteredPhase ε ℓ u T +
          ((ℓ * upperNetShellVariance ε (u - 1) / 2 *
            T ^ 2 : ℝ) : ℂ))‖ ≤
      ‖upperGammaCenteredPhase ℓ (1 + u) T +
          ((ℓ * upperGammaVariance ℓ (1 + u) / 2 *
            T ^ 2 : ℝ) : ℂ)‖ +
        ‖saddleSourceShellCenteredPhase ε ℓ u T +
          ((ℓ * upperNetShellVariance ε (u - 1) / 2 *
            T ^ 2 : ℝ) : ℂ)‖ :=
          norm_add_le _ _
    _ ≤ (ℓ * upperGammaThirdMoment ℓ (1 + u) / 6) *
          |T| ^ 3 +
        (ℓ * upperNetShellThirdMoment ε (u - 1) / 6) *
          |T| ^ 3 :=
          add_le_add hgamma hshell
    _ = (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
        |T| ^ 3 := by
          unfold upperSaddleThirdMoment
          have harg : 2 + (u - 1) = 1 + u := by ring
          rw [harg]
          ring

theorem saddleSourceContour_piExponential_eq
    (ℓ u T : ℝ) :
    Complex.exp
        (((ℓ : ℂ) - saddleSourceMellinContour ℓ u T) *
          (Real.log Real.pi : ℂ) / 2) =
      (Real.exp (-(ℓ * u) * Real.log Real.pi / 2) : ℂ) *
        Complex.exp
          (Complex.I *
            ((ℓ * T * Real.log Real.pi / 2 : ℝ) : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold saddleSourceMellinContour
  push_cast
  ring

theorem saddleSourceContour_shellExponential_eq
    (ε ℓ u T : ℝ) :
    Complex.exp
        ((ℓ : ℂ) *
          mellinShellPhase ε
            ((T : ℂ) + Complex.I * (u : ℂ))) =
      (Real.exp (ℓ * realHyperbolicShellPhase ε u) : ℂ) *
        Complex.exp
          ((ℓ : ℂ) *
            (mellinShellPhase ε
                ((T : ℂ) + Complex.I * (u : ℂ)) -
              (realHyperbolicShellPhase ε u : ℂ))) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem saddleSourceCenteredEnvelope_eq_gamma_shell
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ)
    (hu : -1 < u)
    (v T : ℝ) :
    saddleSourceCenteredEnvelope ε ℓ u v T =
      (Complex.Gamma
          (((ℓ * (1 + u) / 2 : ℝ) : ℂ) -
            Complex.I * ((ℓ * T / 2 : ℝ) : ℂ)) /
        (Real.Gamma (ℓ * (1 + u) / 2) : ℂ)) *
      Complex.exp
        ((ℓ : ℂ) *
          (mellinShellPhase ε
              ((T : ℂ) + Complex.I * (u : ℂ)) -
            (realHyperbolicShellPhase ε u : ℂ))) *
      (Complex.exp
        (Complex.I *
          ((ℓ * T * Real.log Real.pi / 2 : ℝ) : ℂ)) *
        Complex.exp
          (Complex.I * ((ℓ * T * v : ℝ) : ℂ))) := by
  have hη : 0 < 1 + u := by linarith
  have hm : 0 < ℓ * (1 + u) / 2 := by positivity
  have hG :
      (Real.Gamma (ℓ * (1 + u) / 2) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr
      (Real.Gamma_pos_of_pos hm).ne'
  have hπ :
      (Real.exp (-(ℓ * u) * Real.log Real.pi / 2) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hs :
      (Real.exp (ℓ * realHyperbolicShellPhase ε u) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  unfold saddleSourceCenteredEnvelope
    saddleSourceNormalizedEnvelope saddleMellinEnvelope
    saddleSourceContourEnvelopeScale
  rw [saddleSourceMellinContour_shellArgument hℓ,
    saddleSourceMellinContour_gammaArgument,
    saddleSourceContour_piExponential_eq,
    saddleSourceContour_shellExponential_eq]
  push_cast
  field_simp [hπ, hG, hs]

theorem saddleSourceStationaryFrequencyPhase_eq
    (ε ℓ u T : ℝ) :
    Complex.exp
        (Complex.I *
          ((ℓ * T * Real.log Real.pi / 2 : ℝ) : ℂ)) *
      Complex.exp
        (Complex.I *
          ((ℓ * T *
            saddleSourceStationaryLogRadius ε ℓ u : ℝ) : ℂ)) =
    Complex.exp
        (Complex.I *
          ((ℓ * T / 2 *
            saddleDigamma (ℓ * (1 + u) / 2) : ℝ) : ℂ)) *
      Complex.exp
        (Complex.I *
          ((ℓ * T * saddleSourceShellDerivative ε u : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold saddleSourceStationaryLogRadius
  push_cast
  ring

theorem exp_saddleSourceShellCenteredPhase
    (ε ℓ u T : ℝ) :
    Complex.exp (saddleSourceShellCenteredPhase ε ℓ u T) =
      Complex.exp
        ((ℓ : ℂ) *
          (mellinShellPhase ε
              ((T : ℂ) + Complex.I * (u : ℂ)) -
            (realHyperbolicShellPhase ε u : ℂ))) *
        Complex.exp
          (Complex.I *
            ((ℓ * T * saddleSourceShellDerivative ε u : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  unfold saddleSourceShellCenteredPhase
  push_cast
  ring

theorem saddleSourceCenteredEnvelope_stationary_eq_exp_phase
    {ε ℓ u : ℝ}
    (hℓ : 0 < ℓ)
    (hu : -1 < u)
    (T : ℝ) :
    saddleSourceCenteredEnvelope ε ℓ u
        (saddleSourceStationaryLogRadius ε ℓ u) T =
      Complex.exp (saddleSourceCenteredPhase ε ℓ u T) := by
  have hη : 0 < 1 + u := by linarith
  rw [saddleSourceCenteredEnvelope_eq_gamma_shell
    hℓ hu]
  rw [saddleSourceStationaryFrequencyPhase_eq]
  unfold saddleSourceCenteredPhase
  rw [Complex.exp_add,
    exp_upperGammaCenteredPhase hℓ hη T,
    exp_saddleSourceShellCenteredPhase]
  ring

def saddleSourceGaussianPhaseRemainder
    (ε ℓ u T : ℝ) : ℂ :=
  saddleSourceCenteredPhase ε ℓ u T +
    ((ℓ * saddleSourceGaussianVariance ε ℓ u / 2 *
      T ^ 2 : ℝ) : ℂ)

theorem exp_saddleSourceCenteredPhase_eq_gaussian_mul
    (ε ℓ u T : ℝ) :
    Complex.exp (saddleSourceCenteredPhase ε ℓ u T) =
      (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
        Complex.exp
          (saddleSourceGaussianPhaseRemainder ε ℓ u T) := by
  unfold saddleSourceGaussianKernel
    saddleSourceGaussianPhaseRemainder
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem saddleSourceCenteredEnvelope_stationary_gaussian_error_le
    {ε ℓ u : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 < ℓ)
    (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (T : ℝ)
    (hsmall :
      (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
        |T| ^ 3 ≤ 1) :
    ‖saddleSourceCenteredEnvelope ε ℓ u
        (saddleSourceStationaryLogRadius ε ℓ u) T -
      (saddleSourceGaussianKernel ε ℓ u T : ℂ)‖ ≤
      2 * saddleSourceGaussianKernel ε ℓ u T *
        ((ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
          |T| ^ 3) := by
  let R : ℂ := saddleSourceGaussianPhaseRemainder ε ℓ u T
  let q : ℝ :=
    (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
      |T| ^ 3
  have hR : ‖R‖ ≤ q := by
    exact saddleSourceCenteredPhase_cubic_remainder_norm_le
      hε hℓ hu horder hmargin T
  have hRone : ‖R‖ ≤ 1 := hR.trans hsmall
  have hg : 0 < saddleSourceGaussianKernel ε ℓ u T := by
    unfold saddleSourceGaussianKernel
    exact Real.exp_pos _
  rw [saddleSourceCenteredEnvelope_stationary_eq_exp_phase
    hℓ hu T,
    exp_saddleSourceCenteredPhase_eq_gaussian_mul]
  have hfactor :
      (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
          Complex.exp R -
        (saddleSourceGaussianKernel ε ℓ u T : ℂ) =
      (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
        (Complex.exp R - 1) := by
    ring
  change
    ‖(saddleSourceGaussianKernel ε ℓ u T : ℂ) *
          Complex.exp R -
        (saddleSourceGaussianKernel ε ℓ u T : ℂ)‖ ≤
      2 * saddleSourceGaussianKernel ε ℓ u T * q
  rw [hfactor, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hg]
  calc
    saddleSourceGaussianKernel ε ℓ u T *
        ‖Complex.exp R - 1‖ ≤
      saddleSourceGaussianKernel ε ℓ u T *
        (2 * ‖R‖) :=
      mul_le_mul_of_nonneg_left
        (Complex.norm_exp_sub_one_le hRone) hg.le
    _ ≤ saddleSourceGaussianKernel ε ℓ u T *
        (2 * q) := by
      gcongr
    _ = 2 * saddleSourceGaussianKernel ε ℓ u T * q := by
      ring

end

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

theorem saddleSourceCenteredPolynomial_centralGaussianError_le
    {ε ℓ u R q p : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hqone : q ≤ 1)
    (hp : 0 ≤ p)
    (P : ℂ → ℂ)
    (hsource : Integrable (fun T : ℝ =>
      saddleSourceCenteredEnvelope ε ℓ u
        (saddleSourceStationaryLogRadius ε ℓ u) T *
          P ((T : ℂ) + Complex.I * (u : ℂ))))
    (hcubic : ∀ T : ℝ, |T| ≤ R →
      (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
        |T| ^ 3 ≤ q)
    (hpoly : ∀ T : ℝ, |T| ≤ R →
      ‖P ((T : ℂ) + Complex.I * (u : ℂ)) -
        P (Complex.I * (u : ℂ))‖ ≤
          p * ‖P (Complex.I * (u : ℂ))‖) :
    ‖∫ T : ℝ in Icc (-R) R,
        (saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T *
          P ((T : ℂ) + Complex.I * (u : ℂ)) -
            (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
              P (Complex.I * (u : ℂ)))‖ ≤
      (2 * q + (1 + 2 * q) * p) *
        ‖P (Complex.I * (u : ℂ))‖ *
          ∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T := by
  have _hR : 0 ≤ R := hR
  let z : ℂ := Complex.I * (u : ℂ)
  let c : ℝ :=
    (2 * q + (1 + 2 * q) * p) * ‖P z‖
  have hc : 0 ≤ c := by
    try dsimp [c]
    positivity
  have hgaussian := saddleSourceGaussianKernel_integrable hℓ hV
  have hgaussianPoly : Integrable (fun T : ℝ =>
      (saddleSourceGaussianKernel ε ℓ u T : ℂ) * P z) :=
    hgaussian.ofReal.mul_const (P z)
  have hintegrable : Integrable (fun T : ℝ =>
      saddleSourceCenteredEnvelope ε ℓ u
          (saddleSourceStationaryLogRadius ε ℓ u) T *
        P ((T : ℂ) + z) -
          (saddleSourceGaussianKernel ε ℓ u T : ℂ) * P z) := by
    exact hsource.sub hgaussianPoly
  have hmajor : Integrable
      (fun T : ℝ => c * saddleSourceGaussianKernel ε ℓ u T) :=
    hgaussian.const_mul c
  have hpoint : ∀ T ∈ Icc (-R) R,
      ‖saddleSourceCenteredEnvelope ε ℓ u
          (saddleSourceStationaryLogRadius ε ℓ u) T *
        P ((T : ℂ) + z) -
          (saddleSourceGaussianKernel ε ℓ u T : ℂ) * P z‖ ≤
        c * saddleSourceGaussianKernel ε ℓ u T := by
    intro T hT
    have hTabs : |T| ≤ R :=
      (abs_le).mpr ⟨hT.1, hT.2⟩
    have hthird := hcubic T hTabs
    have hsmall :
        (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
          |T| ^ 3 ≤ 1 := hthird.trans hqone
    have henv :=
      saddleSourceCenteredEnvelope_stationary_gaussian_error_le
        hε hℓ hu horder hmargin T hsmall
    have henvq :
        ‖saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T -
          (saddleSourceGaussianKernel ε ℓ u T : ℂ)‖ ≤
          2 * saddleSourceGaussianKernel ε ℓ u T * q := by
      calc
        ‖saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T -
          (saddleSourceGaussianKernel ε ℓ u T : ℂ)‖ ≤
          2 * saddleSourceGaussianKernel ε ℓ u T *
            ((ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
              |T| ^ 3) := henv
        _ ≤ 2 * saddleSourceGaussianKernel ε ℓ u T * q := by
          exact mul_le_mul_of_nonneg_left hthird (by
            unfold saddleSourceGaussianKernel
            positivity)
    have hpolyT :
        ‖P ((T : ℂ) + z) - P z‖ ≤ p * ‖P z‖ := by
      exact hpoly T hTabs
    have hpolynorm :
        ‖P ((T : ℂ) + z)‖ ≤ (1 + p) * ‖P z‖ := by
      calc
        ‖P ((T : ℂ) + z)‖ =
          ‖(P ((T : ℂ) + z) - P z) + P z‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖P ((T : ℂ) + z) - P z‖ + ‖P z‖ :=
          norm_add_le _ _
        _ ≤ p * ‖P z‖ + ‖P z‖ := by
          gcongr
        _ = (1 + p) * ‖P z‖ := by ring
    have hg : 0 ≤ saddleSourceGaussianKernel ε ℓ u T := by
      unfold saddleSourceGaussianKernel
      exact (Real.exp_pos _).le
    have hdecomp :
        saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T *
          P ((T : ℂ) + z) -
            (saddleSourceGaussianKernel ε ℓ u T : ℂ) * P z =
          (saddleSourceCenteredEnvelope ε ℓ u
              (saddleSourceStationaryLogRadius ε ℓ u) T -
            (saddleSourceGaussianKernel ε ℓ u T : ℂ)) *
              P ((T : ℂ) + z) +
            (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
              (P ((T : ℂ) + z) - P z) := by
      ring
    rw [hdecomp]
    calc
      ‖(saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T -
          (saddleSourceGaussianKernel ε ℓ u T : ℂ)) *
            P ((T : ℂ) + z) +
          (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
            (P ((T : ℂ) + z) - P z)‖ ≤
        ‖(saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T -
          (saddleSourceGaussianKernel ε ℓ u T : ℂ)) *
            P ((T : ℂ) + z)‖ +
          ‖(saddleSourceGaussianKernel ε ℓ u T : ℂ) *
            (P ((T : ℂ) + z) - P z)‖ :=
          norm_add_le _ _
      _ = ‖saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T -
          (saddleSourceGaussianKernel ε ℓ u T : ℂ)‖ *
            ‖P ((T : ℂ) + z)‖ +
          saddleSourceGaussianKernel ε ℓ u T *
            ‖P ((T : ℂ) + z) - P z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hg]
      _ ≤ (2 * saddleSourceGaussianKernel ε ℓ u T * q) *
            ((1 + p) * ‖P z‖) +
          saddleSourceGaussianKernel ε ℓ u T *
            (p * ‖P z‖) := by
          gcongr
      _ = c * saddleSourceGaussianKernel ε ℓ u T := by
        try dsimp [c]
        ring
  have hcomparison := setIntegral_mono_on
    hintegrable.norm.integrableOn hmajor.integrableOn
      measurableSet_Icc hpoint
  have hnonnegative :
      0 ≤ᵐ[(volume : Measure ℝ)]
        (fun T : ℝ => c * saddleSourceGaussianKernel ε ℓ u T) := by
    exact Filter.Eventually.of_forall (fun T =>
      mul_nonneg hc (Real.exp_pos _).le)
  calc
    ‖∫ T : ℝ in Icc (-R) R,
        (saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T *
          P ((T : ℂ) + Complex.I * (u : ℂ)) -
            (saddleSourceGaussianKernel ε ℓ u T : ℂ) *
              P (Complex.I * (u : ℂ)))‖ ≤
      ∫ T : ℝ in Icc (-R) R,
        ‖saddleSourceCenteredEnvelope ε ℓ u
            (saddleSourceStationaryLogRadius ε ℓ u) T *
          P ((T : ℂ) + z) -
            (saddleSourceGaussianKernel ε ℓ u T : ℂ) * P z‖ := by
      exact MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ T : ℝ in Icc (-R) R,
      c * saddleSourceGaussianKernel ε ℓ u T := hcomparison
    _ ≤ ∫ T : ℝ,
      c * saddleSourceGaussianKernel ε ℓ u T :=
        setIntegral_le_integral hmajor hnonnegative
    _ = (2 * q + (1 + 2 * q) * p) *
        ‖P (Complex.I * (u : ℂ))‖ *
          ∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T := by
      rw [integral_const_mul]

theorem saddleSourceCenteredPlusIntegrand_centralGaussianError_le
    {ε ℓ u R q p : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hqone : q ≤ 1)
    (hp : 0 ≤ p)
    (hcubic : ∀ T : ℝ, |T| ≤ R →
      (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
        |T| ^ 3 ≤ q)
    (hpoly : ∀ T : ℝ, |T| ≤ R →
      ‖plusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ)) -
        plusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
          p * ‖plusPolynomial ε (Complex.I * (u : ℂ))‖) :
    ‖∫ T : ℝ in Icc (-R) R,
        (saddleSourceCenteredPlusIntegrand ε ℓ u
          (saddleSourceStationaryLogRadius ε ℓ u) T -
            saddleSourceGaussianPlusIntegrand ε ℓ u T)‖ ≤
      (2 * q + (1 + 2 * q) * p) *
        ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ *
          ∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T := by
  exact saddleSourceCenteredPolynomial_centralGaussianError_le
    hε hℓ hu horder hmargin hV hR hq hqone hp
    (plusPolynomial ε)
    (saddleSourceCenteredPlusIntegrand_integrable
      hε hℓ hu horder (saddleSourceStationaryLogRadius ε ℓ u))
    hcubic hpoly

theorem saddleSourceCenteredMinusIntegrand_centralGaussianError_le
    {ε ℓ u R q p : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
      0 ≤ shortMargin ε a)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hqone : q ≤ 1)
    (hp : 0 ≤ p)
    (hcubic : ∀ T : ℝ, |T| ≤ R →
      (ℓ * upperSaddleThirdMoment ε ℓ (u - 1) / 6) *
        |T| ^ 3 ≤ q)
    (hpoly : ∀ T : ℝ, |T| ≤ R →
      ‖minusPolynomial ε
          ((T : ℂ) + Complex.I * (u : ℂ)) -
        minusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
          p * ‖minusPolynomial ε (Complex.I * (u : ℂ))‖) :
    ‖∫ T : ℝ in Icc (-R) R,
        (saddleSourceCenteredMinusIntegrand ε ℓ u
          (saddleSourceStationaryLogRadius ε ℓ u) T -
            saddleSourceGaussianMinusIntegrand ε ℓ u T)‖ ≤
      (2 * q + (1 + 2 * q) * p) *
        ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ *
          ∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T := by
  exact saddleSourceCenteredPolynomial_centralGaussianError_le
    hε hℓ hu horder hmargin hV hR hq hqone hp
    (minusPolynomial ε)
    (saddleSourceCenteredMinusIntegrand_integrable
      hε hℓ hu horder (saddleSourceStationaryLogRadius ε ℓ u))
    hcubic hpoly

end

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

def saddleGaussianTailWeight (T : ℝ) : ℝ :=
  1 + |T| ^ 3

theorem saddleGaussianTailWeight_nonneg (T : ℝ) :
    0 ≤ saddleGaussianTailWeight T := by
  unfold saddleGaussianTailWeight
  positivity

theorem saddle_abs_le_exp_sq (T : ℝ) :
    |T| ≤ Real.exp (T ^ 2) := by
  have hsquare : (|T| - 1) ^ 2 ≥ 0 := sq_nonneg _
  have habs : |T| ^ 2 = T ^ 2 := sq_abs T
  have hlinear : |T| ≤ 1 + T ^ 2 := by
    nlinarith [abs_nonneg T, sq_nonneg T]
  exact hlinear.trans (by
    simpa [add_comm] using! Real.add_one_le_exp (T ^ 2))

theorem saddleGaussianTailWeight_le_two_exp_three_sq (T : ℝ) :
    saddleGaussianTailWeight T ≤
      2 * Real.exp (3 * T ^ 2) := by
  have habs := saddle_abs_le_exp_sq T
  have hcube : |T| ^ 3 ≤ (Real.exp (T ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg T) habs 3
  have hexpcube : (Real.exp (T ^ 2)) ^ 3 =
      Real.exp (3 * T ^ 2) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hone : 1 ≤ Real.exp (3 * T ^ 2) := by
    exact (Real.one_le_exp_iff).mpr (by positivity)
  unfold saddleGaussianTailWeight
  rw [hexpcube] at hcube
  linarith

theorem saddleGaussianTailWeight_le_two_exp_three_abs (T : ℝ) :
    saddleGaussianTailWeight T ≤
      2 * Real.exp (3 * |T|) := by
  have hlinear : |T| ≤ Real.exp |T| := by
    calc
      |T| ≤ 1 + |T| := by linarith
      _ ≤ Real.exp |T| := by
        simpa [add_comm] using! Real.add_one_le_exp |T|
  have hcube : |T| ^ 3 ≤ (Real.exp |T|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg T) hlinear 3
  have hexpcube : (Real.exp |T|) ^ 3 =
      Real.exp (3 * |T|) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hone : 1 ≤ Real.exp (3 * |T|) := by
    exact (Real.one_le_exp_iff).mpr (by positivity)
  unfold saddleGaussianTailWeight
  rw [hexpcube] at hcube
  linarith

theorem saddle_integral_exp_neg_mul_abs
    {a : ℝ} (ha : 0 < a) :
    (∫ T : ℝ, Real.exp (-a * |T|)) = 2 / a := by
  have hhalf := integral_exp_mul_Ioi
    (neg_lt_zero.mpr ha) (0 : ℝ)
  calc
    (∫ T : ℝ, Real.exp (-a * |T|)) =
        2 * ∫ T : ℝ in Ioi (0 : ℝ),
          Real.exp (-a * T) :=
      (integral_comp_abs
        (f := fun T : ℝ => Real.exp (-a * T)))
    _ = 2 / a := by
      rw [hhalf]
      simp [div_eq_mul_inv]

theorem saddleGaussianTailWeight_mul_gaussian_integrable
    {k : ℝ} (hk : 0 < k) :
    Integrable
      (fun T : ℝ =>
        saddleGaussianTailWeight T *
          Real.exp (-k * T ^ 2)) := by
  have hzero := integrable_exp_neg_mul_sq hk
  have hthree := integrable_rpow_mul_exp_neg_mul_sq
    hk (s := (3 : ℝ)) (by norm_num)
  have hpolynomial : Integrable
      (fun T : ℝ => T ^ 3 * Real.exp (-k * T ^ 2)) := by
    simpa [Real.rpow_natCast] using! hthree
  have hsum := hzero.add hpolynomial.norm
  apply hsum.congr
  filter_upwards [] with T
  simp [saddleGaussianTailWeight, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), add_mul]

theorem saddleGaussianTailWeight_mul_exp_abs_integrable
    {k : ℝ} (hk : 0 < k) :
    Integrable
      (fun T : ℝ =>
        saddleGaussianTailWeight T *
          Real.exp (-k * |T|)) := by
  have hzero := integrable_exp_neg_mul_abs hk
  have hthree := integrable_abs_pow_mul_exp_neg_mul_abs 3 hk
  have hsum := hzero.add hthree
  apply hsum.congr
  filter_upwards [] with T
  simp [saddleGaussianTailWeight, add_mul]

def saddleGaussianTailSet (R : ℝ) : Set ℝ :=
  {T : ℝ | R ≤ |T|}

theorem saddleGaussianTailSet_measurable (R : ℝ) :
    MeasurableSet (saddleGaussianTailSet R) := by
  unfold saddleGaussianTailSet
  exact measurableSet_le measurable_const (continuous_id.abs.measurable : Measurable (fun x : ℝ => |x|))

theorem saddleGaussian_cubic_tail_integral_le
    {k R : ℝ} (hk : 6 ≤ k) (hR : 0 ≤ R) :
    (∫ T : ℝ in saddleGaussianTailSet R,
      saddleGaussianTailWeight T *
        Real.exp (-k * T ^ 2)) ≤
      2 * Real.exp (-(k / 4) * R ^ 2) *
        Real.sqrt (Real.pi / (k / 4)) := by
  have hkpos : 0 < k := by linarith
  have hquarter : 0 < k / 4 := by positivity
  let c : ℝ := 2 * Real.exp (-(k / 4) * R ^ 2)
  have hc : 0 ≤ c := by
    try dsimp [c]
    positivity
  have hsource :=
    saddleGaussianTailWeight_mul_gaussian_integrable hkpos
  have hgaussian := integrable_exp_neg_mul_sq hquarter
  have hmajor : Integrable
      (fun T : ℝ => c * Real.exp (-(k / 4) * T ^ 2)) :=
    hgaussian.const_mul c
  have hpoint : ∀ T ∈ saddleGaussianTailSet R,
      saddleGaussianTailWeight T * Real.exp (-k * T ^ 2) ≤
        c * Real.exp (-(k / 4) * T ^ 2) := by
    intro T hT
    change R ≤ |T| at hT
    have hsq : R ^ 2 ≤ T ^ 2 := by
      have h := pow_le_pow_left₀ hR hT 2
      simpa [sq_abs] using! h
    have hexponent :
        3 * T ^ 2 + (-k * T ^ 2) ≤
          (-(k / 4) * R ^ 2) +
            (-(k / 4) * T ^ 2) := by
      nlinarith [
        mul_nonneg (show 0 ≤ k - 6 by linarith)
          (sq_nonneg T),
        mul_nonneg (show 0 ≤ k by linarith)
          (show 0 ≤ T ^ 2 - R ^ 2 by linarith)]
    calc
      saddleGaussianTailWeight T * Real.exp (-k * T ^ 2) ≤
          (2 * Real.exp (3 * T ^ 2)) *
            Real.exp (-k * T ^ 2) := by
              gcongr
              exact saddleGaussianTailWeight_le_two_exp_three_sq T
      _ = 2 * Real.exp
          (3 * T ^ 2 + (-k * T ^ 2)) := by
            rw [Real.exp_add]
            ring
      _ ≤ 2 * Real.exp
          (-(k / 4) * R ^ 2 +
            (-(k / 4) * T ^ 2)) := by
              gcongr
      _ = c * Real.exp (-(k / 4) * T ^ 2) := by
            try dsimp [c]
            rw [Real.exp_add]
            ring
  have hcompare := setIntegral_mono_on
    hsource.integrableOn hmajor.integrableOn
    (saddleGaussianTailSet_measurable R) hpoint
  have hnonnegative :
      0 ≤ᵐ[(volume : Measure ℝ)]
        (fun T : ℝ => c * Real.exp (-(k / 4) * T ^ 2)) :=
    Filter.Eventually.of_forall fun T =>
      mul_nonneg hc (Real.exp_pos _).le
  calc
    (∫ T : ℝ in saddleGaussianTailSet R,
      saddleGaussianTailWeight T *
        Real.exp (-k * T ^ 2)) ≤
      ∫ T : ℝ in saddleGaussianTailSet R,
        c * Real.exp (-(k / 4) * T ^ 2) := hcompare
    _ ≤ ∫ T : ℝ,
        c * Real.exp (-(k / 4) * T ^ 2) :=
      setIntegral_le_integral hmajor hnonnegative
    _ = 2 * Real.exp (-(k / 4) * R ^ 2) *
        Real.sqrt (Real.pi / (k / 4)) := by
      rw [integral_const_mul, integral_gaussian]

theorem saddleExponential_cubic_tail_integral_le
    {k R : ℝ} (hk : 6 ≤ k) (hR : 0 ≤ R) :
    (∫ T : ℝ in saddleGaussianTailSet R,
      saddleGaussianTailWeight T *
        Real.exp (-k * |T|)) ≤
      2 * Real.exp (-(k / 4) * R) *
        (2 / (k / 4)) := by
  have hkpos : 0 < k := by linarith
  have hquarter : 0 < k / 4 := by positivity
  let c : ℝ := 2 * Real.exp (-(k / 4) * R)
  have hc : 0 ≤ c := by
    try dsimp [c]
    positivity
  have hsource :=
    saddleGaussianTailWeight_mul_exp_abs_integrable hkpos
  have habs := integrable_exp_neg_mul_abs hquarter
  have hmajor : Integrable
      (fun T : ℝ => c * Real.exp (-(k / 4) * |T|)) :=
    habs.const_mul c
  have hpoint : ∀ T ∈ saddleGaussianTailSet R,
      saddleGaussianTailWeight T * Real.exp (-k * |T|) ≤
        c * Real.exp (-(k / 4) * |T|) := by
    intro T hT
    change R ≤ |T| at hT
    have hTabs : 0 ≤ |T| := hR.trans hT
    have hexponent :
        3 * |T| + (-k * |T|) ≤
          (-(k / 4) * R) + (-(k / 4) * |T|) := by
      nlinarith [
        mul_nonneg (show 0 ≤ k - 6 by linarith)
          hTabs,
        mul_nonneg (show 0 ≤ k by linarith)
          (show 0 ≤ |T| - R by linarith)]
    calc
      saddleGaussianTailWeight T * Real.exp (-k * |T|) ≤
          (2 * Real.exp (3 * |T|)) *
            Real.exp (-k * |T|) := by
              gcongr
              exact saddleGaussianTailWeight_le_two_exp_three_abs T
      _ = 2 * Real.exp
          (3 * |T| + (-k * |T|)) := by
            rw [Real.exp_add]
            ring
      _ ≤ 2 * Real.exp
          (-(k / 4) * R + (-(k / 4) * |T|)) := by
              gcongr
      _ = c * Real.exp (-(k / 4) * |T|) := by
            try dsimp [c]
            rw [Real.exp_add]
            ring
  have hcompare := setIntegral_mono_on
    hsource.integrableOn hmajor.integrableOn
    (saddleGaussianTailSet_measurable R) hpoint
  have hnonnegative :
      0 ≤ᵐ[(volume : Measure ℝ)]
        (fun T : ℝ => c * Real.exp (-(k / 4) * |T|)) :=
    Filter.Eventually.of_forall fun T =>
      mul_nonneg hc (Real.exp_pos _).le
  calc
    (∫ T : ℝ in saddleGaussianTailSet R,
      saddleGaussianTailWeight T *
        Real.exp (-k * |T|)) ≤
      ∫ T : ℝ in saddleGaussianTailSet R,
        c * Real.exp (-(k / 4) * |T|) := hcompare
    _ ≤ ∫ T : ℝ,
        c * Real.exp (-(k / 4) * |T|) :=
      setIntegral_le_integral hmajor hnonnegative
    _ = 2 * Real.exp (-(k / 4) * R) *
        (2 / (k / 4)) := by
      rw [integral_const_mul,
        saddle_integral_exp_neg_mul_abs hquarter]

def saddleGaussianOuterPhi
    (B Q c ℓ δ : ℝ) : ℝ :=
  (B + 1) / 2 * δ + 4 * Real.log (2 + δ) -
    c * ℓ * Q * Real.exp (B * δ)

theorem saddleGaussianOuterPhi_le_endpointBarrier
    {B Q c ℓ δ₀ δ : ℝ}
    (hB : 0 < B) (hQ : 0 < Q) (hc : 0 < c)
    (hℓ : 0 ≤ ℓ) (hδ₀ : 0 ≤ δ₀) (hδ : δ₀ ≤ δ)
    (hscale :
      (B + 1) / 2 + 4 ≤
        c * ℓ * Q * B * Real.exp (B * δ₀)) :
    saddleGaussianOuterPhi B Q c ℓ δ ≤
      ((B + 1) / 2 + 4) * δ₀ + 4 -
        c * ℓ * Q * Real.exp (B * δ₀) := by
  have hδnonneg : 0 ≤ δ := hδ₀.trans hδ
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 2 + δ by linarith)
  have hexpstep :
      Real.exp (B * δ₀) *
          (1 + B * (δ - δ₀)) ≤
        Real.exp (B * δ) := by
    calc
      Real.exp (B * δ₀) *
          (1 + B * (δ - δ₀)) ≤
        Real.exp (B * δ₀) *
          Real.exp (B * (δ - δ₀)) := by
            gcongr
            simpa [add_comm] using!
              Real.add_one_le_exp (B * (δ - δ₀))
      _ = Real.exp (B * δ) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hdifference :
      Real.exp (B * δ₀) * (B * (δ - δ₀)) ≤
        Real.exp (B * δ) - Real.exp (B * δ₀) := by
    nlinarith
  have hcoefficient : 0 ≤ c * ℓ * Q := by
    apply (mul_nonneg_iff_of_pos_right hB).mp
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hc.le hℓ) hQ.le) hB.le
  have hexpscaled :=
    mul_le_mul_of_nonneg_left hdifference hcoefficient
  have hlinearscaled :=
    mul_le_mul_of_nonneg_right hscale
      (show 0 ≤ δ - δ₀ by linarith)
  unfold saddleGaussianOuterPhi
  nlinarith

theorem eventually_saddleGaussianOuterPhi_uniform
    {B Q c δ₀ : ℝ}
    (hB : 0 < B) (hQ : 0 < Q) (hc : 0 < c)
    (hδ₀ : 0 ≤ δ₀) :
    ∀ κ : ℝ, 0 < κ →
      ∀ᶠ ℓ : ℝ in atTop,
        ∀ δ : ℝ, δ₀ ≤ δ →
          Real.sqrt ℓ *
              Real.exp (saddleGaussianOuterPhi B Q c ℓ δ) < κ := by
  let s : ℝ := c * Q * Real.exp (B * δ₀)
  let A : ℝ := (B + 1) / 2 + 4
  have hs : 0 < s := by
    try dsimp [s]
    positivity
  have htendsto : Tendsto
      (fun ℓ : ℝ =>
        Real.sqrt ℓ *
          Real.exp (A * δ₀ + 4 - s * ℓ))
      atTop (𝓝 (0 : ℝ)) := by
    have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (1 / 2 : ℝ) s hs
    have hscaled : Tendsto
        (fun ℓ : ℝ =>
          Real.exp (A * δ₀ + 4) *
            (ℓ ^ (1 / 2 : ℝ) * Real.exp (-s * ℓ)))
        atTop (𝓝 (0 : ℝ)) := by
      convert!
        (tendsto_const_nhds
          (x := Real.exp (A * δ₀ + 4))).mul hbase using 1; simp
    apply hscaled.congr'
    filter_upwards [] with ℓ
    symm
    rw [Real.sqrt_eq_rpow]
    have hexp :
        Real.exp (A * δ₀ + 4 - s * ℓ) =
          Real.exp (A * δ₀ + 4) *
            Real.exp (-s * ℓ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  intro κ hκ
  have hsmall := htendsto.eventually
    (Iio_mem_nhds hκ)
  have hthreshold :
      ∀ᶠ ℓ : ℝ in atTop,
        A ≤ c * ℓ * Q * B * Real.exp (B * δ₀) := by
    have hfactor :
        0 < c * Q * B * Real.exp (B * δ₀) := by
      positivity
    filter_upwards
      [eventually_ge_atTop
        (A / (c * Q * B * Real.exp (B * δ₀)))]
      with ℓ hℓ
    apply (div_le_iff₀ hfactor).mp at hℓ
    nlinarith
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hthreshold, hsmall] with ℓ hℓ hscale hbound
  intro δ hδ
  have hphi := saddleGaussianOuterPhi_le_endpointBarrier
    hB hQ hc hℓ hδ₀ hδ hscale
  have hcompare :
      Real.sqrt ℓ *
          Real.exp (saddleGaussianOuterPhi B Q c ℓ δ) ≤
        Real.sqrt ℓ *
          Real.exp (A * δ₀ + 4 - s * ℓ) := by
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg ℓ)
    apply Real.exp_le_exp.mpr
    try dsimp [A, s]
    nlinarith
  exact hcompare.trans_lt hbound

theorem upperPositiveShellVariance_firstBranch_le
    {ε u : ℝ}
    (hε : 0 < ε) (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2) :
    upperPositiveShellVariance ε (u - 1) ≤
      upperPositiveShellVariance ε (ε / 2) := by
  let B : ℝ := shellLocation ε
  have hB : 0 ≤ B := by
    try dsimp [B, shellLocation]
    positivity
  have horder : B ≤ B + 1 := by linarith
  have huabs : |u| ≤ 1 + ε / 2 := by
    apply (abs_le).mpr
    constructor <;> linarith
  have hcont (v : ℝ) : Continuous
      (fun a : ℝ =>
        positiveShellDensity ε a * a ^ 2 *
          Real.cosh (v * a)) := by
    have hdensity := positiveShellDensity_continuous ε
    fun_prop
  have hpoint : ∀ a ∈ Icc B (B + 1),
      positiveShellDensity ε a * a ^ 2 *
          Real.cosh (u * a) ≤
        positiveShellDensity ε a * a ^ 2 *
          Real.cosh ((1 + ε / 2) * a) := by
    intro a ha
    have ha0 : 0 ≤ a := hB.trans ha.1
    have hdensity : 0 ≤ positiveShellDensity ε a := by
      unfold positiveShellDensity
      exact div_nonneg (shellWeight_pos ε).le
        (Real.cosh_pos a).le
    have habs : |u * a| ≤ |(1 + ε / 2) * a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0,
        abs_of_pos (by positivity : 0 < 1 + ε / 2)]
      exact mul_le_mul_of_nonneg_right huabs ha0
    exact mul_le_mul_of_nonneg_left
      (Real.cosh_le_cosh.mpr habs)
      (mul_nonneg hdensity (sq_nonneg a))
  have hmono := intervalIntegral.integral_mono_on
    (μ := volume) horder
    ((hcont u).intervalIntegrable _ _)
    ((hcont (1 + ε / 2)).intervalIntegrable _ _)
    hpoint
  simpa [upperPositiveShellVariance, B] using! hmono

theorem upperFirstBranch_saddleSourceGaussianVariance_upper_bound
    {ε ℓ u : ℝ}
    (hε : 0 < ε)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a)
    (hscale : 1 ≤ ℓ * (1 + u)) :
    saddleSourceGaussianVariance ε ℓ u ≤
      ((3 / 2 : ℝ) +
          (2 + ε / 2) *
            upperPositiveShellVariance ε (ε / 2)) /
        (1 + u) := by
  let η : ℝ := 1 + u
  have hη : 0 < η := by
    try dsimp [η]
    linarith
  have hηupper : η ≤ 2 + ε / 2 := by
    try dsimp [η]
    linarith
  have hgammabound :=
    (upperGammaVariance_bounds hℓ hη).2
  have hsmallterm : 1 / (ℓ * η ^ 2) ≤ 1 / η := by
    rw [div_le_div_iff₀ (by positivity : 0 < ℓ * η ^ 2) hη]
    try dsimp [η] at hscale ⊢
    nlinarith [hscale]
  have hgamma : upperGammaVariance ℓ η ≤
      (3 / 2 : ℝ) / η := by
    calc
      upperGammaVariance ℓ η ≤
          1 / (2 * η) + 1 / (ℓ * η ^ 2) := hgammabound
      _ ≤ 1 / (2 * η) + 1 / η := by gcongr
      _ = (3 / 2 : ℝ) / η := by ring_nf
  have hshort := upperShortShellVariance_nonneg
    (δ := u - 1) hε horder hmargin
  have hremote := upperPositiveShellVariance_firstBranch_le
    hε hulower huupper
  have hpositive :=
    saddleSourcePositiveShellVariance_nonneg ε (ε / 2)
  have hvariance :
      saddleSourceGaussianVariance ε ℓ u ≤
        (3 / 2 : ℝ) / η +
          upperPositiveShellVariance ε (ε / 2) := by
    unfold saddleSourceGaussianVariance
      upperSaddleVariance upperNetShellVariance
    have hargument : 2 + (u - 1) = η := by
      try dsimp [η]
      ring
    rw [hargument]
    linarith
  calc
    saddleSourceGaussianVariance ε ℓ u ≤
      (3 / 2 : ℝ) / η +
        upperPositiveShellVariance ε (ε / 2) := hvariance
    _ ≤ ((3 / 2 : ℝ) +
          (2 + ε / 2) *
            upperPositiveShellVariance ε (ε / 2)) / η := by
      apply (le_div_iff₀ hη).mpr
      field_simp
      nlinarith [
        mul_nonneg hpositive
          (show 0 ≤ (2 + ε / 2) - η by linarith)]
    _ = ((3 / 2 : ℝ) +
          (2 + ε / 2) *
            upperPositiveShellVariance ε (ε / 2)) /
          (1 + u) := by rfl

theorem saddle_exp_neg_mul_min_le_add
    {a x y : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a * min x y) ≤
      Real.exp (-a * x) + Real.exp (-a * y) := by
  have hmax :
      Real.exp (-a * min x y) =
        max (Real.exp (-a * x)) (Real.exp (-a * y)) := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_left]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hxy)]
    · rw [min_eq_right hyx, max_eq_right]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hyx)]
  rw [hmax]
  exact max_le_add_of_nonneg
    (Real.exp_pos (-a * x)).le (Real.exp_pos (-a * y)).le

theorem saddleSourceNormalizedEnvelope_continuous
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous (saddleSourceNormalizedEnvelope ε ℓ u) := by
  have harg : Continuous
      (fun T : ℝ => saddleSourceMellinContour ℓ u T) := by
    unfold saddleSourceMellinContour
    fun_prop
  have hgamma : Continuous
      (fun T : ℝ =>
        Complex.Gamma (saddleSourceMellinContour ℓ u T / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro T
    have hre :
        0 < (saddleSourceMellinContour ℓ u T).re := by
      unfold saddleSourceMellinContour
      simp
      nlinarith [mul_pos hℓ (show 0 < 1 + u by linarith)]
    exact (saddleMellinGamma_differentiableAt_of_re_pos
      hre).continuousAt.comp_of_eq harg.continuousAt (by rfl)
  have hregular : Continuous
      (fun T : ℝ =>
        saddleRegularMellinFactor ε ℓ
          (saddleSourceMellinContour ℓ u T)) :=
    (saddleRegularMellinFactor_continuous
      hε horder ℓ).comp harg
  have henvelope : Continuous
      (fun T : ℝ =>
        saddleMellinEnvelope ε ℓ
          (saddleSourceMellinContour ℓ u T)) := by
    apply (hgamma.mul hregular).congr
    intro T
    change
      Complex.Gamma (saddleSourceMellinContour ℓ u T / 2) *
          saddleRegularMellinFactor ε ℓ
            (saddleSourceMellinContour ℓ u T) =
        saddleMellinEnvelope ε ℓ
          (saddleSourceMellinContour ℓ u T)
    unfold saddleMellinEnvelope saddleRegularMellinFactor
    ring
  unfold saddleSourceNormalizedEnvelope
  exact henvelope.div_const _

theorem saddleSourceDampingExponential_continuous
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous
      (fun T : ℝ =>
        Real.exp (-saddleSourceContourDamping ε ℓ u T)) := by
  have hnorm :=
    (saddleSourceNormalizedEnvelope_continuous
      hε hℓ hu horder).norm
  apply hnorm.congr
  intro T
  exact saddleSourceNormalizedEnvelope_norm
    hε hℓ hu horder T

theorem saddleSourceTailIntegrand_continuous
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε) :
    Continuous
      (fun T : ℝ =>
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) := by
  have hweight : Continuous saddleGaussianTailWeight := by
    unfold saddleGaussianTailWeight
    fun_prop
  exact hweight.mul
    (saddleSourceDampingExponential_continuous
      hε hℓ hu horder)

theorem saddleSourceContourDamping_firstBranch_min_lower_bound
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a)
    (T : ℝ) :
    (ε * ℓ / (2 * Real.exp 1)) *
        min (T ^ 2 / (1 + u)) |T| ≤
      saddleSourceContourDamping ε ℓ u T := by
  have hη : 0 < 1 + u := by linarith
  have hgamma := upperGammaDamping_lower_bound
    hℓ hη T
  have hfirst := upperFirstBranchSaddleDamping_lower_bound
    hε hεsmall hℓ hulower huupper horder hmargin T
  rw [saddleSourceContourDamping_eq_firstBranch]
  calc
    (ε * ℓ / (2 * Real.exp 1)) *
        min (T ^ 2 / (1 + u)) |T| =
      4 * ε *
        ((ℓ / (8 * Real.exp 1)) *
          min (T ^ 2 / (1 + u)) |T|) := by ring
    _ ≤ 4 * ε * upperGammaDamping ℓ (1 + u) T := by
      exact mul_le_mul_of_nonneg_left hgamma (by positivity)
    _ ≤ upperFirstBranchSaddleDamping ε ℓ u T := hfirst

theorem saddleSource_firstBranch_weighted_integrable
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a) :
    Integrable
      (fun T : ℝ =>
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) := by
  let η : ℝ := 1 + u
  let a : ℝ := ε * ℓ / (2 * Real.exp 1)
  have hη : 0 < η := by
    try dsimp [η]
    linarith
  have ha : 0 < a := by
    try dsimp [a]
    positivity
  have hgaussian :=
    saddleGaussianTailWeight_mul_gaussian_integrable
      (div_pos ha hη)
  have hlinear :=
    saddleGaussianTailWeight_mul_exp_abs_integrable ha
  have hmajor := hgaussian.add hlinear
  apply hmajor.mono'
    (saddleSourceTailIntegrand_continuous
      hε hℓ hulower horder).aestronglyMeasurable
  filter_upwards [] with T
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg
      (saddleGaussianTailWeight_nonneg T)
      (Real.exp_pos _).le)]
  have hcoercive :=
    saddleSourceContourDamping_firstBranch_min_lower_bound
      hε hεsmall hℓ hulower huupper horder hmargin T
  have hmin := saddle_exp_neg_mul_min_le_add
    (a := a) (x := T ^ 2 / η) (y := |T|) ha.le
  have hexp :
      Real.exp (-saddleSourceContourDamping ε ℓ u T) ≤
        Real.exp (-a * (T ^ 2 / η)) +
          Real.exp (-a * |T|) := by
    calc
      Real.exp (-saddleSourceContourDamping ε ℓ u T) ≤
          Real.exp (-a * min (T ^ 2 / η) |T|) := by
            apply Real.exp_le_exp.mpr
            simpa [a, η] using! neg_le_neg hcoercive
      _ ≤ _ := hmin
  change
    saddleGaussianTailWeight T *
        Real.exp (-saddleSourceContourDamping ε ℓ u T) ≤
      saddleGaussianTailWeight T *
          Real.exp (-(a / η) * T ^ 2) +
        saddleGaussianTailWeight T *
          Real.exp (-a * |T|)
  have hrearrange :
      -a * (T ^ 2 / η) = -(a / η) * T ^ 2 := by
    ring
  rw [hrearrange] at hexp
  nlinarith [mul_le_mul_of_nonneg_left hexp
    (saddleGaussianTailWeight_nonneg T)]

theorem saddleSource_firstBranch_weighted_tail_le
    {ε ℓ u R : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a)
    (hR : 0 ≤ R)
    (hquadratic :
      6 ≤ (ε * ℓ / (2 * Real.exp 1)) / (1 + u))
    (hlinear : 6 ≤ ε * ℓ / (2 * Real.exp 1)) :
    (∫ T : ℝ in saddleGaussianTailSet R,
      saddleGaussianTailWeight T *
        Real.exp (-saddleSourceContourDamping ε ℓ u T)) ≤
      2 * Real.exp
          (-(((ε * ℓ / (2 * Real.exp 1)) /
            (1 + u)) / 4) * R ^ 2) *
        Real.sqrt
          (Real.pi /
            (((ε * ℓ / (2 * Real.exp 1)) /
              (1 + u)) / 4)) +
      2 * Real.exp
          (-((ε * ℓ / (2 * Real.exp 1)) / 4) * R) *
        (2 / ((ε * ℓ / (2 * Real.exp 1)) / 4)) := by
  let η : ℝ := 1 + u
  let a : ℝ := ε * ℓ / (2 * Real.exp 1)
  have hη : 0 < η := by
    try dsimp [η]
    linarith
  have ha : 0 < a := by
    try dsimp [a]
    positivity
  have hsource := saddleSource_firstBranch_weighted_integrable
    hε hεsmall hℓ hulower huupper horder hmargin
  have hgaussian :=
    saddleGaussianTailWeight_mul_gaussian_integrable
      (div_pos ha hη)
  have hlinearIntegrable :=
    saddleGaussianTailWeight_mul_exp_abs_integrable ha
  have hmajor := hgaussian.add hlinearIntegrable
  have hpoint : ∀ T ∈ saddleGaussianTailSet R,
      saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T) ≤
        saddleGaussianTailWeight T *
            Real.exp (-(a / η) * T ^ 2) +
          saddleGaussianTailWeight T *
            Real.exp (-a * |T|) := by
    intro T hT
    have hcoercive :=
      saddleSourceContourDamping_firstBranch_min_lower_bound
        hε hεsmall hℓ hulower huupper horder hmargin T
    have hmin := saddle_exp_neg_mul_min_le_add
      (a := a) (x := T ^ 2 / η) (y := |T|) ha.le
    have hexp :
        Real.exp (-saddleSourceContourDamping ε ℓ u T) ≤
          Real.exp (-(a / η) * T ^ 2) +
            Real.exp (-a * |T|) := by
      calc
        Real.exp (-saddleSourceContourDamping ε ℓ u T) ≤
            Real.exp (-a * min (T ^ 2 / η) |T|) := by
              apply Real.exp_le_exp.mpr
              simpa [a, η] using! neg_le_neg hcoercive
        _ ≤ Real.exp (-a * (T ^ 2 / η)) +
            Real.exp (-a * |T|) := hmin
        _ = Real.exp (-(a / η) * T ^ 2) +
            Real.exp (-a * |T|) := by
          have hrearrange :
              -a * (T ^ 2 / η) = -(a / η) * T ^ 2 := by
            ring
          rw [hrearrange]
    nlinarith [mul_le_mul_of_nonneg_left hexp
      (saddleGaussianTailWeight_nonneg T)]
  have hcompare := setIntegral_mono_on
    hsource.integrableOn hmajor.integrableOn
    (saddleGaussianTailSet_measurable R) hpoint
  have hsplit :
      (∫ T : ℝ in saddleGaussianTailSet R,
        (saddleGaussianTailWeight T *
          Real.exp (-(a / η) * T ^ 2) +
            saddleGaussianTailWeight T *
              Real.exp (-a * |T|))) =
        (∫ T : ℝ in saddleGaussianTailSet R,
          saddleGaussianTailWeight T *
            Real.exp (-(a / η) * T ^ 2)) +
          ∫ T : ℝ in saddleGaussianTailSet R,
            saddleGaussianTailWeight T *
              Real.exp (-a * |T|) := by
    rw [integral_add hgaussian.integrableOn
      hlinearIntegrable.integrableOn]
  calc
    (∫ T : ℝ in saddleGaussianTailSet R,
      saddleGaussianTailWeight T *
        Real.exp (-saddleSourceContourDamping ε ℓ u T)) ≤
      ∫ T : ℝ in saddleGaussianTailSet R,
        (saddleGaussianTailWeight T *
          Real.exp (-(a / η) * T ^ 2) +
            saddleGaussianTailWeight T *
              Real.exp (-a * |T|)) := hcompare
    _ = (∫ T : ℝ in saddleGaussianTailSet R,
          saddleGaussianTailWeight T *
            Real.exp (-(a / η) * T ^ 2)) +
          ∫ T : ℝ in saddleGaussianTailSet R,
            saddleGaussianTailWeight T *
              Real.exp (-a * |T|) := hsplit
    _ ≤ 2 * Real.exp (-(a / η / 4) * R ^ 2) *
            Real.sqrt (Real.pi / (a / η / 4)) +
          2 * Real.exp (-(a / 4) * R) *
            (2 / (a / 4)) := by
      gcongr
      · apply saddleGaussian_cubic_tail_integral_le
        · exact hquadratic
        · exact hR
      · apply saddleExponential_cubic_tail_integral_le
        · exact hlinear
        · exact hR
    _ = _ := by rfl

theorem saddleFirstBranch_normalizedGaussian_prefactor_le
    {ℓ V η c C : ℝ}
    (hℓ : 0 < ℓ) (hV : 0 < V) (hη : 0 < η)
    (hc : 0 < c)
    (hupper : η * V ≤ C) :
    Real.sqrt (ℓ * V) *
        Real.sqrt (Real.pi / ((c * ℓ / η) / 4)) ≤
      2 * Real.sqrt (Real.pi * C / c) := by
  have hinside :
      (ℓ * V) * (Real.pi / ((c * ℓ / η) / 4)) ≤
        4 * (Real.pi * C / c) := by
    calc
      (ℓ * V) * (Real.pi / ((c * ℓ / η) / 4)) =
          4 * Real.pi * (η * V) / c := by
            field_simp [hc.ne', hℓ.ne', hη.ne']
      _ ≤ 4 * Real.pi * C / c := by
        gcongr
      _ = 4 * (Real.pi * C / c) := by ring
  rw [← Real.sqrt_mul (mul_nonneg hℓ.le hV.le)]
  calc
    Real.sqrt
        ((ℓ * V) *
          (Real.pi / ((c * ℓ / η) / 4))) ≤
      Real.sqrt (4 * (Real.pi * C / c)) :=
        Real.sqrt_le_sqrt hinside
    _ = 2 * Real.sqrt (Real.pi * C / c) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]

theorem saddleFirstBranch_normalizedGaussian_exponent_le
    {ℓ V η c C z : ℝ}
    (hℓ : 0 < ℓ) (hV : 0 < V) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C)
    (hupper : η * V ≤ C) :
    (c / (4 * C)) * z ^ 2 ≤
      ((c * ℓ / η) / 4) *
        (z / Real.sqrt (ℓ * V)) ^ 2 := by
  have hLV : 0 < ℓ * V := mul_pos hℓ hV
  have hinverse : 1 / C ≤ 1 / (η * V) := by
    exact (one_div_le_one_div hC (mul_pos hη hV)).mpr hupper
  have hscaled := mul_le_mul_of_nonneg_left hinverse
    (show 0 ≤ c * z ^ 2 / 4 by positivity)
  have hsquare :
      (z / Real.sqrt (ℓ * V)) ^ 2 =
        z ^ 2 / (ℓ * V) := by
    rw [div_pow, Real.sq_sqrt hLV.le]
  rw [hsquare]
  calc
    (c / (4 * C)) * z ^ 2 =
        (c * z ^ 2 / 4) * (1 / C) := by ring
    _ ≤ (c * z ^ 2 / 4) * (1 / (η * V)) := hscaled
    _ = ((c * ℓ / η) / 4) *
          (z ^ 2 / (ℓ * V)) := by
      field_simp [hℓ.ne', hV.ne', hη.ne']

theorem saddleFirstBranch_normalizedLinear_prefactor_le
    {ℓ V η C : ℝ}
    (hℓ : 0 < ℓ) (hV : 0 < V) (hη : 0 < η)
    (hC : 0 < C)
    (hupper : η * V ≤ C) :
    Real.sqrt (ℓ * V) / ℓ ≤
      Real.sqrt (C / (ℓ * η)) := by
  have hfrac : V / ℓ ≤ C / (ℓ * η) := by
    apply (div_le_div_iff₀ hℓ (mul_pos hℓ hη)).mpr
    have hscaled :=
      mul_le_mul_of_nonneg_left hupper hℓ.le
    nlinarith
  have hidentity :
      Real.sqrt (ℓ * V) / ℓ = Real.sqrt (V / ℓ) := by
    calc
      Real.sqrt (ℓ * V) / ℓ =
          Real.sqrt ((ℓ * V) / ℓ ^ 2) := by
            rw [Real.sqrt_div (mul_nonneg hℓ.le hV.le),
              Real.sqrt_sq_eq_abs,
              abs_of_pos hℓ]
      _ = Real.sqrt (V / ℓ) := by
            congr 1
            field_simp [hℓ.ne']
  rw [hidentity]
  exact (Real.sqrt_le_sqrt_iff
    (div_pos hC (mul_pos hℓ hη)).le).mpr hfrac

theorem saddleSource_firstBranch_normalized_tail_bound
    {ε ℓ u z C : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hℓ : 0 < ℓ)
    (hulower : -1 < u)
    (huupper : u ≤ 1 + ε / 2)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hmargin : ∀ a ∈ Icc (shortCutoff ε)
      (shortEndpoint ε), 0 ≤ shortMargin ε a)
    (hV : 0 < saddleSourceGaussianVariance ε ℓ u)
    (hC : 0 < C)
    (hupper :
      (1 + u) * saddleSourceGaussianVariance ε ℓ u ≤ C)
    (hz : 0 ≤ z)
    (hquadratic :
      6 ≤ (ε * ℓ / (2 * Real.exp 1)) / (1 + u))
    (hlinear : 6 ≤ ε * ℓ / (2 * Real.exp 1)) :
    Real.sqrt (ℓ * saddleSourceGaussianVariance ε ℓ u) *
      (∫ T : ℝ in saddleGaussianTailSet
        (z / Real.sqrt
          (ℓ * saddleSourceGaussianVariance ε ℓ u)),
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) ≤
      4 * Real.sqrt
          (Real.pi * C / (ε / (2 * Real.exp 1))) *
        Real.exp
          (-(ε / (2 * Real.exp 1) / (4 * C)) * z ^ 2) +
        (16 / (ε / (2 * Real.exp 1))) *
          Real.sqrt (C / (ℓ * (1 + u))) := by
  let V : ℝ := saddleSourceGaussianVariance ε ℓ u
  let η : ℝ := 1 + u
  let c : ℝ := ε / (2 * Real.exp 1)
  let R : ℝ := z / Real.sqrt (ℓ * V)
  have hη : 0 < η := by
    try dsimp [η]
    linarith
  have hc : 0 < c := by
    try dsimp [c]
    positivity
  have hR : 0 ≤ R := by
    try dsimp [R]
    positivity
  have htail := saddleSource_firstBranch_weighted_tail_le
    hε hεsmall hℓ hulower huupper horder hmargin
    hR hquadratic hlinear
  have hscale :
      ε * ℓ / (2 * Real.exp 1) = c * ℓ := by
    try dsimp [c]
    ring
  have hpref := saddleFirstBranch_normalizedGaussian_prefactor_le
    hℓ hV hη hc hupper
  have hexponent :=
    saddleFirstBranch_normalizedGaussian_exponent_le
      (z := z) hℓ hV hη hc hC hupper
  have hlinearPref :=
    saddleFirstBranch_normalizedLinear_prefactor_le
      hℓ hV hη hC hupper
  have hsqrt : 0 ≤ Real.sqrt (ℓ * V) :=
    Real.sqrt_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left htail hsqrt
  have hexpgaussian :
      Real.exp
          (-((c * ℓ / η) / 4) * R ^ 2) ≤
        Real.exp (-(c / (4 * C)) * z ^ 2) := by
    apply Real.exp_le_exp.mpr
    try dsimp [R]
    nlinarith [hexponent]
  have hexplinear :
      Real.exp (-((c * ℓ) / 4) * R) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hcl : 0 ≤ c * ℓ :=
      (mul_pos hc hℓ).le
    nlinarith
  change
    Real.sqrt (ℓ * V) *
      (∫ T : ℝ in saddleGaussianTailSet R,
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) ≤
      4 * Real.sqrt (Real.pi * C / c) *
          Real.exp (-(c / (4 * C)) * z ^ 2) +
        (16 / c) * Real.sqrt (C / (ℓ * η))
  rw [hscale] at hscaled
  change
    Real.sqrt (ℓ * V) *
      (∫ T : ℝ in saddleGaussianTailSet R,
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) ≤
      Real.sqrt (ℓ * V) *
        (2 * Real.exp (-((c * ℓ / η) / 4) * R ^ 2) *
            Real.sqrt (Real.pi / ((c * ℓ / η) / 4)) +
          2 * Real.exp (-((c * ℓ) / 4) * R) *
            (2 / ((c * ℓ) / 4))) at hscaled
  calc
    Real.sqrt (ℓ * V) *
      (∫ T : ℝ in saddleGaussianTailSet R,
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) ≤
      Real.sqrt (ℓ * V) *
        (2 * Real.exp (-((c * ℓ / η) / 4) * R ^ 2) *
            Real.sqrt (Real.pi / ((c * ℓ / η) / 4)) +
          2 * Real.exp (-((c * ℓ) / 4) * R) *
            (2 / ((c * ℓ) / 4))) := hscaled
    _ ≤ 4 * Real.sqrt (Real.pi * C / c) *
          Real.exp (-(c / (4 * C)) * z ^ 2) +
        (16 / c) * Real.sqrt (C / (ℓ * η)) := by
      have hfirst :
          Real.sqrt (ℓ * V) *
            (2 * Real.exp (-((c * ℓ / η) / 4) * R ^ 2) *
              Real.sqrt (Real.pi / ((c * ℓ / η) / 4))) ≤
          4 * Real.sqrt (Real.pi * C / c) *
            Real.exp (-(c / (4 * C)) * z ^ 2) := by
        calc
          Real.sqrt (ℓ * V) *
            (2 * Real.exp (-((c * ℓ / η) / 4) * R ^ 2) *
              Real.sqrt (Real.pi / ((c * ℓ / η) / 4))) =
            2 *
              (Real.sqrt (ℓ * V) *
                Real.sqrt (Real.pi / ((c * ℓ / η) / 4))) *
              Real.exp (-((c * ℓ / η) / 4) * R ^ 2) := by
                ring
          _ ≤ 2 *
              (2 * Real.sqrt (Real.pi * C / c)) *
              Real.exp (-(c / (4 * C)) * z ^ 2) := by
                gcongr
          _ = _ := by ring
      have hsecond :
          Real.sqrt (ℓ * V) *
            (2 * Real.exp (-((c * ℓ) / 4) * R) *
              (2 / ((c * ℓ) / 4))) ≤
          (16 / c) * Real.sqrt (C / (ℓ * η)) := by
        calc
          Real.sqrt (ℓ * V) *
            (2 * Real.exp (-((c * ℓ) / 4) * R) *
              (2 / ((c * ℓ) / 4))) =
              (16 / c) *
                (Real.sqrt (ℓ * V) / ℓ) *
                Real.exp (-((c * ℓ) / 4) * R) := by
              field_simp [hc.ne', hℓ.ne']; ring
          _ ≤ (16 / c) *
                Real.sqrt (C / (ℓ * η)) * 1 := by
                gcongr
          _ = _ := by ring
      nlinarith [hfirst, hsecond]

def saddleSourceFirstBranchVarianceCoefficient
    (ε : ℝ) : ℝ :=
  (3 / 2 : ℝ) +
    (2 + ε / 2) *
      upperPositiveShellVariance ε (ε / 2)

theorem saddleSourceFirstBranchVarianceCoefficient_pos
    {ε : ℝ} (hε : 0 < ε) :
    0 < saddleSourceFirstBranchVarianceCoefficient ε := by
  have hshell :=
    saddleSourcePositiveShellVariance_nonneg ε (ε / 2)
  unfold saddleSourceFirstBranchVarianceCoefficient
  nlinarith [mul_nonneg
    (show 0 ≤ 2 + ε / 2 by positivity) hshell]

def saddleFirstBranchTailLogMajorant
    (c C ℓ : ℝ) : ℝ :=
  4 * Real.sqrt (Real.pi * C / c) *
      Real.exp
        (-(c / (4 * C)) *
          (Real.log ℓ / 4) ^ (1 / 6 : ℝ)) +
    (16 / c) *
      Real.sqrt (C / (Real.log ℓ / 4))

theorem tendsto_saddleFirstBranchTailLogMajorant
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    Tendsto (saddleFirstBranchTailLogMajorant c C)
      atTop (𝓝 (0 : ℝ)) := by
  have hx : Tendsto
      (fun ℓ : ℝ => Real.log ℓ / 4)
      atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const
      (by norm_num : (0 : ℝ) < 4)
  have hpower : Tendsto
      (fun ℓ : ℝ =>
        (Real.log ℓ / 4) ^ (1 / 6 : ℝ))
      atTop atTop :=
    (tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 6)).comp hx
  have hrate : 0 < c / (4 * C) := by positivity
  have hnegative : Tendsto
      (fun ℓ : ℝ =>
        -(c / (4 * C)) *
          (Real.log ℓ / 4) ^ (1 / 6 : ℝ))
      atTop atBot :=
    hpower.const_mul_atTop_of_neg (by linarith)
  have hexp : Tendsto
      (fun ℓ : ℝ =>
        Real.exp
          (-(c / (4 * C)) *
            (Real.log ℓ / 4) ^ (1 / 6 : ℝ)))
      atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp hnegative
  have hratio : Tendsto
      (fun ℓ : ℝ => C / (Real.log ℓ / 4))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hx
  have hsqrt : Tendsto
      (fun ℓ : ℝ =>
        Real.sqrt (C / (Real.log ℓ / 4)))
      atTop (𝓝 (0 : ℝ)) := by
    convert! hratio.sqrt using 1; simp
  have hfirst := hexp.const_mul
    (4 * Real.sqrt (Real.pi * C / c))
  have hsecond := hsqrt.const_mul (16 / c)
  change Tendsto
    (fun ℓ : ℝ =>
      4 * Real.sqrt (Real.pi * C / c) *
          Real.exp
            (-(c / (4 * C)) *
              (Real.log ℓ / 4) ^ (1 / 6 : ℝ)) +
        (16 / c) *
          Real.sqrt (C / (Real.log ℓ / 4)))
    atTop (𝓝 (0 : ℝ))
  simpa using! hfirst.add hsecond

theorem eventually_saddleSource_firstBranch_uniform_tail :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ κ : ℝ, 0 < κ →
        ∀ᶠ ℓ : ℝ in atTop,
          ∀ u : ℝ,
            -1 < u →
            u ≤ 1 + ε / 2 →
            Real.log ℓ / 4 ≤ ℓ * (1 + u) →
              Real.sqrt
                  (ℓ * saddleSourceGaussianVariance ε ℓ u) *
                (∫ T : ℝ in saddleGaussianTailSet
                    (((ℓ * (1 + u)) ^ (1 / 12 : ℝ)) /
                      Real.sqrt
                        (ℓ * saddleSourceGaussianVariance ε ℓ u)),
                  saddleGaussianTailWeight T *
                    Real.exp
                      (-saddleSourceContourDamping ε ℓ u T)) < κ := by
  have hsmall :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 / 4 := by
    have hnear : Tendsto (fun ε : ℝ => ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards
      [hnear.eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with ε hε
    exact hε.le
  filter_upwards [self_mem_nhdsWithin, hsmall,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_upper_shortMargin_positive,
    eventually_saddleSourceGaussianVariance_firstBranch_pos]
    with ε hε hεsmall horder hmargin hVbranch
  change 0 < ε at hε
  intro κ hκ
  let c : ℝ := ε / (2 * Real.exp 1)
  let C : ℝ := saddleSourceFirstBranchVarianceCoefficient ε
  let U : ℝ := 2 + ε / 2
  have hc : 0 < c := by
    try dsimp [c]
    positivity
  have hC : 0 < C :=
    saddleSourceFirstBranchVarianceCoefficient_pos hε
  have hU : 0 < U := by
    try dsimp [U]
    positivity
  have hlogtop : Tendsto
      (fun ℓ : ℝ => Real.log ℓ / 4)
      atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const
      (by norm_num : (0 : ℝ) < 4)
  have hlogone := hlogtop.eventually
    (eventually_ge_atTop (1 : ℝ))
  have htail :=
    (tendsto_saddleFirstBranchTailLogMajorant
      hc hC).eventually (Iio_mem_nhds hκ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlogone,
    eventually_ge_atTop (6 / c),
    eventually_ge_atTop (6 * U / c),
    htail]
    with ℓ hℓ hlogoneℓ hlinbase hquadbase htailℓ
  intro u hulower huupper hlogscale
  let η : ℝ := 1 + u
  let V : ℝ := saddleSourceGaussianVariance ε ℓ u
  let z : ℝ := (ℓ * η) ^ (1 / 12 : ℝ)
  have hη : 0 < η := by
    try dsimp [η]
    linarith
  have hηU : η ≤ U := by
    try dsimp [η, U]
    linarith
  have hscale : 1 ≤ ℓ * η :=
    hlogoneℓ.trans hlogscale
  have hV : 0 < V := by
    try dsimp [V]
    exact hVbranch ℓ hℓ u hulower huupper
  have hmargin' :
      ∀ a ∈ Icc (shortCutoff ε) (shortEndpoint ε),
        0 ≤ shortMargin ε a := by
    intro a ha
    have h := hmargin a ha
    linarith
  have hvariance :=
    upperFirstBranch_saddleSourceGaussianVariance_upper_bound
      hε hℓ hulower huupper horder hmargin' hscale
  have hupper : η * V ≤ C := by
    have hbound : V ≤ C / η := by
      simpa [V, η, C,
        saddleSourceFirstBranchVarianceCoefficient] using! hvariance
    calc
      η * V ≤ η * (C / η) :=
        mul_le_mul_of_nonneg_left hbound hη.le
      _ = C := by field_simp [hη.ne']
  have hlinear : 6 ≤ c * ℓ := by
    have h := (div_le_iff₀ hc).mp hlinbase
    nlinarith
  have hquadratic : 6 ≤ (c * ℓ) / η := by
    apply (le_div_iff₀ hη).mpr
    have h := (div_le_iff₀ hc).mp hquadbase
    nlinarith [mul_le_mul_of_nonneg_left hηU
      (by norm_num : (0 : ℝ) ≤ 6)]
  have hz : 0 ≤ z := by
    try dsimp [z]
    positivity
  have hsource := saddleSource_firstBranch_normalized_tail_bound
    (z := z) (C := C)
    hε hεsmall hℓ hulower huupper horder hmargin'
    hV hC hupper hz (by
      convert! hquadratic using 1; dsimp [c, η]; ring) (by
      convert! hlinear using 1; dsimp [c]; ring)
  have hlognonneg : 0 ≤ Real.log ℓ / 4 := by
    linarith
  have hpower :
      (Real.log ℓ / 4) ^ (1 / 6 : ℝ) ≤ z ^ 2 := by
    have hmono := Real.rpow_le_rpow
      hlognonneg hlogscale
      (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hsquare :
        z ^ 2 = (ℓ * η) ^ (1 / 6 : ℝ) := by
      try dsimp [z]
      rw [← Real.rpow_natCast,
        ← Real.rpow_mul (mul_nonneg hℓ.le hη.le)]
      congr 1
      norm_num
    rw [hsquare]
    exact hmono
  have hrate : 0 < c / (4 * C) := by positivity
  have hexponential :
      Real.exp (-(c / (4 * C)) * z ^ 2) ≤
        Real.exp
          (-(c / (4 * C)) *
            (Real.log ℓ / 4) ^ (1 / 6 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hrate.le
      (show 0 ≤ z ^ 2 -
        (Real.log ℓ / 4) ^ (1 / 6 : ℝ) by linarith)]
  have hsqrt :
      Real.sqrt (C / (ℓ * η)) ≤
        Real.sqrt (C / (Real.log ℓ / 4)) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left hC.le
      (by linarith : 0 < Real.log ℓ / 4)
      hlogscale
  change
    Real.sqrt (ℓ * V) *
      (∫ T : ℝ in saddleGaussianTailSet
        (z / Real.sqrt (ℓ * V)),
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) < κ
  calc
    Real.sqrt (ℓ * V) *
      (∫ T : ℝ in saddleGaussianTailSet
        (z / Real.sqrt (ℓ * V)),
        saddleGaussianTailWeight T *
          Real.exp (-saddleSourceContourDamping ε ℓ u T)) ≤
      4 * Real.sqrt (Real.pi * C / c) *
        Real.exp (-(c / (4 * C)) * z ^ 2) +
          (16 / c) * Real.sqrt (C / (ℓ * η)) := by
        simpa [c, η, V] using! hsource
    _ ≤ saddleFirstBranchTailLogMajorant c C ℓ := by
      unfold saddleFirstBranchTailLogMajorant
      gcongr
    _ < κ := htailℓ

theorem eventually_saddleGaussianOuterPhi_uniform_polynomial
    {B Q c δ₀ K : ℝ}
    (hB : 0 < B) (hQ : 0 < Q) (hc : 0 < c)
    (hδ₀ : 0 ≤ δ₀) (hK : 0 ≤ K) :
    ∀ κ : ℝ, 0 < κ →
      ∀ᶠ ℓ : ℝ in atTop,
        ∀ δ : ℝ, δ₀ ≤ δ →
          K * Real.sqrt ℓ *
              Real.exp (((B + 1) / 2) * δ) *
              (2 + δ) ^ 4 *
              Real.exp
                (-c * ℓ * Q * Real.exp (B * δ)) < κ := by
  intro κ hκ
  rcases hK.eq_or_lt with hKzero | hKpos
  · subst K
    filter_upwards [] with ℓ
    intro δ hδ
    simpa using! hκ
  · have hlimit :=
      eventually_saddleGaussianOuterPhi_uniform
        hB hQ hc hδ₀ (κ / K)
        (div_pos hκ hKpos)
    filter_upwards [hlimit] with ℓ hℓ
    intro δ hδ
    have hδnonnegative : 0 ≤ δ := hδ₀.trans hδ
    have hη : 0 < 2 + δ := by linarith
    have hpower :
        (2 + δ) ^ 4 =
          Real.exp (4 * Real.log (2 + δ)) := by
      calc
        (2 + δ) ^ 4 =
            (Real.exp (Real.log (2 + δ))) ^ 4 := by
              rw [Real.exp_log hη]
        _ = Real.exp (4 * Real.log (2 + δ)) := by
              rw [← Real.exp_nat_mul]
              norm_num
    have hproduct :
        Real.exp (((B + 1) / 2) * δ) *
            Real.exp (4 * Real.log (2 + δ)) *
            Real.exp
              (-c * ℓ * Q * Real.exp (B * δ)) =
          Real.exp (saddleGaussianOuterPhi B Q c ℓ δ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold saddleGaussianOuterPhi
      ring
    have hrewrite :
        K * Real.sqrt ℓ *
            Real.exp (((B + 1) / 2) * δ) *
            (2 + δ) ^ 4 *
            Real.exp
              (-c * ℓ * Q * Real.exp (B * δ)) =
          K *
            (Real.sqrt ℓ *
              Real.exp (saddleGaussianOuterPhi B Q c ℓ δ)) := by
      rw [hpower]
      calc
        K * Real.sqrt ℓ *
            Real.exp (((B + 1) / 2) * δ) *
            Real.exp (4 * Real.log (2 + δ)) *
            Real.exp
              (-c * ℓ * Q * Real.exp (B * δ)) =
          K * Real.sqrt ℓ *
            (Real.exp (((B + 1) / 2) * δ) *
              Real.exp (4 * Real.log (2 + δ)) *
              Real.exp
                (-c * ℓ * Q * Real.exp (B * δ))) := by
                ring
        _ = K *
            (Real.sqrt ℓ *
              Real.exp (saddleGaussianOuterPhi B Q c ℓ δ)) := by
            rw [hproduct]
            ring
    rw [hrewrite]
    calc
      K *
          (Real.sqrt ℓ *
            Real.exp (saddleGaussianOuterPhi B Q c ℓ δ)) <
        K * (κ / K) :=
          mul_lt_mul_of_pos_left (hℓ δ hδ) hKpos
      _ = κ := by field_simp

#print axioms eventually_saddleGaussianOuterPhi_uniform_polynomial

end

end CohnElkies

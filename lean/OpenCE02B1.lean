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
import OpenCE02A
import Mathlib.Analysis.Calculus.Taylor

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology

def radialLineIsometry {d : ℕ} (hd : 0 < d) :
    ℝ →ₗᵢ[ℝ] Euclidean d :=
  LinearIsometry.toSpanSingleton ℝ (Euclidean d)
    (norm_radialUnitDirection hd)

def radialSchwartzProfile {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (radialLineIsometry hd).toContinuousLinearMap.hasTemperateGrowth
    (radialLineIsometry hd).isometry.antilipschitz f

@[simp] theorem radialSchwartzProfile_apply {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (r : ℝ) :
    radialSchwartzProfile hd f r = radialProfile hd f r := by
  rfl

theorem radialProfile_smooth {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (n : ℕ∞) :
    ContDiff ℝ n (radialProfile hd f) := by
  simpa using! (radialSchwartzProfile hd f).smooth n

theorem radialProfile_deriv_zero {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f) :
    deriv (radialProfile hd f) 0 = 0 := by
  have heven :
      (fun r : ℝ => radialProfile hd f (-r)) =
        radialProfile hd f := by
    funext r
    exact radialProfile_neg hd f hf r
  have hderiv := congrArg (fun h : ℝ → ℂ => deriv h 0) heven
  rw [deriv_comp_neg] at hderiv
  simp only [neg_zero] at hderiv
  linear_combination -hderiv / 2

theorem radialProfile_quadratic_bound {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ‖radialProfile hd f r‖ ≤ C * r ^ 2 := by
  have hsmooth :
      ContDiffOn ℝ (2 : ℕ∞)
        (radialProfile hd f) (Icc (0 : ℝ) 1) :=
    (radialProfile_smooth hd f 2).contDiffOn
  obtain ⟨C, hC⟩ :=
    exists_taylor_mean_remainder_bound
      (f := radialProfile hd f)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (n := 1)
      hsmooth
  refine ⟨C, ?_⟩
  intro r hr hrone
  have hderivWithin :
      derivWithin (radialProfile hd f)
        (Icc (0 : ℝ) 1) 0 = 0 := by
    rw [DifferentiableAt.derivWithin
      ((radialProfile_smooth hd f 1).differentiable
        one_ne_zero 0)
      (uniqueDiffOn_Icc_zero_one 0 (by simp))]
    exact radialProfile_deriv_zero hd f hf
  have htaylor :
      taylorWithinEval (radialProfile hd f) 1
        (Icc (0 : ℝ) 1) 0 r = 0 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl,
      taylorWithinEval_succ]
    simp [radialProfile_zero, hzero,
      iteratedDerivWithin_one, hderivWithin]
  calc
    ‖radialProfile hd f r‖ =
        ‖radialProfile hd f r -
          taylorWithinEval (radialProfile hd f) 1
            (Icc (0 : ℝ) 1) 0 r‖ := by
      rw [htaylor, sub_zero]
    _ ≤ C * r ^ 2 := by
      simpa only [sub_zero, Nat.reduceAdd] using!
        hC r ⟨hr, hrone⟩

theorem radialProfile_isBigO_rpow_two_zero {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) :
    radialProfile hd f =O[𝓝[>] (0 : ℝ)]
      (fun r : ℝ => r ^ (2 : ℝ)) := by
  obtain ⟨C, hC⟩ := radialProfile_quadratic_bound hd f hf hzero
  apply IsBigO.of_bound C
  filter_upwards
    [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with r hr hrone
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr.le 2), Real.rpow_two]
  exact hC r hr.le hrone.le

theorem radialProfile_isBigO_rpow_atTop {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (a : ℝ) :
    radialProfile hd f =O[atTop]
      (fun r : ℝ => r ^ (-a)) := by
  have hschwartz :=
    (radialSchwartzProfile hd f).isBigO_cocompact_rpow (-a)
  have htop := hschwartz.mono atTop_le_cocompact
  refine htop.congr'
    (Eventually.of_forall
      (fun r : ℝ => radialSchwartzProfile_apply hd f r)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp [Real.norm_eq_abs, abs_of_pos hr]

theorem radialProfile_locallyIntegrableOn {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) :
    LocallyIntegrableOn
      (radialProfile hd f) (Ioi (0 : ℝ)) :=
  (radialProfile_continuous hd f).locallyIntegrable.locallyIntegrableOn _

theorem radialProfile_mellinConvergent {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0)
    (s : ℂ) (hs : -2 < s.re) :
    MellinConvergent (radialProfile hd f) s := by
  apply mellinConvergent_of_isBigO_rpow
    (a := s.re + 1) (b := (-2 : ℝ))
    (radialProfile_locallyIntegrableOn hd f)
    (radialProfile_isBigO_rpow_atTop hd f (s.re + 1))
    (by linarith)
  · simpa using! radialProfile_isBigO_rpow_two_zero hd f hf hzero
  · exact hs

theorem radialProfile_mellin_differentiableAt {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0)
    (s : ℂ) (hs : -2 < s.re) :
    DifferentiableAt ℂ (mellin (radialProfile hd f)) s := by
  apply mellin_differentiableAt_of_isBigO_rpow
    (a := s.re + 1) (b := (-2 : ℝ))
    (radialProfile_locallyIntegrableOn hd f)
    (radialProfile_isBigO_rpow_atTop hd f (s.re + 1))
    (by linarith)
  · simpa using! radialProfile_isBigO_rpow_two_zero hd f hf hzero
  · exact hs

def radialMellinStrip {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (z : ℂ) : ℂ :=
  mellin (radialProfile hd f)
    ((d : ℂ) / 2 - Complex.I * z)

theorem radialMellinStrip_differentiableAt {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0)
    (z : ℂ) (hz : -(d : ℝ) / 2 - 2 < z.im) :
    DifferentiableAt ℂ (radialMellinStrip hd f) z := by
  have hs :
      -2 < (((d : ℂ) / 2 - Complex.I * z).re) := by
    norm_num
    linarith
  change
    DifferentiableAt ℂ
      (fun w : ℂ =>
        mellin (radialProfile hd f)
          ((d : ℂ) / 2 - Complex.I * w)) z
  let F : ℂ → ℂ := mellin (radialProfile hd f)
  let A : ℂ → ℂ := fun w => (d : ℂ) / 2 - Complex.I * w
  have houter : DifferentiableAt ℂ F (A z) :=
    radialProfile_mellin_differentiableAt
      hd f hf hzero
      ((d : ℂ) / 2 - Complex.I * z) hs
  have hinner : DifferentiableAt ℂ A z := by
    try dsimp [A]
    fun_prop
  have hcomp : DifferentiableAt ℂ (F ∘ A) z :=
    houter.comp z hinner
  exact hcomp

theorem radialMellinStrip_diffContOnCl {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) :
    DiffContOnCl ℂ (radialMellinStrip hd f)
      (Complex.im ⁻¹'
        Ioo (-((d : ℝ) / 2)) ((d : ℝ) / 2)) := by
  have hhalf : 0 < (d : ℝ) / 2 := by
    exact half_pos (Nat.cast_pos.mpr hd)
  apply DifferentiableOn.diffContOnCl
  intro z hz
  rw [Complex.closure_preimage_im,
    closure_Ioo (ne_of_lt (neg_lt_self hhalf))] at hz
  apply
    (radialMellinStrip_differentiableAt
      hd f hf hzero z (by linarith [hz.1])).differentiableWithinAt

def normalizedRadialMellinStrip {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (R : ℝ) (z : ℂ) : ℂ :=
  (radialSurfaceArea d / radialL1Mass f : ℝ) *
    Complex.exp
      (((d : ℂ) / 2 + Complex.I * z) *
        (Real.log R : ℂ)) *
      radialMellinStrip hd f z

theorem normalizedRadialMellinStrip_diffContOnCl {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) (R : ℝ) :
    DiffContOnCl ℂ (normalizedRadialMellinStrip hd f R)
      (Complex.im ⁻¹'
        Ioo (-((d : ℝ) / 2)) ((d : ℝ) / 2)) := by
  have hstrip := radialMellinStrip_diffContOnCl hd f hf hzero
  have hfactor :
      Differentiable ℂ
        (fun z : ℂ =>
          (radialSurfaceArea d / radialL1Mass f : ℝ) *
            Complex.exp
              (((d : ℂ) / 2 + Complex.I * z) *
                (Real.log R : ℂ))) := by
    fun_prop
  exact
    ⟨hfactor.differentiableOn.mul hstrip.differentiableOn,
      hfactor.continuous.continuousOn.mul hstrip.continuousOn⟩

theorem norm_nonnegative_imaginary_cpow_le_one
    (r t : ℝ) (hr : 0 ≤ r) :
    ‖(r : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · by_cases ht : t = 0
    · simp [ht]
    · have hexponent :
          -(Complex.I * (t : ℂ)) ≠ 0 := by
        exact neg_ne_zero.mpr
          (mul_ne_zero Complex.I_ne_zero
            (Complex.ofReal_ne_zero.mpr ht))
      change ‖(0 : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1
      rw [Complex.zero_cpow hexponent]
      simp
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hrpos]
    norm_num

theorem schwartz_imaginaryRiesz_integrable {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (t : ℝ) :
    Integrable
      (fun x : Euclidean d =>
        f x * (‖x‖ : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  apply schwartz_mul_norm_cpow_integrable
    hd f (-(Complex.I * (t : ℂ)))
  · norm_num
    exact Nat.cast_pos.mpr hd
  · norm_num

theorem norm_schwartz_imaginaryRiesz_integral_le_L1 {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (t : ℝ) :
    ‖∫ x : Euclidean d,
      f x * (‖x‖ : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
      radialL1Mass f := by
  calc
    ‖∫ x : Euclidean d,
      f x * (‖x‖ : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
        ∫ x : Euclidean d,
          ‖f x * (‖x‖ : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : Euclidean d, ‖f x‖ := by
      apply integral_mono
        (schwartz_imaginaryRiesz_integrable hd f t).norm
        f.integrable.norm
      intro x
      try dsimp
      rw [norm_mul]
      calc
        ‖f x‖ *
            ‖(‖x‖ : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          ‖f x‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (norm_nonnegative_imaginary_cpow_le_one
                ‖x‖ t (norm_nonneg x))
              (norm_nonneg _)
        _ = ‖f x‖ := mul_one _
    _ = radialL1Mass f := rfl

theorem normalizedRadialMellinStrip_top_norm_le_one {d : ℕ}
    (hd : 0 < d) (f : TestFunction d)
    (hf : IsRadial f) (hnonzero : f ≠ 0)
    (R : ℝ) (y : ℝ) :
    ‖normalizedRadialMellinStrip hd f R
        ((y : ℂ) +
          Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ))‖ ≤ 1 := by
  let z : ℂ :=
    (y : ℂ) + Complex.I * (((d : ℝ) / 2 : ℝ) : ℂ)
  let s : ℂ := (d : ℂ) - Complex.I * (y : ℂ)
  have hmass : 0 < radialL1Mass f :=
    radialL1Mass_pos f hnonzero
  have hsurface : 0 < radialSurfaceArea d :=
    radialSurfaceArea_pos hd
  have hmellin :
      (d : ℂ) / 2 - Complex.I * z = s := by
    try dsimp [z, s]
    push_cast
    simp [mul_add, ← mul_assoc, Complex.I_mul_I]; ring
  have hphase :
      ((((d : ℂ) / 2 + Complex.I * z) *
        (Real.log R : ℂ))).re = 0 := by
    try dsimp [z]
    push_cast
    norm_num
  have hpolar :
      (∫ x : Euclidean d,
        f x * (‖x‖ : ℂ) ^ (-(Complex.I * (y : ℂ)))) =
        radialSurfaceArea d • mellin (radialProfile hd f) s := by
    have hexponent : s - (d : ℂ) =
        -(Complex.I * (y : ℂ)) := by
      try dsimp [s]
      ring
    simpa only [hexponent] using!
      integral_radialProfile_cpow hd f hf s
  have hbound :
      radialSurfaceArea d * ‖mellin (radialProfile hd f) s‖ ≤
        radialL1Mass f := by
    calc
      radialSurfaceArea d * ‖mellin (radialProfile hd f) s‖ =
          ‖radialSurfaceArea d •
            mellin (radialProfile hd f) s‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos hsurface]
      _ = ‖∫ x : Euclidean d,
          f x * (‖x‖ : ℂ) ^
            (-(Complex.I * (y : ℂ)))‖ := by
        rw [hpolar]
      _ ≤ radialL1Mass f :=
        norm_schwartz_imaginaryRiesz_integral_le_L1 hd f y
  change ‖normalizedRadialMellinStrip hd f R z‖ ≤ 1
  calc
    ‖normalizedRadialMellinStrip hd f R z‖ =
        (radialSurfaceArea d / radialL1Mass f) *
          ‖mellin (radialProfile hd f) s‖ := by
      unfold normalizedRadialMellinStrip radialMellinStrip
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs,
        abs_of_pos (div_pos hsurface hmass),
        Complex.norm_exp, hphase, Real.exp_zero,
        hmellin]
      ring
    _ = (radialSurfaceArea d *
          ‖mellin (radialProfile hd f) s‖) /
            radialL1Mass f := by
      ring
    _ ≤ 1 := (div_le_one hmass).mpr hbound

theorem radial_fourier_mellin_regularized_closed {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0)
    (hhatZero : (𝓕 f : TestFunction d) (0 : Euclidean d) = 0)
    (s : ℂ) (hs : 0 ≤ s.re) (hsd : s.re ≤ (d : ℝ)) :
    mellin (radialProfile hd (𝓕 f : TestFunction d)) s *
        (Complex.Gamma (s / 2))⁻¹ =
      (Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
        (mellin (radialProfile hd f) ((d : ℂ) - s) *
          (Complex.Gamma (((d : ℂ) - s) / 2))⁻¹) := by
  let U : Set ℂ := Complex.re ⁻¹' Ioo (0 : ℝ) (d : ℝ)
  let T : Set ℂ := Complex.re ⁻¹' Icc (0 : ℝ) (d : ℝ)
  let L : ℂ → ℂ := fun w =>
    mellin (radialProfile hd (𝓕 f : TestFunction d)) w *
      (Complex.Gamma (w / 2))⁻¹
  let G : ℂ → ℂ := fun w =>
    (Real.pi : ℂ) ^ ((d : ℂ) / 2 - w) *
      (mellin (radialProfile hd f) ((d : ℂ) - w) *
        (Complex.Gamma (((d : ℂ) - w) / 2))⁻¹)
  have hinv : Continuous (fun w : ℂ => (Complex.Gamma w)⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous
  have hhat : ContinuousOn
      (fun w : ℂ =>
        mellin (radialProfile hd (𝓕 f : TestFunction d)) w) T := by
    intro w hw
    change 0 ≤ w.re ∧ w.re ≤ (d : ℝ) at hw
    exact
      (radialProfile_mellin_differentiableAt hd
        (𝓕 f : TestFunction d)
        (gaussianMellin_fourier_radial hf) hhatZero w
        (by linarith [hw.1])).continuousAt.continuousWithinAt
  have hprimal : ContinuousOn
      (fun w : ℂ =>
        mellin (radialProfile hd f) ((d : ℂ) - w)) T := by
    intro w hw
    change 0 ≤ w.re ∧ w.re ≤ (d : ℝ) at hw
    have hinner : ContinuousAt (fun v : ℂ => (d : ℂ) - v) w := by
      fun_prop
    have hre : -2 < (((d : ℂ) - w).re) := by
      norm_num
      linarith [hw.2]
    exact
      ((radialProfile_mellin_differentiableAt hd f hf hzero
        ((d : ℂ) - w) hre).continuousAt.comp
        hinner).continuousWithinAt
  have hL : ContinuousOn L T := by
    try dsimp [L]
    exact hhat.mul
      (hinv.comp (continuous_id.div_const (2 : ℂ))).continuousOn
  have hpi :
      Continuous (fun w : ℂ =>
        (Real.pi : ℂ) ^ ((d : ℂ) / 2 - w)) := by
    exact (continuous_const.sub continuous_id).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hG : ContinuousOn G T := by
    try dsimp [G]
    exact hpi.continuousOn.mul
      (hprimal.mul
        (hinv.comp
          ((continuous_const.sub continuous_id).div_const
            (2 : ℂ))).continuousOn)
  have heq : Set.EqOn L G U := by
    intro w hw
    change 0 < w.re ∧ w.re < (d : ℝ) at hw
    have hg₁ : Complex.Gamma (w / 2) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      norm_num
      linarith [hw.1]
    have hg₂ : Complex.Gamma (((d : ℂ) - w) / 2) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      norm_num
      linarith [hw.2]
    try dsimp [L, G]
    rw [radial_fourier_mellin_strip hd f hf w hw.1 hw.2]
    field_simp
  have hUT : U ⊆ T := by
    intro w hw
    exact ⟨hw.1.le, hw.2.le⟩
  have hdreal : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hTU : T ⊆ closure U := by
    try dsimp [T, U]
    rw [Complex.closure_preimage_re,
      closure_Ioo (ne_of_lt hdreal)]
  exact heq.of_subset_closure hL hG hUT hTU ⟨hs, hsd⟩

#print axioms radial_fourier_mellin_regularized_closed

end
end CohnElkies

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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 33–1981.
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace CohnElkies

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform SchwartzMap Topology

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev TestFunction (d : ℕ) := 𝓢(Euclidean d, ℂ)

def IsRealValued {d : ℕ} (f : TestFunction d) : Prop :=
  ∀ x : Euclidean d, (f x).im = 0

def IsRadial {d : ℕ} (f : TestFunction d) : Prop :=
  ∀ x y : Euclidean d, ‖x‖ = ‖y‖ → f x = f y

structure Admissible (d : ℕ) where
  function : TestFunction d
  real : IsRealValued function
  radial : IsRadial function
  fourier_real : IsRealValued (𝓕 function)
  fourier_nonneg : ∀ ξ : Euclidean d, 0 ≤ ((𝓕 function) ξ).re
  fourier_zero_pos : 0 < ((𝓕 function) (0 : Euclidean d)).re
  outside_nonpos :
    ∀ x : Euclidean d, 1 ≤ ‖x‖ → (function x).re ≤ 0

def unitBallVolume (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity))

def quotient {d : ℕ} (f : Admissible d) : ℝ :=
  (f.function (0 : Euclidean d)).re /
    ((𝓕 f.function) (0 : Euclidean d)).re

def quotientSet (d : ℕ) : Set ℝ :=
  Set.range (quotient (d := d))

def linearProgram (d : ℕ) : ℝ :=
  unitBallVolume d / (2 : ℝ) ^ d * sInf (quotientSet d)

theorem geometricFactor_pos (d : ℕ) :
    0 < unitBallVolume d / (2 : ℝ) ^ d := by
  exact div_pos (unitBallVolume_pos d) (by positivity)

def normalizedCost {d : ℕ} (f : Admissible d) : ℝ :=
  quotient f ^ ((d : ℝ)⁻¹) / Real.sqrt (d : ℝ)

def normalizedProgram (d : ℕ) : ℝ :=
  sInf (Set.range (normalizedCost (d := d)))

def criticalRadius : ℝ := (Real.pi)⁻¹

def criticalPackingBase : ℝ :=
  Real.sqrt (Real.exp 1 / (2 * Real.pi))

def criticalBinaryExponent : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / Real.exp 1)

theorem criticalRadius_pos : 0 < criticalRadius := by
  exact inv_pos.mpr Real.pi_pos

theorem criticalPackingBase_pos : 0 < criticalPackingBase := by
  unfold criticalPackingBase
  positivity

def SharpQuotientAsymptotic : Prop :=
  Tendsto normalizedProgram atTop (nhds criticalRadius)

def SharpLogAsymptotic : Prop :=
  Tendsto (fun d : ℕ => Real.log (linearProgram d) / (d : ℝ))
    atTop (nhds ((1 / 2 : ℝ) * Real.log (Real.exp 1 / (2 * Real.pi))))

def SharpPackingRootAsymptotic : Prop :=
  Tendsto (fun d : ℕ => (linearProgram d) ^ ((d : ℝ)⁻¹))
    atTop (nhds criticalPackingBase)

end

noncomputable section

def shortCutoff (ε : ℝ) : ℝ := ε ^ 3

def shortEndpoint (ε : ℝ) : ℝ := 10 * Real.log (1 / ε)

def shellLocation (ε : ℝ) : ℝ := ε⁻¹ ^ 3

def shellWeight (ε : ℝ) : ℝ :=
  Real.exp (-(3 : ℝ) * ε * shellLocation ε / 8)

def shortMargin (ε a : ℝ) : ℝ := 1 - 10 * ε * (1 + a)

def beta (ε : ℝ) : ℝ := ε / 4

def plusPolynomial (ε : ℝ) (z : ℂ) : ℂ :=
  1 + z ^ 2 + (beta ε : ℂ) + Complex.I * z * (1 + z ^ 2)

def minusPolynomial (ε : ℝ) (z : ℂ) : ℂ :=
  1 + z ^ 2 + (beta ε : ℂ) - Complex.I * z * (1 + z ^ 2)

theorem shellWeight_pos (ε : ℝ) : 0 < shellWeight ε := by
  exact Real.exp_pos _

theorem beta_pos {ε : ℝ} (hε : 0 < ε) : 0 < beta ε := by
  exact div_pos hε (by norm_num)

theorem plusPolynomial_imaginary (ε u : ℝ) :
    plusPolynomial ε (Complex.I * (u : ℂ)) =
      ((beta ε + (1 - u) ^ 2 * (1 + u) : ℝ) : ℂ) := by
  push_cast
  try dsimp [plusPolynomial]
  ring_nf
  simp [Complex.I_sq]; ring

theorem minusPolynomial_imaginary (ε u : ℝ) :
    minusPolynomial ε (Complex.I * (u : ℂ)) =
      ((beta ε + (1 - u) * (1 + u) ^ 2 : ℝ) : ℂ) := by
  push_cast
  try dsimp [minusPolynomial]
  ring_nf
  simp [Complex.I_sq]; ring

theorem plusPolynomial_imaginary_re_pos {ε u : ℝ}
    (hε : 0 < ε) (hu : -1 < u) :
    0 < (plusPolynomial ε (Complex.I * (u : ℂ))).re := by
  have hs : 0 ≤ (1 - u) ^ 2 * (1 + u) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  rw [plusPolynomial_imaginary, Complex.ofReal_re]
  exact add_pos_of_pos_of_nonneg (beta_pos hε) hs

theorem minusPolynomial_imaginary_re_neg {ε u : ℝ}
    (hε : 0 < ε) (hu : 1 + ε / 4 ≤ u) :
    (minusPolynomial ε (Complex.I * (u : ℂ))).re < 0 := by
  rw [minusPolynomial_imaginary, Complex.ofReal_re]
  have huone : 1 ≤ u := by linarith
  have hs : (4 : ℝ) ≤ (1 + u) ^ 2 := by
    nlinarith [sq_nonneg (u - 1)]
  have ht : ε / 4 ≤ u - 1 := by linarith
  have hproduct : ε ≤ (u - 1) * (1 + u) ^ 2 := by
    calc
      ε = (ε / 4) * 4 := by ring
      _ ≤ (u - 1) * (1 + u) ^ 2 :=
        mul_le_mul ht hs (by norm_num) (by linarith)
  unfold beta
  nlinarith

end

noncomputable section

open MeasureTheory
open scoped FourierTransform

def mellinFrequency (ℓ : ℝ) (profile : ℝ → ℂ) (t : ℝ) : ℂ :=
  mellin profile ((ℓ : ℂ) - Complex.I * (t : ℂ))

theorem mellinFrequency_eq_fourier
    (ℓ : ℝ) (profile : ℝ → ℂ) (t : ℝ) :
    mellinFrequency ℓ profile t =
      (𝓕 (fun u : ℝ =>
        Real.exp (-ℓ * u) • profile (Real.exp (-u))))
          (-t / (2 * Real.pi)) := by
  unfold mellinFrequency
  simpa using!
    (mellin_eq_fourier profile
      (s := (ℓ : ℂ) - Complex.I * (t : ℂ)))

def mellinMultiplier (ℓ t : ℝ) : ℂ :=
  Complex.exp
      (Complex.I * (t : ℂ) * (Real.log Real.pi : ℂ)) *
    Complex.Gamma (((ℓ : ℂ) - Complex.I * (t : ℂ)) / 2) /
    Complex.Gamma (((ℓ : ℂ) + Complex.I * (t : ℂ)) / 2)

theorem mellinDenominator_re_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    0 < (((ℓ : ℂ) + Complex.I * (t : ℂ)) / 2).re := by
  simpa using! (half_pos hℓ)

theorem mellinMultiplier_denominator_ne_zero
    {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    Complex.Gamma (((ℓ : ℂ) + Complex.I * (t : ℂ)) / 2) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (mellinDenominator_re_pos hℓ t)

theorem gamma_add_nat_eq_product (z : ℂ)
    (hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0) (k : ℕ) :
    Complex.Gamma (z + (k : ℂ)) =
      Complex.Gamma z * ∏ j ∈ Finset.range k, (z + (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one (z + (k : ℂ)) (hz k), ih,
      Finset.prod_range_succ]
    ring

theorem integer_gamma_product (k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    Complex.Gamma ((k : ℂ) + Complex.I * (y : ℂ) / 2) =
      Complex.Gamma (Complex.I * (y : ℂ) / 2) *
        ∏ j ∈ Finset.range k,
          ((j : ℂ) + Complex.I * (y : ℂ) / 2) := by
  let z : ℂ := Complex.I * (y : ℂ) / 2
  have hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0 := by
    intro j hj
    have him := congrArg Complex.im hj
    try dsimp [z] at him
    norm_num at him
    exact hy (by linarith)
  simpa [z, add_comm] using! gamma_add_nat_eq_product z hz k

theorem half_integer_gamma_product (k : ℕ) (y : ℝ) :
    Complex.Gamma
        ((k : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2) =
      Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2) *
        ∏ j ∈ Finset.range k,
          ((j : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2) := by
  let z : ℂ := (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2
  have hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0 := by
    intro j hj
    have hre := congrArg Complex.re hj
    try dsimp [z] at hre
    norm_num at hre
    have hjnonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  simpa [z, add_comm, add_left_comm, add_assoc] using!
    gamma_add_nat_eq_product z hz k

end

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform SchwartzMap

def IsEven {d : ℕ} (f : TestFunction d) : Prop :=
  ∀ x : Euclidean d, f (-x) = f x

theorem IsRadial.even {d : ℕ} {f : TestFunction d}
    (hf : IsRadial f) : IsEven f := by
  intro x
  exact hf (-x) x (by simp)

theorem fourierInv_apply_zero {d : ℕ} (f : TestFunction d) :
    (𝓕⁻ f : TestFunction d) (0 : Euclidean d) =
      ∫ x : Euclidean d, f x := by
  calc
    (𝓕⁻ f : TestFunction d) (0 : Euclidean d) =
        (𝓕⁻ (f : Euclidean d → ℂ)) (0 : Euclidean d) :=
      congrFun (SchwartzMap.fourierInv_coe f) 0
    _ = ∫ x : Euclidean d, f x := by
      rw [Real.fourierInv_eq]
      simp

theorem inverse_positive {d : ℕ} (g : TestFunction d)
    (hn : ∀ x : Euclidean d, 0 ≤ (g x).re) (hp : 0 < (g (0 : Euclidean d)).re) :
    0 < ((𝓕⁻ g) (0 : Euclidean d)).re := by
  rw [fourierInv_apply_zero]
  have hi : (∫ x : Euclidean d, (g x).re) = (∫ x : Euclidean d, g x).re :=
    integral_re g.integrable
  rw [← hi]
  exact integral_pos_of_integrable_nonneg_ne_zero
    (f := fun x : Euclidean d => (g x).re)
    (Complex.continuous_re.comp g.continuous) g.integrable.re hn hp.ne'

theorem admissible_zero_pos {d : ℕ} (f : Admissible d) :
    0 < (f.function (0 : Euclidean d)).re := by
  have he := inverse_positive (𝓕 f.function) f.fourier_nonneg f.fourier_zero_pos
  rwa [FourierTransform.fourierInv_fourier_eq] at he

theorem quotient_pos {d : ℕ} (f : Admissible d) : 0 < quotient f := by
  exact div_pos (admissible_zero_pos f) f.fourier_zero_pos

theorem quotientSet_bddBelow (d : ℕ) : BddBelow (quotientSet d) := by
  refine ⟨0, ?_⟩
  rintro y ⟨f, rfl⟩
  exact (quotient_pos f).le

theorem normalizedCost_nonneg {d : ℕ} (f : Admissible d) :
    0 ≤ normalizedCost f := by
  exact div_nonneg (Real.rpow_nonneg (quotient_pos f).le _)
    (Real.sqrt_nonneg _)

theorem normalizedCostSet_bddBelow (d : ℕ) :
    BddBelow (Set.range (normalizedCost (d := d))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨f, rfl⟩
  exact normalizedCost_nonneg f

theorem fourier_sq_apply {d : ℕ} (f : TestFunction d) (x : Euclidean d) :
    ((𝓕 (𝓕 f) : TestFunction d) x) = f (-x) := by
  have hinv := congrArg (fun g : TestFunction d => g (-x))
    (show (𝓕⁻ (𝓕 f) : TestFunction d) = f from
      FourierTransform.fourierInv_fourier_eq f)
  have hchange :
      ((𝓕⁻ (𝓕 f) : TestFunction d) (-x)) =
        ((𝓕 (𝓕 f) : TestFunction d) x) := by
    calc
      ((𝓕⁻ (𝓕 f) : TestFunction d) (-x)) =
          (𝓕⁻ ((𝓕 f : TestFunction d) : Euclidean d → ℂ)) (-x) :=
        congrFun (SchwartzMap.fourierInv_coe (𝓕 f)) (-x)
      _ = (𝓕 ((𝓕 f : TestFunction d) : Euclidean d → ℂ)) x := by
        rw [Real.fourierInv_eq_fourier_neg]
        simp
      _ = ((𝓕 (𝓕 f) : TestFunction d) x) :=
        (congrFun (SchwartzMap.fourier_coe (𝓕 f)) x).symm
  exact hchange ▸ hinv

theorem fourier_sq_of_radial {d : ℕ} (f : TestFunction d)
    (hf : IsRadial f) : (𝓕 (𝓕 f) : TestFunction d) = f := by
  ext x
  rw [fourier_sq_apply]
  exact hf.even x

def antiFourierPart {d : ℕ} (f : TestFunction d) : TestFunction d :=
  𝓕 f - f

theorem fourier_antiFourierPart {d : ℕ} (f : TestFunction d)
    (hf : IsRadial f) :
    (𝓕 (antiFourierPart f) : TestFunction d) = -antiFourierPart f := by
  rw [antiFourierPart, sub_eq_add_neg, FourierTransform.fourier_add,
    FourierTransform.fourier_neg, fourier_sq_of_radial f hf]
  simp

theorem antiFourierPart_zero {d : ℕ} (f : TestFunction d)
    (hbalance : (𝓕 f : TestFunction d) (0 : Euclidean d) = f 0) :
    antiFourierPart f (0 : Euclidean d) = 0 := by
  change (𝓕 f : TestFunction d) 0 - f 0 = 0
  exact sub_eq_zero.mpr hbalance

theorem antiFourierPart_nonneg_of_signs {d : ℕ}
    (f : TestFunction d) (R : ℝ)
    (hfourier : ∀ x : Euclidean d, 0 ≤ ((𝓕 f) x).re)
    (houtside : ∀ x : Euclidean d, R ≤ ‖x‖ → (f x).re ≤ 0)
    (x : Euclidean d) (hx : R ≤ ‖x‖) :
    0 ≤ (antiFourierPart f x).re := by
  change 0 ≤ ((𝓕 f) x).re - (f x).re
  linarith [hfourier x, houtside x hx]

structure AntiFourierWitness (d : ℕ) (R : ℝ) where
  function : TestFunction d
  real : IsRealValued function
  radial : IsRadial function
  nonzero : function ≠ 0
  anti_fourier : (𝓕 function : TestFunction d) = -function
  zero_value : function (0 : Euclidean d) = 0
  eventually_nonneg :
    ∀ x : Euclidean d, R ≤ ‖x‖ → 0 ≤ (function x).re

def UniformAntiFourierSignRadius : Prop :=
  ∀ c : ℝ, 0 < c → c < criticalRadius →
    ∀ᶠ d : ℕ in atTop,
      IsEmpty (AntiFourierWitness d (c * Real.sqrt (d : ℝ)))

end

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology RealInnerProductSpace ENNReal NNReal

local instance (d : ℕ) : ContinuousSMul ℝ (Euclidean d) :=
  inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))

def dilationEquiv (d : ℕ) (a : ℝ) (ha : a ≠ 0) :
    Euclidean d ≃L[ℝ] Euclidean d :=
  (LinearEquiv.smulOfNeZero ℝ (Euclidean d) a ha).toContinuousLinearEquiv

@[simp] theorem dilationEquiv_apply (d : ℕ) (a : ℝ) (ha : a ≠ 0)
    (x : Euclidean d) : dilationEquiv d a ha x = a • x := by
  rfl

def dilate {d : ℕ} (f : TestFunction d) (a : ℝ) (ha : 0 < a) :
    TestFunction d :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (dilationEquiv d a ha.ne') f

@[simp] theorem dilate_apply {d : ℕ} (f : TestFunction d)
    (a : ℝ) (ha : 0 < a) (x : Euclidean d) :
    dilate f a ha x = f (a • x) := by
  rfl

@[simp] theorem dilate_zero {d : ℕ} (f : TestFunction d)
    (a : ℝ) (ha : 0 < a) :
    dilate f a ha (0 : Euclidean d) = f 0 := by
  simp

theorem IsRealValued.dilate {d : ℕ} {f : TestFunction d}
    (hf : IsRealValued f) (a : ℝ) (ha : 0 < a) :
    IsRealValued (dilate f a ha) := by
  intro x
  exact hf (a • x)

theorem IsRadial.dilate {d : ℕ} {f : TestFunction d}
    (hf : IsRadial f) (a : ℝ) (ha : 0 < a) :
    IsRadial (dilate f a ha) := by
  intro x y hxy
  apply hf
  simp [norm_smul, hxy]

theorem fourier_dilate_apply {d : ℕ} (f : TestFunction d)
    (a : ℝ) (ha : 0 < a) (ξ : Euclidean d) :
    ((𝓕 (dilate f a ha) : TestFunction d) ξ) =
      (a ^ d)⁻¹ • ((𝓕 f : TestFunction d) (a⁻¹ • ξ)) := by
  have hinner (x : Euclidean d) :
      @inner ℝ (Euclidean d) _ (a • x) (a⁻¹ • ξ) =
        @inner ℝ (Euclidean d) _ x ξ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  calc
    ((𝓕 (dilate f a ha) : TestFunction d) ξ) =
        (𝓕 ((dilate f a ha : TestFunction d) : Euclidean d → ℂ)) ξ :=
      congrFun (SchwartzMap.fourier_coe (dilate f a ha)) ξ
    _ = ∫ x : Euclidean d,
          Complex.exp
            ((↑(-2 * Real.pi * @inner ℝ (Euclidean d) _ x ξ) : ℂ) * Complex.I) •
              f (a • x) := by
      rw [Real.fourier_eq']
      rfl
    _ = ∫ x : Euclidean d,
          (fun y : Euclidean d =>
            Complex.exp
              ((↑(-2 * Real.pi *
                @inner ℝ (Euclidean d) _ y (a⁻¹ • ξ)) : ℂ) * Complex.I) • f y)
            (a • x) := by
      congr 1
      funext x
      simp only [hinner x]
    _ = (a ^ d)⁻¹ •
          ∫ y : Euclidean d,
            Complex.exp
              ((↑(-2 * Real.pi *
                @inner ℝ (Euclidean d) _ y (a⁻¹ • ξ)) : ℂ) * Complex.I) • f y := by
      simpa [finrank_euclideanSpace] using!
        (MeasureTheory.Measure.integral_comp_smul_of_nonneg
          (volume : Measure (Euclidean d))
          (fun y : Euclidean d =>
            Complex.exp
              ((↑(-2 * Real.pi *
                @inner ℝ (Euclidean d) _ y (a⁻¹ • ξ)) : ℂ) * Complex.I) • f y)
          a (hR := ha.le))
    _ = (a ^ d)⁻¹ • ((𝓕 f : TestFunction d) (a⁻¹ • ξ)) := by
      rw [← Real.fourier_eq']
      rw [SchwartzMap.fourier_coe]

theorem fourier_dilate_zero {d : ℕ} (f : TestFunction d)
    (a : ℝ) (ha : 0 < a) :
    ((𝓕 (dilate f a ha) : TestFunction d) (0 : Euclidean d)) =
      (a ^ d)⁻¹ • ((𝓕 f : TestFunction d) (0 : Euclidean d)) := by
  simpa using! fourier_dilate_apply f a ha 0

def balancingScale {d : ℕ} (f : Admissible d) : ℝ :=
  (((𝓕 f.function : TestFunction d) (0 : Euclidean d)).re /
      (f.function (0 : Euclidean d)).re) ^ ((d : ℝ)⁻¹)

theorem balancingScale_pos {d : ℕ} (f : Admissible d) :
    0 < balancingScale f := by
  unfold balancingScale
  exact Real.rpow_pos_of_pos
    (div_pos f.fourier_zero_pos (admissible_zero_pos f)) _

theorem balancingScale_pow {d : ℕ} (f : Admissible d) (hd : 0 < d) :
    balancingScale f ^ d =
      ((𝓕 f.function : TestFunction d) (0 : Euclidean d)).re /
        (f.function (0 : Euclidean d)).re := by
  unfold balancingScale
  exact Real.rpow_inv_natCast_pow
    (div_pos f.fourier_zero_pos (admissible_zero_pos f)).le
    (Nat.ne_of_gt hd)

theorem balancingScale_inv_eq_quotient_rpow {d : ℕ} (f : Admissible d) :
    (balancingScale f)⁻¹ = quotient f ^ ((d : ℝ)⁻¹) := by
  unfold balancingScale quotient
  rw [← Real.inv_rpow
    (div_pos f.fourier_zero_pos (admissible_zero_pos f)).le]
  rw [inv_div]

theorem balancingScale_inv_eq_normalizedCost_mul_sqrt {d : ℕ}
    (f : Admissible d) (hd : 0 < d) :
    (balancingScale f)⁻¹ = normalizedCost f * Real.sqrt (d : ℝ) := by
  rw [balancingScale_inv_eq_quotient_rpow]
  unfold normalizedCost
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  field_simp

def balancedFunction {d : ℕ} (f : Admissible d) : TestFunction d :=
  dilate f.function (balancingScale f) (balancingScale_pos f)

@[simp] theorem balancedFunction_apply {d : ℕ} (f : Admissible d)
    (x : Euclidean d) :
    balancedFunction f x = f.function (balancingScale f • x) := by
  rfl

theorem balancedFunction_real {d : ℕ} (f : Admissible d) :
    IsRealValued (balancedFunction f) :=
  f.real.dilate (balancingScale f) (balancingScale_pos f)

theorem balancedFunction_radial {d : ℕ} (f : Admissible d) :
    IsRadial (balancedFunction f) :=
  f.radial.dilate (balancingScale f) (balancingScale_pos f)

theorem balancedFunction_fourier_real {d : ℕ} (f : Admissible d) :
    IsRealValued (𝓕 (balancedFunction f) : TestFunction d) := by
  intro ξ
  unfold balancedFunction
  rw [fourier_dilate_apply, Complex.smul_im,
    f.fourier_real ((balancingScale f)⁻¹ • ξ)]
  simp

theorem balancedFunction_fourier_nonneg {d : ℕ} (f : Admissible d)
    (ξ : Euclidean d) :
    0 ≤ ((𝓕 (balancedFunction f) : TestFunction d) ξ).re := by
  unfold balancedFunction
  rw [fourier_dilate_apply, Complex.smul_re]
  simpa [smul_eq_mul] using!
    mul_nonneg
      (inv_nonneg.mpr (pow_nonneg (balancingScale_pos f).le d))
      (f.fourier_nonneg ((balancingScale f)⁻¹ • ξ))

theorem balancedFunction_fourier_radial {d : ℕ} (f : Admissible d) :
    IsRadial (𝓕 (balancedFunction f) : TestFunction d) := by
  intro x y hxy
  let A : Euclidean d ≃ₗᵢ[ℝ] Euclidean d :=
    Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hA : A x = y := Submodule.reflection_sub hxy
  have hcomp :
      (balancedFunction f : Euclidean d → ℂ) ∘ A = balancedFunction f := by
    funext z
    exact balancedFunction_radial f (A z) z (A.norm_map z)
  change (𝓕 (balancedFunction f : Euclidean d → ℂ)) x =
    (𝓕 (balancedFunction f : Euclidean d → ℂ)) y
  calc
    (𝓕 (balancedFunction f : Euclidean d → ℂ)) x =
        (𝓕 ((balancedFunction f : Euclidean d → ℂ) ∘ A)) x := by
      rw [hcomp]
    _ = (𝓕 (balancedFunction f : Euclidean d → ℂ)) (A x) :=
      Real.fourier_comp_linearIsometry A
        (balancedFunction f : Euclidean d → ℂ) x
    _ = (𝓕 (balancedFunction f : Euclidean d → ℂ)) y := by rw [hA]

theorem balancedFunction_fourier_zero {d : ℕ} (f : Admissible d)
    (hd : 0 < d) :
    ((𝓕 (balancedFunction f) : TestFunction d)
      (0 : Euclidean d)) = balancedFunction f 0 := by
  unfold balancedFunction
  rw [fourier_dilate_zero, balancingScale_pow f hd, dilate_zero]
  apply Complex.ext
  · rw [Complex.smul_re]
    change
      (((𝓕 f.function : TestFunction d) (0 : Euclidean d)).re /
        (f.function (0 : Euclidean d)).re)⁻¹ *
          ((𝓕 f.function : TestFunction d) (0 : Euclidean d)).re =
        (f.function (0 : Euclidean d)).re
    field_simp [f.fourier_zero_pos.ne', (admissible_zero_pos f).ne']
  · rw [Complex.smul_im]
    change
      (((𝓕 f.function : TestFunction d) (0 : Euclidean d)).re /
        (f.function (0 : Euclidean d)).re)⁻¹ *
          ((𝓕 f.function : TestFunction d) (0 : Euclidean d)).im =
        (f.function (0 : Euclidean d)).im
    rw [f.fourier_real, f.real]
    simp

theorem balancedFunction_outside_nonpos {d : ℕ} (f : Admissible d)
    (x : Euclidean d) (hx : (balancingScale f)⁻¹ ≤ ‖x‖) :
    (balancedFunction f x).re ≤ 0 := by
  apply f.outside_nonpos (balancingScale f • x)
  have h := mul_le_mul_of_nonneg_left hx (balancingScale_pos f).le
  rw [mul_inv_cancel₀ (balancingScale_pos f).ne'] at h
  simpa [norm_smul, Real.norm_eq_abs,
    abs_of_pos (balancingScale_pos f)] using! h

def balancedAntiFourierPart {d : ℕ} (f : Admissible d) : TestFunction d :=
  antiFourierPart (balancedFunction f)

theorem fourier_balancedAntiFourierPart {d : ℕ} (f : Admissible d) :
    (𝓕 (balancedAntiFourierPart f) : TestFunction d) =
      -balancedAntiFourierPart f := by
  exact fourier_antiFourierPart (balancedFunction f)
    (balancedFunction_radial f)

theorem balancedAntiFourierPart_zero {d : ℕ} (f : Admissible d)
    (hd : 0 < d) :
    balancedAntiFourierPart f (0 : Euclidean d) = 0 := by
  exact antiFourierPart_zero (balancedFunction f)
    (balancedFunction_fourier_zero f hd)

theorem balancedAntiFourierPart_real {d : ℕ} (f : Admissible d) :
    IsRealValued (balancedAntiFourierPart f) := by
  intro x
  change (((𝓕 (balancedFunction f) : TestFunction d) x) -
    balancedFunction f x).im = 0
  rw [Complex.sub_im, balancedFunction_fourier_real f x,
    balancedFunction_real f x]
  norm_num

theorem balancedAntiFourierPart_radial {d : ℕ} (f : Admissible d) :
    IsRadial (balancedAntiFourierPart f) := by
  intro x y hxy
  change
    ((𝓕 (balancedFunction f) : TestFunction d) x) -
        balancedFunction f x =
      ((𝓕 (balancedFunction f) : TestFunction d) y) -
        balancedFunction f y
  rw [balancedFunction_fourier_radial f x y hxy,
    balancedFunction_radial f x y hxy]

theorem balancedAntiFourierPart_nonneg {d : ℕ} (f : Admissible d)
    (x : Euclidean d) (hx : (balancingScale f)⁻¹ ≤ ‖x‖) :
    0 ≤ (balancedAntiFourierPart f x).re := by
  exact antiFourierPart_nonneg_of_signs
    (balancedFunction f) ((balancingScale f)⁻¹)
    (balancedFunction_fourier_nonneg f)
    (balancedFunction_outside_nonpos f) x hx

theorem balancedAntiFourierPart_eq_zero_iff {d : ℕ} (f : Admissible d) :
    balancedAntiFourierPart f = 0 ↔
      (𝓕 (balancedFunction f) : TestFunction d) = balancedFunction f := by
  change (𝓕 (balancedFunction f) : TestFunction d) -
    balancedFunction f = 0 ↔ _
  exact sub_eq_zero

theorem balancedFunction_support_subset_of_anti_zero {d : ℕ}
    (f : Admissible d) (hzero : balancedAntiFourierPart f = 0) :
    Function.support (balancedFunction f : Euclidean d → ℂ) ⊆
      Metric.closedBall (0 : Euclidean d) (balancingScale f)⁻¹ := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hnot
  have hlarge : (balancingScale f)⁻¹ < ‖x‖ := lt_of_not_ge hnot
  have hself := (balancedAntiFourierPart_eq_zero_iff f).mp hzero
  have hnonneg : 0 ≤ (balancedFunction f x).re := by
    have hpoint :
        ((𝓕 (balancedFunction f) : TestFunction d) x) =
          balancedFunction f x :=
      congrArg (fun g : TestFunction d => g x) hself
    calc
      0 ≤ ((𝓕 (balancedFunction f) : TestFunction d) x).re :=
        balancedFunction_fourier_nonneg f x
      _ = (balancedFunction f x).re := congrArg Complex.re hpoint
  have hnonpos : (balancedFunction f x).re ≤ 0 :=
    balancedFunction_outside_nonpos f x hlarge.le
  have hre : (balancedFunction f x).re = 0 :=
    le_antisymm hnonpos hnonneg
  apply hx
  apply Complex.ext
  · simpa using! hre
  · simpa using! balancedFunction_real f x

theorem balancedFunction_hasCompactSupport_of_anti_zero {d : ℕ}
    (f : Admissible d) (hzero : balancedAntiFourierPart f = 0) :
    HasCompactSupport (balancedFunction f : Euclidean d → ℂ) := by
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euclidean d) (balancingScale f)⁻¹)
    (balancedFunction_support_subset_of_anti_zero f hzero)

def nonnegativeSchwartzDensity {d : ℕ} (g : TestFunction d)
    (hg : ∀ x : Euclidean d, 0 ≤ (g x).re) :
    Euclidean d → ℝ≥0 :=
  fun x => ⟨(g x).re, hg x⟩

theorem nonnegativeSchwartzDensity_continuous {d : ℕ}
    (g : TestFunction d) (hg : ∀ x : Euclidean d, 0 ≤ (g x).re) :
    Continuous (nonnegativeSchwartzDensity g hg) := by
  exact (Complex.continuous_re.comp g.continuous).subtype_mk hg

def nonnegativeSchwartzMeasure {d : ℕ} (g : TestFunction d)
    (hg : ∀ x : Euclidean d, 0 ≤ (g x).re) :
    Measure (Euclidean d) :=
  (volume : Measure (Euclidean d)).withDensity
    (fun x => (nonnegativeSchwartzDensity g hg x : ℝ≥0∞))

theorem integrableExpSet_nonnegativeSchwartzMeasure_eq_univ {d : ℕ}
    (g : TestFunction d) (hg : ∀ x : Euclidean d, 0 ≤ (g x).re)
    (hcompact : HasCompactSupport (g : Euclidean d → ℂ))
    (X : Euclidean d → ℝ) (hX : Continuous X) :
    ProbabilityTheory.integrableExpSet X
      (nonnegativeSchwartzMeasure g hg) = Set.univ := by
  ext t
  simp only [ProbabilityTheory.integrableExpSet, Set.mem_setOf_eq,
    Set.mem_univ, iff_true]
  unfold nonnegativeSchwartzMeasure
  rw [integrable_withDensity_iff_integrable_smul
    (nonnegativeSchwartzDensity_continuous g hg).measurable]
  simp_rw [NNReal.smul_def, smul_eq_mul]
  have hrealcompact :
      HasCompactSupport (fun x : Euclidean d => (g x).re) := by
    change HasCompactSupport (Complex.re ∘
      (g : Euclidean d → ℂ))
    exact hcompact.comp_left (by simp)
  have hcontinuous :
      Continuous (fun x : Euclidean d =>
        (g x).re * Real.exp (t * X x)) := by
    exact (Complex.continuous_re.comp g.continuous).mul
      (Real.continuous_exp.comp (continuous_const.mul hX))
  exact hcontinuous.integrable_of_hasCompactSupport
    hrealcompact.mul_right

theorem nonnegativeSchwartz_complexMGF_analytic {d : ℕ}
    (g : TestFunction d) (hg : ∀ x : Euclidean d, 0 ≤ (g x).re)
    (hcompact : HasCompactSupport (g : Euclidean d → ℂ))
    (X : Euclidean d → ℝ) (hX : Continuous X) :
    AnalyticOnNhd ℂ
      (ProbabilityTheory.complexMGF X
        (nonnegativeSchwartzMeasure g hg)) Set.univ := by
  have hset := integrableExpSet_nonnegativeSchwartzMeasure_eq_univ
    g hg hcompact X hX
  simpa [hset] using!
    (ProbabilityTheory.analyticOnNhd_complexMGF
      (X := X) (μ := nonnegativeSchwartzMeasure g hg))

theorem nonnegativeSchwartz_complexMGF_mul_I {d : ℕ}
    (g : TestFunction d) (hreal : IsRealValued g)
    (hg : ∀ x : Euclidean d, 0 ≤ (g x).re)
    (e : Euclidean d) (t : ℝ) :
    ProbabilityTheory.complexMGF
        (fun x : Euclidean d =>
          -2 * Real.pi * @inner ℝ (Euclidean d) _ x e)
        (nonnegativeSchwartzMeasure g hg)
        ((t : ℂ) * Complex.I) =
      ((𝓕 g : TestFunction d) (t • e)) := by
  calc
    ProbabilityTheory.complexMGF
        (fun x : Euclidean d =>
          -2 * Real.pi * @inner ℝ (Euclidean d) _ x e)
        (nonnegativeSchwartzMeasure g hg)
        ((t : ℂ) * Complex.I) =
      ∫ x : Euclidean d,
        nonnegativeSchwartzDensity g hg x •
          Complex.exp
            (((t : ℂ) * Complex.I) *
              (↑(-2 * Real.pi *
                @inner ℝ (Euclidean d) _ x e) : ℂ)) := by
        unfold ProbabilityTheory.complexMGF nonnegativeSchwartzMeasure
        rw [integral_withDensity_eq_integral_smul
          (nonnegativeSchwartzDensity_continuous g hg).measurable]
    _ = (𝓕 (g : Euclidean d → ℂ)) (t • e) := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      filter_upwards [] with x
      have hvalue : (↑((g x).re) : ℂ) = g x := by
        apply Complex.ext
        · simp
        · simpa using! (hreal x).symm
      have hexponent :
          ((t : ℂ) * Complex.I) *
              (↑(-2 * Real.pi *
                @inner ℝ (Euclidean d) _ x e) : ℂ) =
            (↑(-2 * Real.pi *
              @inner ℝ (Euclidean d) _ x (t • e)) : ℂ) *
                Complex.I := by
        rw [real_inner_smul_right]
        push_cast
        ring
      rw [NNReal.smul_def, Complex.real_smul, hexponent]
      change (↑((g x).re) : ℂ) * _ = _ * g x
      rw [hvalue, mul_comm]
    _ = ((𝓕 g : TestFunction d) (t • e)) :=
      (congrFun (SchwartzMap.fourier_coe g) (t • e)).symm

theorem analytic_eq_zero_of_imaginary_ray
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F Set.univ)
    (T : ℝ)
    (hvanish : ∀ t : ℝ, T < t → F ((t : ℂ) * Complex.I) = 0) :
    F = 0 := by
  let t₀ : ℝ := T + 1
  let z₀ : ℂ := (t₀ : ℂ) * Complex.I
  have hclosure :
      z₀ ∈ closure ({z : ℂ | F z = 0} \ {z₀}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let u : ℝ := t₀ + ε / 2
    let z : ℂ := (u : ℂ) * Complex.I
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · apply hvanish u
      try dsimp [u, t₀]
      linarith
    · intro hz
      have hu : u = t₀ := by
        have him := congrArg Complex.im hz
        simpa [z, z₀] using! him
      try dsimp [u] at hu
      linarith
    · dsimp [z₀, z, u]
      rw [dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [show t₀ - (t₀ + ε / 2) = -(ε / 2) by ring,
        abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  have heq :=
    hF.eqOn_zero_of_preconnected_of_mem_closure
      isPreconnected_univ (Set.mem_univ z₀) hclosure
  funext z
  exact heq (Set.mem_univ z)

theorem nonnegative_compact_fourier_fixed_eq_zero {d : ℕ}
    (hd : 0 < d) (g : TestFunction d)
    (hreal : IsRealValued g)
    (hg : ∀ x : Euclidean d, 0 ≤ (g x).re)
    (hcompact : HasCompactSupport (g : Euclidean d → ℂ))
    (hfixed : (𝓕 g : TestFunction d) = g) :
    g = 0 := by
  classical
  letI : Nontrivial (Euclidean d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := Euclidean d)
      (by simpa [finrank_euclideanSpace] using! hd)
  obtain ⟨e, he⟩ :=
    exists_norm_eq (Euclidean d) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨R, hR⟩ :=
    hcompact.isBounded.subset_closedBall (0 : Euclidean d)
  let X : Euclidean d → ℝ :=
    fun x => -2 * Real.pi * @inner ℝ (Euclidean d) _ x e
  have hX : Continuous X := by
    try dsimp [X]
    fun_prop
  let μ : Measure (Euclidean d) := nonnegativeSchwartzMeasure g hg
  let F : ℂ → ℂ := ProbabilityTheory.complexMGF X μ
  have hanalytic : AnalyticOnNhd ℂ F Set.univ := by
    try dsimp [F, μ]
    exact nonnegativeSchwartz_complexMGF_analytic g hg hcompact X hX
  have hvanish :
      ∀ t : ℝ, max R 0 < t → F ((t : ℂ) * Complex.I) = 0 := by
    intro t ht
    change
      ProbabilityTheory.complexMGF
          (fun x : Euclidean d =>
            -2 * Real.pi * @inner ℝ (Euclidean d) _ x e)
          (nonnegativeSchwartzMeasure g hg)
          ((t : ℂ) * Complex.I) = 0
    rw [nonnegativeSchwartz_complexMGF_mul_I g hreal hg e t,
      hfixed]
    by_contra hnonzero
    have hsupp :
        t • e ∈ Function.support (g : Euclidean d → ℂ) := by
      exact hnonzero
    have hbound : ‖t • e‖ ≤ R := by
      have hball := hR
        (subset_tsupport (g : Euclidean d → ℂ) hsupp)
      simpa only [Metric.mem_closedBall, dist_zero_right] using! hball
    have htpos : 0 < t := (le_max_right R 0).trans_lt ht
    have hnorm : ‖t • e‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, he, mul_one]
    rw [hnorm] at hbound
    exact (not_le_of_gt ((le_max_left R 0).trans_lt ht)) hbound
  have hFzero : F = 0 :=
    analytic_eq_zero_of_imaginary_ray F hanalytic (max R 0) hvanish
  have hFzero_at_zero : F 0 = 0 := by
    simpa using! congrFun hFzero (0 : ℂ)
  have hfourierzero :
      ((𝓕 g : TestFunction d) (0 : Euclidean d)) = 0 := by
    have hmomentzero :
        ProbabilityTheory.complexMGF
          (fun x : Euclidean d =>
            -2 * Real.pi * @inner ℝ (Euclidean d) _ x e)
          (nonnegativeSchwartzMeasure g hg) 0 = 0 := by
      exact hFzero_at_zero
    calc
      ((𝓕 g : TestFunction d) (0 : Euclidean d)) =
          ProbabilityTheory.complexMGF
            (fun x : Euclidean d =>
              -2 * Real.pi * @inner ℝ (Euclidean d) _ x e)
            (nonnegativeSchwartzMeasure g hg)
            ((0 : ℂ) * Complex.I) := by
        simpa using!
          (nonnegativeSchwartz_complexMGF_mul_I g hreal hg e 0).symm
      _ = 0 := by simpa using! hmomentzero
  have hfourier_integral :
      ((𝓕 g : TestFunction d) (0 : Euclidean d)) =
        ∫ x : Euclidean d, g x := by
    change (𝓕 (g : Euclidean d → ℂ)) 0 = _
    rw [Real.fourier_eq']
    simp
  have hintegral :
      (∫ x : Euclidean d, (g x).re) = 0 := by
    calc
      (∫ x : Euclidean d, (g x).re) =
          (∫ x : Euclidean d, g x).re :=
        integral_re g.integrable
      _ = ((𝓕 g : TestFunction d) (0 : Euclidean d)).re := by
        rw [hfourier_integral]
      _ = 0 := by rw [hfourierzero]; rfl
  by_contra hnonzero
  have hreal_nonzero :
      (fun x : Euclidean d => (g x).re) ≠ 0 := by
    intro hzero
    apply hnonzero
    ext x
    apply Complex.ext
    · simpa using! congrFun hzero x
    · simpa using! hreal x
  obtain ⟨x, hx⟩ :
      ∃ x : Euclidean d, (g x).re ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hreal_nonzero
    funext x
    simpa using! hnone x
  have hpositive :
      0 < ∫ x : Euclidean d, (g x).re :=
    integral_pos_of_integrable_nonneg_nonzero
      (Complex.continuous_re.comp g.continuous)
      g.integrable.re hg hx
  exact (ne_of_gt hpositive) hintegral

theorem balancedAntiFourierPart_ne_zero {d : ℕ}
    (f : Admissible d) (hd : 0 < d) :
    balancedAntiFourierPart f ≠ 0 := by
  intro hzero
  have hself := (balancedAntiFourierPart_eq_zero_iff f).mp hzero
  have hcompact := balancedFunction_hasCompactSupport_of_anti_zero f hzero
  have hnonneg :
      ∀ x : Euclidean d, 0 ≤ (balancedFunction f x).re := by
    intro x
    rw [← hself]
    exact balancedFunction_fourier_nonneg f x
  have hvanish :=
    nonnegative_compact_fourier_fixed_eq_zero hd
      (balancedFunction f) (balancedFunction_real f)
      hnonneg hcompact hself
  have horigin := congrArg
    (fun g : TestFunction d => (g (0 : Euclidean d)).re) hvanish
  have hpos : 0 < (balancedFunction f (0 : Euclidean d)).re := by
    simpa using! admissible_zero_pos f
  simpa using! hpos.ne' horigin

def AntiFourierWitness.monoRadius {d : ℕ} {R S : ℝ}
    (w : AntiFourierWitness d R) (hRS : R ≤ S) :
    AntiFourierWitness d S where
  function := w.function
  real := w.real
  radial := w.radial
  nonzero := w.nonzero
  anti_fourier := w.anti_fourier
  zero_value := w.zero_value
  eventually_nonneg := fun x hx =>
    w.eventually_nonneg x (hRS.trans hx)

def balancedAntiFourierWitness {d : ℕ} (f : Admissible d)
    (hd : 0 < d) :
    AntiFourierWitness d (balancingScale f)⁻¹ where
  function := balancedAntiFourierPart f
  real := balancedAntiFourierPart_real f
  radial := balancedAntiFourierPart_radial f
  nonzero := balancedAntiFourierPart_ne_zero f hd
  anti_fourier := fourier_balancedAntiFourierPart f
  zero_value := balancedAntiFourierPart_zero f hd
  eventually_nonneg := balancedAntiFourierPart_nonneg f

theorem normalizedCost_ge_of_no_antiFourierWitness {d : ℕ}
    (f : Admissible d) (hd : 0 < d) (c : ℝ)
    (hno : IsEmpty (AntiFourierWitness d (c * Real.sqrt (d : ℝ)))) :
    c ≤ normalizedCost f := by
  by_contra hnot
  have hcost : normalizedCost f < c := lt_of_not_ge hnot
  have hradius :
      (balancingScale f)⁻¹ ≤ c * Real.sqrt (d : ℝ) := by
    rw [balancingScale_inv_eq_normalizedCost_mul_sqrt f hd]
    exact mul_le_mul_of_nonneg_right hcost.le (Real.sqrt_nonneg _)
  exact hno.false
    ((balancedAntiFourierWitness f hd).monoRadius hradius)

end

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

theorem sqrt_pi_pow_eq_rpow (d : ℕ) :
    Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_nonneg]
  congr 1
  ring

theorem volume_unitBall {d : ℕ} (hd : 0 < d) :
    volume (ball (0 : Euclidean d) (1 : ℝ)) =
      ENNReal.ofReal (unitBallVolume d) := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  simpa [Fintype.card_fin, unitBallVolume, sqrt_pi_pow_eq_rpow] using!
    (EuclideanSpace.volume_ball (Fin d) (0 : Euclidean d) (1 : ℝ))

theorem unitBallVolume_even (k : ℕ) :
    unitBallVolume (2 * k) = Real.pi ^ k / (k.factorial : ℝ) := by
  unfold unitBallVolume
  have hhalf : ((↑(2 * k) : ℝ) / 2) = (k : ℝ) := by
    push_cast
    ring
  rw [hhalf, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

end

noncomputable section

open Filter MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology ENNReal

def radialUnitDirection {d : ℕ} (hd : 0 < d) : Euclidean d :=
  (EuclideanSpace.basisFun (Fin d) ℝ) ⟨0, hd⟩

theorem norm_radialUnitDirection {d : ℕ} (hd : 0 < d) :
    ‖radialUnitDirection hd‖ = 1 := by
  unfold radialUnitDirection
  exact (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one _

def radialProfile {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (r : ℝ) : ℂ :=
  f (r • radialUnitDirection hd)

theorem radialProfile_norm {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (hf : IsRadial f) (x : Euclidean d) :
    radialProfile hd f ‖x‖ = f x := by
  unfold radialProfile
  apply hf
  simp [norm_smul, norm_radialUnitDirection hd]

theorem radialProfile_neg {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (hf : IsRadial f) (r : ℝ) :
    radialProfile hd f (-r) = radialProfile hd f r := by
  unfold radialProfile
  apply hf
  simp [norm_smul, norm_radialUnitDirection hd]

set_option backward.isDefEq.respectTransparency true in
theorem radialProfile_continuous {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) :
    Continuous (radialProfile hd f) := by
  unfold radialProfile
  exact f.continuous.comp (continuous_id.smul continuous_const)

@[simp] theorem radialProfile_zero {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) :
    radialProfile hd f 0 = f (0 : Euclidean d) := by
  simp [radialProfile]

theorem radialProfile_real {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (hf : IsRealValued f) (r : ℝ) :
    (radialProfile hd f r).im = 0 :=
  hf (r • radialUnitDirection hd)

theorem volume_real_unitBall {d : ℕ} (hd : 0 < d) :
    volume.real (ball (0 : Euclidean d) (1 : ℝ)) =
      unitBallVolume d := by
  change (volume (ball (0 : Euclidean d) (1 : ℝ))).toReal =
    unitBallVolume d
  rw [volume_unitBall hd, ENNReal.toReal_ofReal
    (unitBallVolume_pos d).le]

def radialSurfaceArea (d : ℕ) : ℝ :=
  (d : ℝ) * unitBallVolume d

theorem radialSurfaceArea_pos {d : ℕ} (hd : 0 < d) :
    0 < radialSurfaceArea d := by
  unfold radialSurfaceArea
  exact mul_pos (by exact_mod_cast hd) (unitBallVolume_pos d)

theorem integral_radialProfile_mul {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (hf : IsRadial f) (w : ℝ → ℂ) :
    (∫ x : Euclidean d, f x * w ‖x‖) =
      radialSurfaceArea d •
        ∫ r : ℝ in Ioi 0,
          r ^ (d - 1) • (radialProfile hd f r * w r) := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  calc
    (∫ x : Euclidean d, f x * w ‖x‖) =
        ∫ x : Euclidean d,
          radialProfile hd f ‖x‖ * w ‖x‖ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [radialProfile_norm hd f hf x]
    _ = radialSurfaceArea d •
          ∫ r : ℝ in Ioi 0,
            r ^ (d - 1) • (radialProfile hd f r * w r) := by
      simpa [radialSurfaceArea, volume_real_unitBall hd,
        nsmul_eq_mul, finrank_euclideanSpace_fin, mul_assoc] using!
        (integral_fun_norm_addHaar
          (volume : Measure (Euclidean d))
          (fun r : ℝ => radialProfile hd f r * w r))

theorem integral_radialProfile_cpow {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (hf : IsRadial f) (s : ℂ) :
    (∫ x : Euclidean d,
      f x * (‖x‖ : ℂ) ^ (s - (d : ℂ))) =
      radialSurfaceArea d • mellin (radialProfile hd f) s := by
  rw [integral_radialProfile_mul hd f hf
    (fun r : ℝ => (r : ℂ) ^ (s - (d : ℂ)))]
  congr 1
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hrzero : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hcast :
      (((r ^ (d - 1) : ℝ) : ℂ)) =
        (r : ℂ) ^ ((d - 1 : ℕ) : ℂ) := by
    rw [Complex.cpow_natCast]
    norm_cast
  have hexponent :
      (((d - 1 : ℕ) : ℂ)) + (s - (d : ℂ)) = s - 1 := by
    rw [Nat.cast_sub hd]
    norm_num
  change
    (((r ^ (d - 1) : ℝ) : ℂ)) *
      (radialProfile hd f r * (r : ℂ) ^ (s - (d : ℂ))) =
        (r : ℂ) ^ (s - 1) * radialProfile hd f r
  rw [hcast]
  have hpower :
      (r : ℂ) ^ ((d - 1 : ℕ) : ℂ) *
        (r : ℂ) ^ (s - (d : ℂ)) =
          (r : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_add _ _ hrzero, hexponent]
  calc
    (r : ℂ) ^ ((d - 1 : ℕ) : ℂ) *
        (radialProfile hd f r *
          (r : ℂ) ^ (s - (d : ℂ))) =
      ((r : ℂ) ^ ((d - 1 : ℕ) : ℂ) *
        (r : ℂ) ^ (s - (d : ℂ))) * radialProfile hd f r := by
          ring
    _ = (r : ℂ) ^ (s - 1) * radialProfile hd f r := by
          rw [hpower]

def radialMellinFrequency {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (t : ℝ) : ℂ :=
  mellinFrequency ((d : ℝ) / 2) (radialProfile hd f) t

theorem radialMellinFrequency_eq_fourier {d : ℕ} (hd : 0 < d)
    (f : TestFunction d) (t : ℝ) :
    radialMellinFrequency hd f t =
      (𝓕 (fun u : ℝ =>
        Real.exp (-((d : ℝ) / 2) * u) •
          radialProfile hd f (Real.exp (-u))))
        (-t / (2 * Real.pi)) := by
  exact mellinFrequency_eq_fourier
    ((d : ℝ) / 2) (radialProfile hd f) t

end

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology RealInnerProductSpace

def gaussianMellinWeight (d : ℕ) (a : ℝ) (x : Euclidean d) : ℂ :=
  Complex.exp (-((a : ℂ) * (‖x‖ : ℂ) ^ 2))

theorem gaussianMellin_fourier_radial {d : ℕ} {f : TestFunction d}
    (hf : IsRadial f) : IsRadial (𝓕 f : TestFunction d) := by
  intro x y hxy
  let A : Euclidean d ≃ₗᵢ[ℝ] Euclidean d :=
    Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hA : A x = y := Submodule.reflection_sub hxy
  have hcomp : (f : Euclidean d → ℂ) ∘ A = f := by
    funext z
    exact hf (A z) z (A.norm_map z)
  change (𝓕 (f : Euclidean d → ℂ)) x =
    (𝓕 (f : Euclidean d → ℂ)) y
  calc
    (𝓕 (f : Euclidean d → ℂ)) x =
        (𝓕 ((f : Euclidean d → ℂ) ∘ A)) x := by rw [hcomp]
    _ = (𝓕 (f : Euclidean d → ℂ)) (A x) :=
      Real.fourier_comp_linearIsometry A (f : Euclidean d → ℂ) x
    _ = (𝓕 (f : Euclidean d → ℂ)) y := by rw [hA]

theorem gaussianMellinWeight_integrable {d : ℕ}
    (a : ℝ) (ha : 0 < a) :
    Integrable (gaussianMellinWeight d a)
      (volume : Measure (Euclidean d)) := by
  have hcomplex : 0 < (a : ℂ).re := by
    simpa using! ha
  simpa [gaussianMellinWeight] using!
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Euclidean d) hcomplex (0 : ℂ) (0 : Euclidean d))

theorem fourier_gaussianMellinWeight {d : ℕ}
    (a : ℝ) (ha : 0 < a) (ξ : Euclidean d) :
    (𝓕 (gaussianMellinWeight d a) : Euclidean d → ℂ) ξ =
      ((Real.pi : ℂ) / (a : ℂ)) ^ ((d : ℂ) / 2) *
        Complex.exp
          (-((Real.pi : ℂ) ^ 2) * (‖ξ‖ : ℂ) ^ 2 / (a : ℂ)) := by
  have hcomplex : 0 < (a : ℂ).re := by
    simpa using! ha
  simpa [gaussianMellinWeight, finrank_euclideanSpace] using!
    (fourier_gaussian_innerProductSpace (V := Euclidean d)
      hcomplex ξ)

theorem fourier_gaussianMellin_pairing {d : ℕ}
    (f : TestFunction d) (a : ℝ) (ha : 0 < a) :
    (∫ ξ : Euclidean d,
      ((𝓕 f : TestFunction d) ξ) * gaussianMellinWeight d a ξ) =
      ∫ x : Euclidean d,
        f x *
          (((Real.pi : ℂ) / (a : ℂ)) ^ ((d : ℂ) / 2) *
            Complex.exp
              (-((Real.pi : ℂ) ^ 2) * (‖x‖ : ℂ) ^ 2 /
                (a : ℂ))) := by
  have hflip :
      (innerₗ (Euclidean d)).flip = innerₗ (Euclidean d) := by
    ext x y
    change
      @inner ℝ (Euclidean d) _ y x =
        @inner ℝ (Euclidean d) _ x y
    exact real_inner_comm x y
  calc
    (∫ ξ : Euclidean d,
      ((𝓕 f : TestFunction d) ξ) * gaussianMellinWeight d a ξ) =
        ∫ ξ : Euclidean d,
          (𝓕 (f : Euclidean d → ℂ)) ξ *
            gaussianMellinWeight d a ξ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      exact congrArg
        (fun z : ℂ => z * gaussianMellinWeight d a ξ)
        (congrFun (SchwartzMap.fourier_coe f) ξ)
    _ = ∫ x : Euclidean d,
          f x *
            (𝓕 (gaussianMellinWeight d a) :
              Euclidean d → ℂ) x := by
      simpa only [smul_eq_mul, hflip] using!
        (VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ (Euclidean d))
          (μ := (volume : Measure (Euclidean d)))
          (ν := (volume : Measure (Euclidean d)))
          (f := (f : Euclidean d → ℂ))
          (g := gaussianMellinWeight d a)
          Real.continuous_fourierChar continuous_inner
          f.integrable (gaussianMellinWeight_integrable a ha))
    _ = ∫ x : Euclidean d,
          f x *
            (((Real.pi : ℂ) / (a : ℂ)) ^ ((d : ℂ) / 2) *
              Complex.exp
                (-((Real.pi : ℂ) ^ 2) * (‖x‖ : ℂ) ^ 2 /
                  (a : ℂ))) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [fourier_gaussianMellinWeight a ha x]

theorem schwartz_mul_norm_cpow_integrable {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (z : ℂ)
    (hlower : -(d : ℝ) < z.re) (hupper : z.re ≤ 0) :
    Integrable
      (fun x : Euclidean d => f x * (‖x‖ : ℂ) ^ z)
      (volume : Measure (Euclidean d)) := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpow : Measurable (fun x : Euclidean d => (‖x‖ : ℂ) ^ z) := by
    apply measurable_of_continuousOn_compl_singleton
      (0 : Euclidean d)
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hxzero : x ≠ 0 := by
      simpa only [mem_compl_iff, mem_singleton_iff] using! hx
    exact
      (Complex.continuousAt_ofReal_cpow_const ‖x‖ z
        (Or.inr (norm_ne_zero_iff.mpr hxzero))).comp
        continuous_norm.continuousAt
  have hmeas :
      AEStronglyMeasurable
        (fun x : Euclidean d => f x * (‖x‖ : ℂ) ^ z)
        (volume : Measure (Euclidean d)) :=
    (f.continuous.measurable.mul hpow).aestronglyMeasurable
  have hdim : 1 ≤ Module.finrank ℝ (Euclidean d) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hexponent :
      -z.re < (Module.finrank ℝ (Euclidean d) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact (neg_lt_of_neg_lt hlower)
  have hinner :
      IntegrableOn
        (fun x : Euclidean d => f x * (‖x‖ : ℂ) ^ z)
        (Metric.ball 0 1)
        (volume : Measure (Euclidean d)) := by
    apply MeasureTheory.integrableOn_ball_of_norm_le_rpow
      hdim hexponent (C := SchwartzMap.seminorm ℝ 0 0 f)
      (r := 1)
    · filter_upwards
        [ae_restrict_of_ae
          ((volume : Measure (Euclidean d)).ae_ne
            (0 : Euclidean d))] with x hx
      rw [norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos
          (norm_pos_iff.mpr hx), neg_neg]
      exact mul_le_mul_of_nonneg_right
        (SchwartzMap.norm_le_seminorm ℝ f x)
        (Real.rpow_nonneg (norm_nonneg x) z.re)
    · exact hmeas
  have houter :
      IntegrableOn
        (fun x : Euclidean d => f x * (‖x‖ : ℂ) ^ z)
        (Metric.ball (0 : Euclidean d) 1)ᶜ
        (volume : Measure (Euclidean d)) := by
    refine (f.integrable.norm.restrict).mono' hmeas.restrict ?_
    filter_upwards
      [ae_restrict_mem
        (Metric.isOpen_ball.measurableSet.compl)] with x hx
    have hnorm : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < (1 : ℝ) := by
        simpa [Metric.mem_ball, dist_zero_right] using! hx
      exact le_of_not_gt hnot
    rw [norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos
        (lt_of_lt_of_le zero_lt_one hnorm)]
    calc
      ‖f x‖ * ‖x‖ ^ z.re ≤ ‖f x‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos hnorm hupper)
          (norm_nonneg _)
      _ = ‖f x‖ := mul_one _
  have hglobal := hinner.union houter
  rwa [union_compl_self, integrableOn_univ] at hglobal

theorem gaussianMellinParameter_integrable
    (b : ℂ) (hb : 0 < b.re) (r : ℝ) (hr : 0 < r) :
    IntegrableOn
      (fun a : ℝ =>
        (a : ℂ) ^ (b - 1) *
          Complex.exp (-((r : ℂ) * (a : ℂ))))
      (Ioi 0) := by
  have hmeas :
      AEStronglyMeasurable
        (fun a : ℝ =>
          (a : ℂ) ^ (b - 1) *
            Complex.exp (-((r : ℂ) * (a : ℂ))))
        (volume.restrict (Ioi (0 : ℝ))) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro a ha
    apply
      (Complex.continuousAt_ofReal_cpow_const a (b - 1)
        (Or.inr (ne_of_gt ha))).mul
    fun_prop
  have hreal :
      IntegrableOn
        (fun a : ℝ =>
          a ^ (b.re - 1) * Real.exp (-(r * a)))
        (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using!
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := (1 : ℝ)) (s := b.re - 1) (b := r)
        (by linarith) (by norm_num) hr)
  apply (integrable_norm_iff hmeas).mp
  apply hreal.congr_fun _ measurableSet_Ioi
  intro a ha
  try dsimp
  rw [norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos ha,
    Complex.norm_exp]
  simp

theorem gaussianMellinParameter_norm_integral
    (b : ℂ) (hb : 0 < b.re) (r : ℝ) (hr : 0 < r) :
    (∫ a : ℝ in Ioi 0,
      ‖(a : ℂ) ^ (b - 1) *
        Complex.exp (-((r : ℂ) * (a : ℂ)))‖) =
      (1 / r) ^ b.re * Real.Gamma b.re := by
  calc
    (∫ a : ℝ in Ioi 0,
      ‖(a : ℂ) ^ (b - 1) *
        Complex.exp (-((r : ℂ) * (a : ℂ)))‖) =
        ∫ a : ℝ in Ioi 0,
          a ^ (b.re - 1) * Real.exp (-(r * a)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      try dsimp
      rw [norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ha,
        Complex.norm_exp]
      simp
    _ = (1 / r) ^ b.re * Real.Gamma b.re :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr

theorem gaussianMellin_inv_sq_rpow
    (r b : ℝ) (hr : 0 ≤ r) :
    (1 / r ^ 2) ^ b = r ^ (-(2 * b)) := by
  calc
    (1 / r ^ 2) ^ b = (r ^ 2) ^ (-b) := by
      rw [one_div, Real.rpow_neg_eq_inv_rpow]
    _ = r ^ ((2 : ℝ) * (-b)) := by
      simpa using! (Real.rpow_natCast_mul hr 2 (-b)).symm
    _ = r ^ (-(2 * b)) := by
      congr 1
      ring

theorem gaussianMellin_inv_sq_cpow
    (r : ℝ) (hr : 0 ≤ r) (b : ℂ) :
    (1 / (((r ^ 2 : ℝ) : ℂ))) ^ b =
      (r : ℂ) ^ (-(2 * b)) := by
  calc
    (1 / (((r ^ 2 : ℝ) : ℂ))) ^ b =
        (((r ^ (-2 : ℝ) : ℝ) : ℂ)) ^ b := by
      rw [Real.rpow_neg hr, Real.rpow_two, Complex.ofReal_inv]
      simp only [one_div]
    _ = (r : ℂ) ^ (((-2 : ℝ) : ℂ) * b) :=
      (Complex.cpow_mul_ofReal_nonneg hr (-2) b).symm
    _ = (r : ℂ) ^ (-(2 * b)) := by
      congr 1
      push_cast
      ring

theorem gaussianMellin_div_cpow
    (p a : ℝ) (hp : 0 < p) (ha : 0 < a) (b : ℂ) :
    ((p : ℂ) / (a : ℂ)) ^ b =
      (p : ℂ) ^ b * (a : ℂ) ^ (-b) := by
  have hinv :
      (((a⁻¹ : ℝ) : ℂ)) ^ b = (a : ℂ) ^ (-b) := by
    simpa [Real.rpow_neg_one] using!
      (Complex.cpow_mul_ofReal_nonneg ha.le (-1) b).symm
  calc
    ((p : ℂ) / (a : ℂ)) ^ b =
        ((p : ℂ) * (((a⁻¹ : ℝ) : ℂ))) ^ b := by
      rw [Complex.ofReal_inv]
      rfl
    _ = (p : ℂ) ^ b * (((a⁻¹ : ℝ) : ℂ)) ^ b :=
      Complex.mul_cpow_ofReal_nonneg hp.le
        (inv_nonneg.mpr ha.le) b
    _ = (p : ℂ) ^ b * (a : ℂ) ^ (-b) := by
      rw [hinv]

theorem gaussianMellin_pi_coefficient (b q : ℂ) :
    (Real.pi : ℂ) ^ q *
        (((Real.pi ^ 2 : ℝ) : ℂ) ^ (b - q)) =
      (Real.pi : ℂ) ^ (2 * b - q) := by
  have hsquare :
      (((Real.pi ^ 2 : ℝ) : ℂ) ^ (b - q)) =
        (Real.pi : ℂ) ^ (2 * (b - q)) := by
    simpa [Real.rpow_two] using!
      (Complex.cpow_mul_ofReal_nonneg Real.pi_pos.le
        (2 : ℝ) (b - q)).symm
  rw [hsquare,
    ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
  congr 1
  ring

def gaussianMellinMixture {d : ℕ}
    (f : TestFunction d) (b : ℂ)
    (x : Euclidean d) (a : ℝ) : ℂ :=
  f x *
    ((a : ℂ) ^ (b - 1) *
      Complex.exp (-((‖x‖ : ℂ) ^ 2 * (a : ℂ))))

theorem gaussianMellinMixture_integrable {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (b : ℂ)
    (hb : 0 < b.re) (hbd : 2 * b.re < (d : ℝ)) :
    Integrable
      (Function.uncurry (gaussianMellinMixture f b))
      ((volume : Measure (Euclidean d)).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpow : Measurable (fun a : ℝ => (a : ℂ) ^ (b - 1)) := by
    apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
    apply continuousOn_of_forall_continuousAt
    intro a ha
    have hane : a ≠ 0 := by
      simpa only [mem_compl_iff, mem_singleton_iff] using! ha
    exact Complex.continuousAt_ofReal_cpow_const a (b - 1)
      (Or.inr hane)
  have hexp :
      Measurable
        (fun p : Euclidean d × ℝ =>
          Complex.exp
            (-((‖p.1‖ : ℂ) ^ 2 * (p.2 : ℂ)))) := by
    fun_prop
  have hmeas :
      AEStronglyMeasurable
        (Function.uncurry (gaussianMellinMixture f b))
        ((volume : Measure (Euclidean d)).prod
          (volume.restrict (Ioi (0 : ℝ)))) := by
    change
      AEStronglyMeasurable
        (fun p : Euclidean d × ℝ =>
          f p.1 *
            ((p.2 : ℂ) ^ (b - 1) *
              Complex.exp
                (-((‖p.1‖ : ℂ) ^ 2 * (p.2 : ℂ)))))
        _
    exact
      ((f.continuous.measurable.comp measurable_fst).mul
        ((hpow.comp measurable_snd).mul hexp)).aestronglyMeasurable
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards
      [(volume : Measure (Euclidean d)).ae_ne
        (0 : Euclidean d)] with x hx
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsquare : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm
    simpa only [gaussianMellinMixture, Complex.ofReal_pow] using!
      (gaussianMellinParameter_integrable b hb (‖x‖ ^ 2)
        hsquare).const_mul (f x)
  · have hnegative :
        -(d : ℝ) <
          ((-(2 * b.re) : ℝ) : ℂ).re := by
      simpa using! (show -(d : ℝ) < -(2 * b.re) by linarith)
    have hnonpositive :
        ((-(2 * b.re) : ℝ) : ℂ).re ≤ 0 := by
      simpa using! (show -(2 * b.re) ≤ 0 by linarith)
    have hrieszComplex :=
      schwartz_mul_norm_cpow_integrable hd f
        ((-(2 * b.re) : ℝ) : ℂ) hnegative hnonpositive
    have hriesz :
        Integrable
          (fun x : Euclidean d =>
            ‖f x‖ * ‖x‖ ^ (-(2 * b.re)))
          (volume : Measure (Euclidean d)) := by
      apply hrieszComplex.norm.congr
      filter_upwards
        [(volume : Measure (Euclidean d)).ae_ne
          (0 : Euclidean d)] with x hx
      rw [norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos
          (norm_pos_iff.mpr hx)]
      simp
    apply (hriesz.mul_const (Real.Gamma b.re)).congr
    filter_upwards
      [(volume : Measure (Euclidean d)).ae_ne
        (0 : Euclidean d)] with x hx
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsquare : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm
    change
      (‖f x‖ * ‖x‖ ^ (-(2 * b.re))) * Real.Gamma b.re =
        ∫ a : ℝ in Ioi 0,
          ‖gaussianMellinMixture f b x a‖
    calc
      (‖f x‖ * ‖x‖ ^ (-(2 * b.re))) * Real.Gamma b.re =
          ‖f x‖ *
            ((1 / ‖x‖ ^ 2) ^ b.re * Real.Gamma b.re) := by
        rw [gaussianMellin_inv_sq_rpow ‖x‖ b.re
          (norm_nonneg x)]
        ring
      _ = ‖f x‖ *
          (∫ a : ℝ in Ioi 0,
            ‖(a : ℂ) ^ (b - 1) *
              Complex.exp
                (-(((‖x‖ ^ 2 : ℝ) : ℂ) * (a : ℂ)))‖) := by
        rw [gaussianMellinParameter_norm_integral
          b hb (‖x‖ ^ 2) hsquare]
      _ = ∫ a : ℝ in Ioi 0,
          ‖f x‖ *
            ‖(a : ℂ) ^ (b - 1) *
              Complex.exp
                (-(((‖x‖ ^ 2 : ℝ) : ℂ) * (a : ℂ)))‖ := by
        rw [integral_const_mul]
      _ = ∫ a : ℝ in Ioi 0,
          ‖gaussianMellinMixture f b x a‖ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro a _
        simp only [gaussianMellinMixture, norm_mul,
          Complex.ofReal_pow]

theorem gaussianMellinMixture_fubini {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (b : ℂ)
    (hb : 0 < b.re) (hbd : 2 * b.re < (d : ℝ)) :
    (∫ x : Euclidean d,
      ∫ a : ℝ in Ioi 0, gaussianMellinMixture f b x a) =
      ∫ a : ℝ in Ioi 0,
        ∫ x : Euclidean d, gaussianMellinMixture f b x a := by
  exact integral_integral_swap
    (gaussianMellinMixture_integrable hd f b hb hbd)

theorem gaussianMellinMixture_parameter_integral {d : ℕ}
    (f : TestFunction d) (b : ℂ) (hb : 0 < b.re)
    (x : Euclidean d) (hx : x ≠ 0) :
    (∫ a : ℝ in Ioi 0, gaussianMellinMixture f b x a) =
      f x *
        ((‖x‖ : ℂ) ^ (-(2 * b)) * Complex.Gamma b) := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsquare : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm
  change
    (∫ a : ℝ in Ioi 0,
      f x *
        ((a : ℂ) ^ (b - 1) *
          Complex.exp (-((‖x‖ : ℂ) ^ 2 * (a : ℂ))))) = _
  rw [integral_const_mul]
  have hgamma :=
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hb hsquare
  have hgamma' :
      (∫ a : ℝ in Ioi 0,
        (a : ℂ) ^ (b - 1) *
          Complex.exp (-((‖x‖ : ℂ) ^ 2 * (a : ℂ)))) =
        (1 / (((‖x‖ ^ 2 : ℝ) : ℂ))) ^ b *
          Complex.Gamma b := by
    simpa only [Complex.ofReal_pow] using! hgamma
  rw [hgamma',
    gaussianMellin_inv_sq_cpow ‖x‖ (norm_nonneg x) b]

def gaussianMellinPairingProfile {d : ℕ}
    (f : TestFunction d) (a : ℝ) : ℂ :=
  ∫ x : Euclidean d, f x * gaussianMellinWeight d a x

theorem mellin_gaussianMellinPairingProfile {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (b : ℂ)
    (hb : 0 < b.re) (hbd : 2 * b.re < (d : ℝ)) :
    mellin (gaussianMellinPairingProfile f) b =
      Complex.Gamma b *
        (∫ x : Euclidean d,
          f x * (‖x‖ : ℂ) ^ (-(2 * b))) := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  unfold mellin
  simp only [smul_eq_mul]
  calc
    (∫ a : ℝ in Ioi 0,
      (a : ℂ) ^ (b - 1) * gaussianMellinPairingProfile f a) =
        ∫ a : ℝ in Ioi 0,
          ∫ x : Euclidean d, gaussianMellinMixture f b x a := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a _
      try dsimp
      unfold gaussianMellinPairingProfile
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [gaussianMellinWeight, gaussianMellinMixture]
      have hexp :
          Complex.exp (-((a : ℂ) * (‖x‖ : ℂ) ^ 2)) =
            Complex.exp (-((‖x‖ : ℂ) ^ 2 * (a : ℂ))) := by
        congr 1
        ring
      rw [hexp]
      ring
    _ = ∫ x : Euclidean d,
          ∫ a : ℝ in Ioi 0,
            gaussianMellinMixture f b x a :=
      (gaussianMellinMixture_fubini hd f b hb hbd).symm
    _ = ∫ x : Euclidean d,
          f x *
            ((‖x‖ : ℂ) ^ (-(2 * b)) * Complex.Gamma b) := by
      apply integral_congr_ae
      filter_upwards
        [(volume : Measure (Euclidean d)).ae_ne
          (0 : Euclidean d)] with x hx
      exact gaussianMellinMixture_parameter_integral
        f b hb x hx
    _ = Complex.Gamma b *
          (∫ x : Euclidean d,
            f x * (‖x‖ : ℂ) ^ (-(2 * b))) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

theorem gaussianMellinPairingProfile_fourier {d : ℕ}
    (f : TestFunction d) (a : ℝ) (ha : 0 < a) :
    gaussianMellinPairingProfile (𝓕 f : TestFunction d) a =
      ((Real.pi : ℂ) / (a : ℂ)) ^ ((d : ℂ) / 2) *
        gaussianMellinPairingProfile f (Real.pi ^ 2 / a) := by
  unfold gaussianMellinPairingProfile
  rw [fourier_gaussianMellin_pairing f a ha,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold gaussianMellinWeight
  push_cast
  have hexp :
      Complex.exp
          (-((Real.pi : ℂ) ^ 2) * (‖x‖ : ℂ) ^ 2 / (a : ℂ)) =
        Complex.exp
          (-((Real.pi : ℂ) ^ 2 / (a : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
    congr 1
    ring
  rw [hexp]
  ring

theorem mellin_gaussianMellinPairingProfile_fourier {d : ℕ}
    (f : TestFunction d) (b : ℂ) :
    mellin
        (gaussianMellinPairingProfile (𝓕 f : TestFunction d)) b =
      (Real.pi : ℂ) ^ ((d : ℂ) / 2) *
        (((Real.pi ^ 2 : ℝ) : ℂ) ^
          (b - (d : ℂ) / 2) *
            mellin (gaussianMellinPairingProfile f)
              ((d : ℂ) / 2 - b)) := by
  let q : ℂ := (d : ℂ) / 2
  let P : ℝ := Real.pi ^ 2
  have hP : 0 < P := by
    try dsimp [P]
    positivity
  have hrewrite :
      mellin
          (gaussianMellinPairingProfile
            (𝓕 f : TestFunction d)) b =
        mellin
          (fun a : ℝ =>
            (Real.pi : ℂ) ^ q •
              ((a : ℂ) ^ (-q) •
                gaussianMellinPairingProfile f (P * a⁻¹))) b := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    simp only [smul_eq_mul]
    rw [gaussianMellinPairingProfile_fourier f a ha]
    change
      (a : ℂ) ^ (b - 1) *
          (((Real.pi : ℂ) / (a : ℂ)) ^ q *
            gaussianMellinPairingProfile f (P / a)) =
        (a : ℂ) ^ (b - 1) *
          ((Real.pi : ℂ) ^ q *
            ((a : ℂ) ^ (-q) *
              gaussianMellinPairingProfile f (P * a⁻¹)))
    rw [gaussianMellin_div_cpow Real.pi a Real.pi_pos ha q,
      div_eq_mul_inv]
    ring
  calc
    mellin
        (gaussianMellinPairingProfile
          (𝓕 f : TestFunction d)) b =
        mellin
          (fun a : ℝ =>
            (Real.pi : ℂ) ^ q •
              ((a : ℂ) ^ (-q) •
                gaussianMellinPairingProfile f (P * a⁻¹))) b :=
      hrewrite
    _ = (Real.pi : ℂ) ^ q *
          mellin
            (fun a : ℝ =>
              (a : ℂ) ^ (-q) •
                gaussianMellinPairingProfile f (P * a⁻¹)) b := by
      simpa only [smul_eq_mul] using!
        (mellin_const_smul
          (fun a : ℝ =>
            (a : ℂ) ^ (-q) •
              gaussianMellinPairingProfile f (P * a⁻¹))
          b ((Real.pi : ℂ) ^ q))
    _ = (Real.pi : ℂ) ^ q *
          mellin
            (fun a : ℝ =>
              gaussianMellinPairingProfile f (P * a⁻¹))
            (b - q) := by
      rw [mellin_cpow_smul]
      simp only [sub_eq_add_neg]
    _ = (Real.pi : ℂ) ^ q *
          mellin
            (fun a : ℝ => gaussianMellinPairingProfile f (P * a))
            (-(b - q)) := by
      rw [mellin_comp_inv
        (fun a : ℝ => gaussianMellinPairingProfile f (P * a))
        (b - q)]
    _ = (Real.pi : ℂ) ^ q *
          ((P : ℂ) ^ (b - q) *
            mellin (gaussianMellinPairingProfile f) (q - b)) := by
      rw [mellin_comp_mul_left
        (gaussianMellinPairingProfile f) (-(b - q)) hP]
      simp only [smul_eq_mul, neg_sub]
    _ = (Real.pi : ℂ) ^ ((d : ℂ) / 2) *
          (((Real.pi ^ 2 : ℝ) : ℂ) ^
            (b - (d : ℂ) / 2) *
              mellin (gaussianMellinPairingProfile f)
                ((d : ℂ) / 2 - b)) := by
      rfl

theorem fourier_riesz_pairing {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (b : ℂ)
    (hb : 0 < b.re) (hbd : 2 * b.re < (d : ℝ)) :
    Complex.Gamma b *
        (∫ ξ : Euclidean d,
          (𝓕 f : TestFunction d) ξ *
            (‖ξ‖ : ℂ) ^ (-(2 * b))) =
      (Real.pi : ℂ) ^ ((d : ℂ) / 2) *
        (((Real.pi ^ 2 : ℝ) : ℂ) ^
          (b - (d : ℂ) / 2) *
            (Complex.Gamma ((d : ℂ) / 2 - b) *
              (∫ x : Euclidean d,
                f x *
                  (‖x‖ : ℂ) ^
                    (-(2 * ((d : ℂ) / 2 - b)))))) := by
  have hdual : 0 < (((d : ℂ) / 2 - b).re) := by
    norm_num
    linarith
  have hdual_dimension :
      2 * (((d : ℂ) / 2 - b).re) < (d : ℝ) := by
    norm_num
    linarith
  calc
    Complex.Gamma b *
        (∫ ξ : Euclidean d,
          (𝓕 f : TestFunction d) ξ *
            (‖ξ‖ : ℂ) ^ (-(2 * b))) =
          mellin
            (gaussianMellinPairingProfile
              (𝓕 f : TestFunction d)) b :=
      (mellin_gaussianMellinPairingProfile
        hd (𝓕 f : TestFunction d) b hb hbd).symm
    _ = (Real.pi : ℂ) ^ ((d : ℂ) / 2) *
          (((Real.pi ^ 2 : ℝ) : ℂ) ^
            (b - (d : ℂ) / 2) *
              mellin (gaussianMellinPairingProfile f)
                ((d : ℂ) / 2 - b)) :=
      mellin_gaussianMellinPairingProfile_fourier f b
    _ = (Real.pi : ℂ) ^ ((d : ℂ) / 2) *
          (((Real.pi ^ 2 : ℝ) : ℂ) ^
            (b - (d : ℂ) / 2) *
              (Complex.Gamma ((d : ℂ) / 2 - b) *
                (∫ x : Euclidean d,
                  f x *
                    (‖x‖ : ℂ) ^
                      (-(2 * ((d : ℂ) / 2 - b)))))) := by
      rw [mellin_gaussianMellinPairingProfile hd f
        ((d : ℂ) / 2 - b) hdual hdual_dimension]

theorem fourier_riesz_pairing_strip {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (s : ℂ)
    (hs : 0 < s.re) (hsd : s.re < (d : ℝ)) :
    Complex.Gamma (((d : ℂ) - s) / 2) *
        (∫ ξ : Euclidean d,
          (𝓕 f : TestFunction d) ξ *
            (‖ξ‖ : ℂ) ^ (s - (d : ℂ))) =
      (Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) *
          (∫ x : Euclidean d,
            f x * (‖x‖ : ℂ) ^ (-s))) := by
  let b : ℂ := ((d : ℂ) - s) / 2
  have hb : 0 < b.re := by
    try dsimp [b]
    norm_num
    linarith
  have hbd : 2 * b.re < (d : ℝ) := by
    try dsimp [b]
    norm_num
    linarith
  have hleft : -(2 * b) = s - (d : ℂ) := by
    try dsimp [b]
    ring
  have hdual : (d : ℂ) / 2 - b = s / 2 := by
    try dsimp [b]
    ring
  have hpi :
      2 * b - (d : ℂ) / 2 = (d : ℂ) / 2 - s := by
    try dsimp [b]
    ring
  have hright : -(2 * (s / 2)) = -s := by
    ring
  have h := fourier_riesz_pairing hd f b hb hbd
  rw [← mul_assoc] at h
  rw [gaussianMellin_pi_coefficient b ((d : ℂ) / 2),
    hleft, hdual, hpi, hright] at h
  simpa only [b] using! h

theorem radial_fourier_mellin_strip {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (s : ℂ) (hs : 0 < s.re) (hsd : s.re < (d : ℝ)) :
    mellin (radialProfile hd (𝓕 f : TestFunction d)) s =
      ((Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
        Complex.Gamma (s / 2) /
          Complex.Gamma (((d : ℂ) - s) / 2)) *
            mellin (radialProfile hd f) ((d : ℂ) - s) := by
  have hdual : 0 < ((((d : ℂ) - s) / 2).re) := by
    norm_num
    linarith
  have hgamma :
      Complex.Gamma (((d : ℂ) - s) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hdual
  have hsurface : (radialSurfaceArea d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radialSurfaceArea_pos hd).ne'
  have hhat :=
    integral_radialProfile_cpow hd
      (𝓕 f : TestFunction d)
      (gaussianMellin_fourier_radial hf) s
  have hprimal :
      (∫ x : Euclidean d,
        f x * (‖x‖ : ℂ) ^ (-s)) =
        radialSurfaceArea d •
          mellin (radialProfile hd f) ((d : ℂ) - s) := by
    have hexponent :
        ((d : ℂ) - s) - (d : ℂ) = -s := by
      ring
    simpa only [hexponent] using!
      (integral_radialProfile_cpow hd f hf ((d : ℂ) - s))
  have h := fourier_riesz_pairing_strip hd f s hs hsd
  rw [hhat, hprimal] at h
  simp only [Complex.real_smul] at h
  have hcancel :
      Complex.Gamma (((d : ℂ) - s) / 2) *
          mellin (radialProfile hd (𝓕 f : TestFunction d)) s =
        (Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
          (Complex.Gamma (s / 2) *
            mellin (radialProfile hd f) ((d : ℂ) - s)) := by
    apply mul_left_cancel₀ hsurface
    calc
      (radialSurfaceArea d : ℂ) *
          (Complex.Gamma (((d : ℂ) - s) / 2) *
            mellin (radialProfile hd (𝓕 f : TestFunction d)) s) =
          Complex.Gamma (((d : ℂ) - s) / 2) *
            ((radialSurfaceArea d : ℂ) *
              mellin (radialProfile hd (𝓕 f : TestFunction d)) s) := by
        ring
      _ = (Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
            (Complex.Gamma (s / 2) *
              ((radialSurfaceArea d : ℂ) *
                mellin (radialProfile hd f) ((d : ℂ) - s))) := h
      _ = (radialSurfaceArea d : ℂ) *
            ((Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
              (Complex.Gamma (s / 2) *
                mellin (radialProfile hd f) ((d : ℂ) - s))) := by
        ring
  calc
    mellin (radialProfile hd (𝓕 f : TestFunction d)) s =
        ((Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
          (Complex.Gamma (s / 2) *
            mellin (radialProfile hd f) ((d : ℂ) - s))) /
            Complex.Gamma (((d : ℂ) - s) / 2) := by
      apply (eq_div_iff hgamma).2
      simpa only [mul_comm] using! hcancel
    _ = ((Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) *
          Complex.Gamma (s / 2) /
            Complex.Gamma (((d : ℂ) - s) / 2)) *
              mellin (radialProfile hd f) ((d : ℂ) - s) := by
      ring

theorem radialMellinMultiplier {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (t : ℝ) :
    radialMellinFrequency hd (𝓕 f : TestFunction d) t =
      mellinMultiplier ((d : ℝ) / 2) t *
        radialMellinFrequency hd f (-t) := by
  let q : ℂ := (d : ℂ) / 2
  let s : ℂ := q - Complex.I * (t : ℂ)
  have hs : 0 < s.re := by
    try dsimp [s, q]
    norm_num
    exact Nat.cast_pos.mpr hd
  have hsd : s.re < (d : ℝ) := by
    try dsimp [s, q]
    norm_num
    exact Nat.cast_pos.mpr hd
  have hphase :
      (Real.pi : ℂ) ^ ((d : ℂ) / 2 - s) =
        Complex.exp
          (Complex.I * (t : ℂ) *
            (Real.log Real.pi : ℂ)) := by
    have hexponent :
        (d : ℂ) / 2 - s = Complex.I * (t : ℂ) := by
      try dsimp [s, q]
      ring
    rw [hexponent,
      Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le]
    congr 1
    ring
  have hcomplement :
      (d : ℂ) - s = q + Complex.I * (t : ℂ) := by
    try dsimp [s, q]
    ring
  have h := radial_fourier_mellin_strip hd f hf s hs hsd
  rw [hphase, hcomplement] at h
  unfold radialMellinFrequency mellinFrequency mellinMultiplier
  simpa [s, q, mul_neg, sub_neg_eq_add] using! h

#print axioms radialMellinMultiplier

end

end CohnElkies

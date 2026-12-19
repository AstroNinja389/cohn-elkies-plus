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
import OpenCE01A

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace Topology

theorem saddleMellinGamma_meromorphic :
    Meromorphic (fun z : ℂ => Complex.Gamma (z / 2)) := by
  intro z
  have hg : MeromorphicAt Complex.Gamma (z / 2) :=
    Meromorphic.Gamma (z / 2)
  have ha : AnalyticAt ℂ (fun u : ℂ => u / 2) z := by
    fun_prop
  simpa [Function.comp_def] using!
    (MeromorphicAt.comp_analyticAt
      (g := fun u : ℂ => u / 2) (x := z) hg ha)

theorem plusSaddleMellinData_meromorphic {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    Meromorphic (plusSaddleMellinData ε ℓ) := by
  have hregular : Meromorphic (plusSaddleRegularMellinFactor ε ℓ) :=
    meromorphicOn_univ.mp
      (plusSaddleRegularMellinFactor_analyticOnNhd
        hε horder ℓ).meromorphicOn
  have hproduct := saddleMellinGamma_meromorphic.mul hregular
  intro z
  rw [show plusSaddleMellinData ε ℓ =
      (fun w : ℂ => Complex.Gamma (w / 2) *
        plusSaddleRegularMellinFactor ε ℓ w) by
    funext w
    exact plusSaddleMellinData_eq_gamma_mul_regular ε ℓ w]
  exact hproduct z

theorem minusSaddleMellinData_meromorphic {ε : ℝ}
    (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    Meromorphic (minusSaddleMellinData ε ℓ) := by
  have hregular : Meromorphic (minusSaddleRegularMellinFactor ε ℓ) :=
    meromorphicOn_univ.mp
      (minusSaddleRegularMellinFactor_analyticOnNhd
        hε horder ℓ).meromorphicOn
  have hproduct := saddleMellinGamma_meromorphic.mul hregular
  intro z
  rw [show minusSaddleMellinData ε ℓ =
      (fun w : ℂ => Complex.Gamma (w / 2) *
        minusSaddleRegularMellinFactor ε ℓ w) by
    funext w
    exact minusSaddleMellinData_eq_gamma_mul_regular ε ℓ w]
  exact hproduct z

theorem saddleMellinGamma_differentiableAt_of_re_pos
    {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) z := by
  have hhalf : 0 < (z / 2).re := by
    simpa using! half_pos hz
  have hg : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
    Complex.differentiableAt_Gamma (z / 2) (by
      intro n hn
      have hnonpositive : (-(n : ℂ)).re ≤ 0 := by simp
      exact (not_lt_of_ge hnonpositive) (hn ▸ hhalf))
  exact hg.comp z (by fun_prop)

theorem saddleMellinGamma_differentiableOn_rightHalfPlane :
    DifferentiableOn ℂ
      (fun z : ℂ => Complex.Gamma (z / 2))
      {z : ℂ | 0 < z.re} := by
  intro z hz
  exact (saddleMellinGamma_differentiableAt_of_re_pos
    hz).differentiableWithinAt

theorem plusSaddleMellinData_differentiableOn_rightHalfPlane
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    DifferentiableOn ℂ (plusSaddleMellinData ε ℓ)
      {z : ℂ | 0 < z.re} := by
  rw [show plusSaddleMellinData ε ℓ =
      (fun z : ℂ => Complex.Gamma (z / 2) *
        plusSaddleRegularMellinFactor ε ℓ z) by
    funext z
    exact plusSaddleMellinData_eq_gamma_mul_regular ε ℓ z]
  exact saddleMellinGamma_differentiableOn_rightHalfPlane.mul
    (plusSaddleRegularMellinFactor_differentiable
      hε horder ℓ).differentiableOn

theorem minusSaddleMellinData_differentiableOn_rightHalfPlane
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε) (ℓ : ℝ) :
    DifferentiableOn ℂ (minusSaddleMellinData ε ℓ)
      {z : ℂ | 0 < z.re} := by
  rw [show minusSaddleMellinData ε ℓ =
      (fun z : ℂ => Complex.Gamma (z / 2) *
        minusSaddleRegularMellinFactor ε ℓ z) by
    funext z
    exact minusSaddleMellinData_eq_gamma_mul_regular ε ℓ z]
  exact saddleMellinGamma_differentiableOn_rightHalfPlane.mul
    (minusSaddleRegularMellinFactor_differentiable
      hε horder ℓ).differentiableOn

theorem saddleMellinShellArgument_zero {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    Complex.I * ((0 : ℂ) - (ℓ : ℂ)) / (ℓ : ℂ) =
      -Complex.I := by
  have hc : (ℓ : ℂ) ≠ 0 := by
    exact_mod_cast hℓ.ne'
  field_simp [hc]; ring

theorem saddleMellinShellArgument_neg_even {ℓ : ℝ}
    (hℓ : 0 < ℓ) (n : ℕ) :
    Complex.I *
        ((-((2 * n : ℕ) : ℂ)) - (ℓ : ℂ)) / (ℓ : ℂ) =
      Complex.I *
        ((-(1 + 2 * (n : ℝ) / ℓ) : ℝ) : ℂ) := by
  have hc : (ℓ : ℂ) ≠ 0 := by
    exact_mod_cast hℓ.ne'
  push_cast
  field_simp [hc]; ring

theorem mellinShellPhase_neg_I (ε : ℝ) :
    mellinShellPhase ε (-Complex.I) =
      (realHyperbolicShellPhase ε 1 : ℂ) := by
  calc
    mellinShellPhase ε (-Complex.I) =
        mellinShellPhase ε Complex.I :=
          mellinShellPhase_neg ε Complex.I
    _ = (realHyperbolicShellPhase ε 1 : ℂ) := by
          simpa using! mellinShellPhase_imaginary ε 1

theorem plusPolynomial_neg_I (ε : ℝ) :
    plusPolynomial ε (-Complex.I) = (beta ε : ℂ) := by
  simpa using! plusPolynomial_imaginary ε (-1)

theorem minusPolynomial_neg_I (ε : ℝ) :
    minusPolynomial ε (-Complex.I) = (beta ε : ℂ) := by
  simpa using! minusPolynomial_imaginary ε (-1)

theorem saddleRegularMellinFactor_zero
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) :
    saddleRegularMellinFactor ε ℓ 0 =
      ((Real.pi ^ (ℓ / 2) *
        Real.exp (ℓ * realHyperbolicShellPhase ε 1) : ℝ) : ℂ) := by
  have hpi :
      Complex.exp
        (((ℓ : ℂ) - (0 : ℂ)) *
          (Real.log Real.pi : ℂ) / 2) =
        ((Real.pi ^ (ℓ / 2) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hphase :
      Complex.exp
        ((ℓ : ℂ) * mellinShellPhase ε (-Complex.I)) =
        (Real.exp
          (ℓ * realHyperbolicShellPhase ε 1) : ℂ) := by
    rw [mellinShellPhase_neg_I,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  unfold saddleRegularMellinFactor
  rw [saddleMellinShellArgument_zero hℓ, hpi, hphase,
    ← Complex.ofReal_mul]

theorem saddleRegularMellinFactor_neg_even
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    saddleRegularMellinFactor ε ℓ (-((2 * n : ℕ) : ℂ)) =
      ((Real.pi ^ (ℓ / 2 + (n : ℝ)) *
        Real.exp
          (ℓ * realHyperbolicShellPhase ε
            (1 + 2 * (n : ℝ) / ℓ)) : ℝ) : ℂ) := by
  have hpi :
      Complex.exp
        (((ℓ : ℂ) - (-((2 * n : ℕ) : ℂ))) *
          (Real.log Real.pi : ℂ) / 2) =
        ((Real.pi ^ (ℓ / 2 + (n : ℝ)) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hphase :
      Complex.exp
        ((ℓ : ℂ) * mellinShellPhase ε
          (Complex.I *
            ((-((2 * n : ℕ) : ℂ)) - (ℓ : ℂ)) / (ℓ : ℂ))) =
        (Real.exp
          (ℓ * realHyperbolicShellPhase ε
            (1 + 2 * (n : ℝ) / ℓ)) : ℂ) := by
    rw [saddleMellinShellArgument_neg_even hℓ n,
      mellinShellPhase_imaginary,
      realHyperbolicShellPhase_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  unfold saddleRegularMellinFactor
  rw [hpi, hphase, ← Complex.ofReal_mul]

theorem plusSaddleRegularMellinFactor_neg_even
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    plusSaddleRegularMellinFactor ε ℓ
        (-((2 * n : ℕ) : ℂ)) =
      ((Real.pi ^ (ℓ / 2 + (n : ℝ)) *
        Real.exp
          (ℓ * realHyperbolicShellPhase ε
            (1 + 2 * (n : ℝ) / ℓ)) : ℝ) : ℂ) *
        plusPolynomial ε
          (Complex.I *
            ((-(1 + 2 * (n : ℝ) / ℓ) : ℝ) : ℂ)) := by
  unfold plusSaddleRegularMellinFactor
  rw [saddleRegularMellinFactor_neg_even hℓ n,
    saddleMellinShellArgument_neg_even hℓ n]

theorem two_mul_plusSaddleRegularMellinFactor_zero
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) :
    (2 : ℂ) * plusSaddleRegularMellinFactor ε ℓ 0 =
      (saddleOriginValue ε ℓ : ℂ) := by
  unfold plusSaddleRegularMellinFactor saddleOriginValue
  rw [saddleRegularMellinFactor_zero hℓ,
    saddleMellinShellArgument_zero hℓ,
    plusPolynomial_neg_I]
  push_cast
  ring

theorem two_mul_minusSaddleRegularMellinFactor_zero
    {ε ℓ : ℝ} (hℓ : 0 < ℓ) :
    (2 : ℂ) * minusSaddleRegularMellinFactor ε ℓ 0 =
      (saddleOriginValue ε ℓ : ℂ) := by
  unfold minusSaddleRegularMellinFactor saddleOriginValue
  rw [saddleRegularMellinFactor_zero hℓ,
    saddleMellinShellArgument_zero hℓ,
    minusPolynomial_neg_I]
  push_cast
  ring

theorem complexGamma_residue_neg_nat (n : ℕ) :
    Tendsto (fun z : ℂ => (z + (n : ℂ)) * Complex.Gamma z)
      (𝓝[≠] (-(n : ℂ)))
      (𝓝 (((-1 : ℂ) ^ n) / (n.factorial : ℂ))) := by
  induction n with
  | zero =>
      simpa using! Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
      have hshift : Tendsto (fun z : ℂ => z + 1)
          (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
          (𝓝[≠] (-(n : ℂ))) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · convert! ((tendsto_id.add_const (1 : ℂ)).mono_left
            nhdsWithin_le_nhds) using 1; simp [Nat.cast_add, Nat.cast_one]
        · filter_upwards [self_mem_nhdsWithin] with z hz
          simp only [Set.mem_compl_iff,
            Set.mem_singleton_iff] at hz ⊢
          intro heq
          apply hz
          simp only [Nat.cast_add, Nat.cast_one]
          linear_combination heq
      have hnonzero : (-((n + 1 : ℕ) : ℂ)) ≠ 0 := by
        exact neg_ne_zero.mpr (by
          exact_mod_cast Nat.succ_ne_zero n)
      have hden : Tendsto (fun z : ℂ => z)
          (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
          (𝓝 (-((n + 1 : ℕ) : ℂ))) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hquot := (ih.comp hshift).div hden hnonzero
      have hne : ∀ᶠ z in (𝓝[≠] (-((n + 1 : ℕ) : ℂ))),
          z ≠ (0 : ℂ) :=
        ((continuousAt_id :
          ContinuousAt (fun z : ℂ => z)
            (-((n + 1 : ℕ) : ℂ))).eventually_ne
              hnonzero).filter_mono nhdsWithin_le_nhds
      have htarget :
          (((-1 : ℂ) ^ n / (n.factorial : ℂ)) /
            (-((n + 1 : ℕ) : ℂ))) =
              ((-1 : ℂ) ^ (n + 1)) /
                ((n + 1).factorial : ℂ) := by
        have hn : ((n : ℂ) + 1) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero n
        have hf : (n.factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero n
        rw [Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ, pow_succ]
        field_simp [hn, hf]
      rw [← htarget]
      refine hquot.congr' ?_
      filter_upwards [hne] with z hz
      change
        ((z + 1 + (n : ℂ)) * Complex.Gamma (z + 1)) / z =
          (z + ((n + 1 : ℕ) : ℂ)) * Complex.Gamma z
      rw [Complex.Gamma_add_one z hz]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hz]; ring

theorem saddleGamma_residue_neg_even (n : ℕ) :
    Tendsto
      (fun z : ℂ =>
        (z + ((2 * n : ℕ) : ℂ)) * Complex.Gamma (z / 2))
      (𝓝[≠] (-((2 * n : ℕ) : ℂ)))
      (𝓝 ((2 : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hscale : Tendsto (fun z : ℂ => z / 2)
      (𝓝[≠] (-((2 * n : ℕ) : ℂ)))
      (𝓝[≠] (-(n : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · convert! ((tendsto_id.div_const (2 : ℂ)).mono_left
        nhdsWithin_le_nhds) using 1; simp [Nat.cast_mul]; ring
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff,
        Set.mem_singleton_iff] at hz ⊢
      intro heq
      apply hz
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linear_combination 2 * heq
  have hresidue :=
    ((complexGamma_residue_neg_nat n).comp hscale).const_mul
      (2 : ℂ)
  convert! hresidue using 1
  · funext z
    change
      (z + ((2 * n : ℕ) : ℂ)) * Complex.Gamma (z / 2) =
        2 * ((z / 2 + (n : ℂ)) * Complex.Gamma (z / 2))
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  · ring_nf

theorem gamma_add_nat_eq_product_of_lt (z : ℂ) (k : ℕ)
    (hz : ∀ j : ℕ, j < k → z + (j : ℂ) ≠ 0) :
    Complex.Gamma (z + (k : ℂ)) =
      Complex.Gamma z *
        ∏ j ∈ Finset.range k, (z + (j : ℂ)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
      have hprevious : ∀ j : ℕ, j < k → z + (j : ℂ) ≠ 0 := by
        intro j hj
        exact hz j (Nat.lt_succ_of_lt hj)
      have hlast : z + (k : ℂ) ≠ 0 :=
        hz k (Nat.lt_succ_self k)
      rw [Nat.cast_succ, ← add_assoc,
        Complex.Gamma_add_one (z + (k : ℂ)) hlast,
        ih z hprevious, Finset.prod_range_succ]
      ring

def saddlePoleStrip (n : ℕ) : Set ℂ :=
  {z : ℂ |
    -(2 * ((n : ℝ) + 1)) < z.re ∧
      z.re < -(2 * (n : ℝ)) + 1}

theorem saddlePole_mem_strip (n : ℕ) :
    (-((2 * n : ℕ) : ℂ)) ∈ saddlePoleStrip n := by
  change
    -(2 * ((n : ℝ) + 1)) <
        (-((2 * n : ℕ) : ℂ)).re ∧
      (-((2 * n : ℕ) : ℂ)).re <
        -(2 * (n : ℝ)) + 1
  constructor <;>
    norm_num [Nat.cast_mul, Complex.mul_re]

theorem isOpen_saddlePoleStrip (n : ℕ) :
    IsOpen (saddlePoleStrip n) := by
  exact (isOpen_lt (continuous_const (y := -(2 * ((n:ℝ)+1))) ) Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (continuous_const (y := -(2 * (n:ℝ))+1)))

def saddlePoleLowerProduct (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, (z / 2 + (j : ℂ))

theorem saddlePoleLowerProduct_ne_zero
    {n : ℕ} {z : ℂ} (hz : z ∈ saddlePoleStrip n) :
    saddlePoleLowerProduct n z ≠ 0 := by
  unfold saddlePoleLowerProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  have hjreal : (j : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hjn
  intro hzero
  have hre := congrArg Complex.re hzero
  norm_num at hre
  change
    -(2 * ((n : ℝ) + 1)) < z.re ∧
      z.re < -(2 * (n : ℝ)) + 1 at hz
  linarith

def saddleNthGammaPoleNumerator (n : ℕ) (z : ℂ) : ℂ :=
  (2 : ℂ) *
    Complex.Gamma (z / 2 + ((n + 1 : ℕ) : ℂ)) /
      saddlePoleLowerProduct n z

theorem saddlePoleLowerProduct_differentiable (n : ℕ) :
    Differentiable ℂ (saddlePoleLowerProduct n) := by
  unfold saddlePoleLowerProduct
  fun_prop

theorem saddleGamma_eq_nthPoleNumerator_div
    {n : ℕ} {z : ℂ}
    (hstrip : z ∈ saddlePoleStrip n)
    (hpole : z ≠ (-((2 * n : ℕ) : ℂ))) :
    Complex.Gamma (z / 2) =
      saddleNthGammaPoleNumerator n z /
        (z + ((2 * n : ℕ) : ℂ)) := by
  have hden : saddlePoleLowerProduct n z ≠ 0 :=
    saddlePoleLowerProduct_ne_zero hstrip
  have hterms :
      ∀ j : ℕ, j < n → z / 2 + (j : ℂ) ≠ 0 := by
    have hproduct :
        (∏ j ∈ Finset.range n,
          (z / 2 + (j : ℂ))) ≠ 0 := by
      simpa [saddlePoleLowerProduct] using! hden
    intro j hj
    exact (Finset.prod_ne_zero_iff.mp hproduct)
      j (Finset.mem_range.mpr hj)
  have hfinite :
      ∀ j : ℕ, j < n + 1 →
        z / 2 + (j : ℂ) ≠ 0 := by
    intro j hj
    by_cases heq : j = n
    · subst j
      intro hzero
      apply hpole
      push_cast at hzero ⊢
      linear_combination 2 * hzero
    · exact hterms j (by omega)
  have hrec :=
    gamma_add_nat_eq_product_of_lt (z / 2)
      (n + 1) hfinite
  rw [Finset.prod_range_succ] at hrec
  have hcoordinate :
      z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
    intro hzero
    apply hpole
    push_cast at hzero ⊢
    linear_combination hzero
  unfold saddleNthGammaPoleNumerator
  rw [hrec]
  change Complex.Gamma (z / 2) =
    2 *
      (Complex.Gamma (z / 2) *
        ((∏ j ∈ Finset.range n,
          (z / 2 + (j : ℂ))) *
          (z / 2 + (n : ℂ)))) /
      saddlePoleLowerProduct n z /
        (z + ((2 * n : ℕ) : ℂ))
  rw [show saddlePoleLowerProduct n z =
      ∏ j ∈ Finset.range n, (z / 2 + (j : ℂ)) by rfl]
  have hproduct :
      (∏ j ∈ Finset.range n,
        (z / 2 + (j : ℂ))) ≠ 0 := by
    simpa [saddlePoleLowerProduct] using! hden
  have hcancel :
      2 *
        (Complex.Gamma (z / 2) *
          ((∏ j ∈ Finset.range n,
            (z / 2 + (j : ℂ))) *
            (z / 2 + (n : ℂ)))) /
          (∏ j ∈ Finset.range n,
            (z / 2 + (j : ℂ))) =
        2 * Complex.Gamma (z / 2) *
          (z / 2 + (n : ℂ)) := by
    calc
      _ =
          (2 * Complex.Gamma (z / 2) *
            (z / 2 + (n : ℂ))) *
              (∏ j ∈ Finset.range n,
                (z / 2 + (j : ℂ))) /
              (∏ j ∈ Finset.range n,
                (z / 2 + (j : ℂ))) := by
            congr 1
            ring
      _ = _ := mul_div_cancel_right₀ _ hproduct
  rw [hcancel]
  field_simp [hcoordinate]; push_cast; ring

theorem saddleNthGammaPoleNumerator_differentiableOn (n : ℕ) :
    DifferentiableOn ℂ (saddleNthGammaPoleNumerator n)
      (saddlePoleStrip n) := by
  intro z hz
  have hpositive :
      0 < (z / 2 + ((n + 1 : ℕ) : ℂ)).re := by
    norm_num [Nat.cast_add]
    change
      -(2 * ((n : ℝ) + 1)) < z.re ∧
        z.re < -(2 * (n : ℝ)) + 1 at hz
    linarith [hz.1]
  have hgamma :
      DifferentiableAt ℂ Complex.Gamma
        (z / 2 + ((n + 1 : ℕ) : ℂ)) :=
    Complex.differentiableAt_Gamma _ (by
      intro m hm
      have hnonpositive : (-(m : ℂ)).re ≤ 0 := by simp
      exact (not_lt_of_ge hnonpositive) (hm ▸ hpositive))
  have hcompose :
      DifferentiableAt ℂ
        (fun w : ℂ =>
          Complex.Gamma
            (w / 2 + ((n + 1 : ℕ) : ℂ))) z :=
    hgamma.comp z (by fun_prop)
  have hnumerator := hcompose.const_mul (2 : ℂ)
  have hdenominator := saddlePoleLowerProduct_differentiable n z
  exact (hnumerator.div hdenominator
    (saddlePoleLowerProduct_ne_zero hz)).differentiableWithinAt

theorem saddleNthGammaPoleNumerator_at_pole (n : ℕ) :
    saddleNthGammaPoleNumerator n
        (-((2 * n : ℕ) : ℂ)) =
      (2 : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
  have hpole :
      (-((2 * n : ℕ) : ℂ)) ∈ saddlePoleStrip n :=
    saddlePole_mem_strip n
  have hanalytic :
      DifferentiableAt ℂ (saddleNthGammaPoleNumerator n)
        (-((2 * n : ℕ) : ℂ)) :=
    (saddleNthGammaPoleNumerator_differentiableOn n).differentiableAt
      ((isOpen_saddlePoleStrip n).mem_nhds hpole)
  have hcontinuous :
      Tendsto (saddleNthGammaPoleNumerator n)
        (𝓝[≠] (-((2 * n : ℕ) : ℂ)))
        (𝓝 (saddleNthGammaPoleNumerator n
          (-((2 * n : ℕ) : ℂ)))) :=
    hanalytic.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hstrip :
      ∀ᶠ z in (𝓝[≠] (-((2 * n : ℕ) : ℂ))),
        z ∈ saddlePoleStrip n :=
    nhdsWithin_le_nhds
      ((isOpen_saddlePoleStrip n).mem_nhds hpole)
  have heventual :
      (fun z : ℂ =>
        (z + ((2 * n : ℕ) : ℂ)) *
          Complex.Gamma (z / 2)) =ᶠ[𝓝[≠]
            (-((2 * n : ℕ) : ℂ))]
          saddleNthGammaPoleNumerator n := by
    filter_upwards [hstrip, self_mem_nhdsWithin]
      with z hz hne
    simp only [Set.mem_compl_iff,
      Set.mem_singleton_iff] at hne
    rw [saddleGamma_eq_nthPoleNumerator_div hz hne]
    have hcoordinate :
        z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
      intro hzero
      apply hne
      linear_combination hzero
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hcoordinate
  exact (tendsto_nhds_unique_of_eventuallyEq
    (saddleGamma_residue_neg_even n)
    hcontinuous heventual).symm

def plusSaddleNthPoleNumerator
    (ε ℓ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  saddleNthGammaPoleNumerator n z *
    plusSaddleRegularMellinFactor ε ℓ z

def minusSaddleNthPoleNumerator
    (ε ℓ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  saddleNthGammaPoleNumerator n z *
    minusSaddleRegularMellinFactor ε ℓ z

theorem plusSaddleNthPoleNumerator_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (plusSaddleNthPoleNumerator ε ℓ n)
      (saddlePoleStrip n) := by
  unfold plusSaddleNthPoleNumerator
  exact (saddleNthGammaPoleNumerator_differentiableOn n).mul
    (plusSaddleRegularMellinFactor_differentiable
      hε horder ℓ).differentiableOn

theorem minusSaddleNthPoleNumerator_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (minusSaddleNthPoleNumerator ε ℓ n)
      (saddlePoleStrip n) := by
  unfold minusSaddleNthPoleNumerator
  exact (saddleNthGammaPoleNumerator_differentiableOn n).mul
    (minusSaddleRegularMellinFactor_differentiable
      hε horder ℓ).differentiableOn

theorem plusSaddleMellinData_eq_nthPoleNumerator_div
    (ε ℓ : ℝ) {n : ℕ} {z : ℂ}
    (hstrip : z ∈ saddlePoleStrip n)
    (hpole : z ≠ (-((2 * n : ℕ) : ℂ))) :
    plusSaddleMellinData ε ℓ z =
      plusSaddleNthPoleNumerator ε ℓ n z /
        (z + ((2 * n : ℕ) : ℂ)) := by
  rw [plusSaddleMellinData_eq_gamma_mul_regular,
    saddleGamma_eq_nthPoleNumerator_div hstrip hpole]
  unfold plusSaddleNthPoleNumerator
  ring

theorem minusSaddleMellinData_eq_nthPoleNumerator_div
    (ε ℓ : ℝ) {n : ℕ} {z : ℂ}
    (hstrip : z ∈ saddlePoleStrip n)
    (hpole : z ≠ (-((2 * n : ℕ) : ℂ))) :
    minusSaddleMellinData ε ℓ z =
      minusSaddleNthPoleNumerator ε ℓ n z /
        (z + ((2 * n : ℕ) : ℂ)) := by
  rw [minusSaddleMellinData_eq_gamma_mul_regular,
    saddleGamma_eq_nthPoleNumerator_div hstrip hpole]
  unfold minusSaddleNthPoleNumerator
  ring

theorem plusSaddleNthPoleNumerator_at_pole
    (ε ℓ : ℝ) (n : ℕ) :
    plusSaddleNthPoleNumerator ε ℓ n
        (-((2 * n : ℕ) : ℂ)) =
      (2 : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
        plusSaddleRegularMellinFactor ε ℓ
          (-((2 * n : ℕ) : ℂ)) := by
  unfold plusSaddleNthPoleNumerator
  rw [saddleNthGammaPoleNumerator_at_pole]

theorem minusSaddleNthPoleNumerator_at_pole
    (ε ℓ : ℝ) (n : ℕ) :
    minusSaddleNthPoleNumerator ε ℓ n
        (-((2 * n : ℕ) : ℂ)) =
      (2 : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
        minusSaddleRegularMellinFactor ε ℓ
          (-((2 * n : ℕ) : ℂ)) := by
  unfold minusSaddleNthPoleNumerator
  rw [saddleNthGammaPoleNumerator_at_pole]

def plusSaddlePoleResidue (ε ℓ : ℝ) (n : ℕ) : ℂ :=
  (2 : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
    plusSaddleRegularMellinFactor ε ℓ
      (-((2 * n : ℕ) : ℂ))

def minusSaddlePoleResidue (ε ℓ : ℝ) (n : ℕ) : ℂ :=
  (2 : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
    minusSaddleRegularMellinFactor ε ℓ
      (-((2 * n : ℕ) : ℂ))

theorem plusSaddleNthPoleNumerator_poleResidue
    (ε ℓ : ℝ) (n : ℕ) :
    plusSaddleNthPoleNumerator ε ℓ n
        (-((2 * n : ℕ) : ℂ)) =
      plusSaddlePoleResidue ε ℓ n := by
  exact plusSaddleNthPoleNumerator_at_pole ε ℓ n

theorem minusSaddleNthPoleNumerator_poleResidue
    (ε ℓ : ℝ) (n : ℕ) :
    minusSaddleNthPoleNumerator ε ℓ n
        (-((2 * n : ℕ) : ℂ)) =
      minusSaddlePoleResidue ε ℓ n := by
  exact minusSaddleNthPoleNumerator_at_pole ε ℓ n

def plusSaddleNthPoleRegularPart
    (ε ℓ : ℝ) (n : ℕ) : ℂ → ℂ :=
  dslope (plusSaddleNthPoleNumerator ε ℓ n)
    (-((2 * n : ℕ) : ℂ))

def minusSaddleNthPoleRegularPart
    (ε ℓ : ℝ) (n : ℕ) : ℂ → ℂ :=
  dslope (minusSaddleNthPoleNumerator ε ℓ n)
    (-((2 * n : ℕ) : ℂ))

theorem plusSaddleNthPoleRegularPart_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (plusSaddleNthPoleRegularPart ε ℓ n)
      (saddlePoleStrip n) := by
  unfold plusSaddleNthPoleRegularPart
  exact (Complex.differentiableOn_dslope
    ((isOpen_saddlePoleStrip n).mem_nhds
      (saddlePole_mem_strip n))).mpr
        (plusSaddleNthPoleNumerator_differentiableOn
          hε horder ℓ n)

theorem minusSaddleNthPoleRegularPart_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (minusSaddleNthPoleRegularPart ε ℓ n)
      (saddlePoleStrip n) := by
  unfold minusSaddleNthPoleRegularPart
  exact (Complex.differentiableOn_dslope
    ((isOpen_saddlePoleStrip n).mem_nhds
      (saddlePole_mem_strip n))).mpr
        (minusSaddleNthPoleNumerator_differentiableOn
          hε horder ℓ n)

theorem plusSaddleMellinData_nthPole_decomposition
    (ε ℓ : ℝ) {n : ℕ} {z : ℂ}
    (hstrip : z ∈ saddlePoleStrip n)
    (hpole : z ≠ (-((2 * n : ℕ) : ℂ))) :
    plusSaddleMellinData ε ℓ z =
      plusSaddlePoleResidue ε ℓ n /
          (z + ((2 * n : ℕ) : ℂ)) +
        plusSaddleNthPoleRegularPart ε ℓ n z := by
  have hslope :
      (z + ((2 * n : ℕ) : ℂ)) *
          plusSaddleNthPoleRegularPart ε ℓ n z =
        plusSaddleNthPoleNumerator ε ℓ n z -
          plusSaddlePoleResidue ε ℓ n := by
    have hbase := sub_smul_dslope
      (plusSaddleNthPoleNumerator ε ℓ n)
        (-((2 * n : ℕ) : ℂ)) z
    rw [plusSaddleNthPoleNumerator_poleResidue
      ε ℓ n] at hbase
    simpa only [plusSaddleNthPoleRegularPart,
      sub_neg_eq_add, smul_eq_mul] using! hbase
  have hnumerator :
      plusSaddleNthPoleNumerator ε ℓ n z =
        plusSaddlePoleResidue ε ℓ n +
          (z + ((2 * n : ℕ) : ℂ)) *
            plusSaddleNthPoleRegularPart ε ℓ n z := by
    rw [hslope]
    ring
  rw [plusSaddleMellinData_eq_nthPoleNumerator_div
    ε ℓ hstrip hpole, hnumerator]
  have hcoordinate :
      z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
    intro hzero
    apply hpole
    linear_combination hzero
  field_simp [hcoordinate]

theorem minusSaddleMellinData_nthPole_decomposition
    (ε ℓ : ℝ) {n : ℕ} {z : ℂ}
    (hstrip : z ∈ saddlePoleStrip n)
    (hpole : z ≠ (-((2 * n : ℕ) : ℂ))) :
    minusSaddleMellinData ε ℓ z =
      minusSaddlePoleResidue ε ℓ n /
          (z + ((2 * n : ℕ) : ℂ)) +
        minusSaddleNthPoleRegularPart ε ℓ n z := by
  have hslope :
      (z + ((2 * n : ℕ) : ℂ)) *
          minusSaddleNthPoleRegularPart ε ℓ n z =
        minusSaddleNthPoleNumerator ε ℓ n z -
          minusSaddlePoleResidue ε ℓ n := by
    have hbase := sub_smul_dslope
      (minusSaddleNthPoleNumerator ε ℓ n)
        (-((2 * n : ℕ) : ℂ)) z
    rw [minusSaddleNthPoleNumerator_poleResidue
      ε ℓ n] at hbase
    simpa only [minusSaddleNthPoleRegularPart,
      sub_neg_eq_add, smul_eq_mul] using! hbase
  have hnumerator :
      minusSaddleNthPoleNumerator ε ℓ n z =
        minusSaddlePoleResidue ε ℓ n +
          (z + ((2 * n : ℕ) : ℂ)) *
            minusSaddleNthPoleRegularPart ε ℓ n z := by
    rw [hslope]
    ring
  rw [minusSaddleMellinData_eq_nthPoleNumerator_div
    ε ℓ hstrip hpole, hnumerator]
  have hcoordinate :
      z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
    intro hzero
    apply hpole
    linear_combination hzero
  field_simp [hcoordinate]

def saddleFinitePoleHalfPlane (N : ℕ) : Set ℂ :=
  {z : ℂ | -(2 * ((N : ℝ) + 1)) < z.re}

theorem saddlePole_mem_finiteHalfPlane_iff
    (N n : ℕ) :
    (-((2 * n : ℕ) : ℂ)) ∈
        saddleFinitePoleHalfPlane N ↔ n ≤ N := by
  change
    -(2 * ((N : ℝ) + 1)) <
      (-((2 * n : ℕ) : ℂ)).re ↔ n ≤ N
  norm_num [Nat.cast_mul, Complex.mul_re]
  constructor
  · intro hreal
    have hstrict : (n : ℝ) < (N : ℝ) + 1 := by
      linarith
    have hn : n < N + 1 := by
      exact_mod_cast hstrict
    omega
  · intro hn
    have hreal : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hn
    linarith

theorem saddleMellinGamma_differentiableAt_of_not_pole
    {z : ℂ}
    (hz : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    DifferentiableAt ℂ
      (fun w : ℂ => Complex.Gamma (w / 2)) z := by
  have hhalf : ∀ n : ℕ, z / 2 ≠ -(n : ℂ) := by
    intro n hzero
    apply hz n
    push_cast at hzero ⊢
    linear_combination 2 * hzero
  exact (Complex.differentiableAt_Gamma (z / 2)
    hhalf).comp z (by fun_prop)

theorem plusSaddleMellinData_differentiableAt_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) {z : ℂ}
    (hz : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    DifferentiableAt ℂ (plusSaddleMellinData ε ℓ) z := by
  rw [show plusSaddleMellinData ε ℓ =
      (fun w : ℂ => Complex.Gamma (w / 2) *
        plusSaddleRegularMellinFactor ε ℓ w) by
    funext w
    exact plusSaddleMellinData_eq_gamma_mul_regular ε ℓ w]
  exact (saddleMellinGamma_differentiableAt_of_not_pole hz).mul
    (plusSaddleRegularMellinFactor_differentiable
      hε horder ℓ z)

theorem minusSaddleMellinData_differentiableAt_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) {z : ℂ}
    (hz : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    DifferentiableAt ℂ (minusSaddleMellinData ε ℓ) z := by
  rw [show minusSaddleMellinData ε ℓ =
      (fun w : ℂ => Complex.Gamma (w / 2) *
        minusSaddleRegularMellinFactor ε ℓ w) by
    funext w
    exact minusSaddleMellinData_eq_gamma_mul_regular ε ℓ w]
  exact (saddleMellinGamma_differentiableAt_of_not_pole hz).mul
    (minusSaddleRegularMellinFactor_differentiable
      hε horder ℓ z)

def plusSaddleFinitePoleSubtraction
    (ε ℓ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  plusSaddleMellinData ε ℓ z -
    ∑ n ∈ Finset.range (N + 1),
      plusSaddlePoleResidue ε ℓ n /
        (z + ((2 * n : ℕ) : ℂ))

def minusSaddleFinitePoleSubtraction
    (ε ℓ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  minusSaddleMellinData ε ℓ z -
    ∑ n ∈ Finset.range (N + 1),
      minusSaddlePoleResidue ε ℓ n /
        (z + ((2 * n : ℕ) : ℂ))

theorem plusSaddleFinitePoleSubtraction_meromorphic
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    Meromorphic (plusSaddleFinitePoleSubtraction ε ℓ N) := by
  have hsum : Meromorphic
      (fun z : ℂ =>
        ∑ n ∈ Finset.range (N + 1),
          plusSaddlePoleResidue ε ℓ n /
            (z + ((2 * n : ℕ) : ℂ))) := by
    intro z
    exact MeromorphicAt.fun_sum
      (fun n _ => by fun_prop)
  exact (plusSaddleMellinData_meromorphic
    hε horder ℓ).sub hsum

theorem minusSaddleFinitePoleSubtraction_meromorphic
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    Meromorphic (minusSaddleFinitePoleSubtraction ε ℓ N) := by
  have hsum : Meromorphic
      (fun z : ℂ =>
        ∑ n ∈ Finset.range (N + 1),
          minusSaddlePoleResidue ε ℓ n /
            (z + ((2 * n : ℕ) : ℂ))) := by
    intro z
    exact MeromorphicAt.fun_sum
      (fun n _ => by fun_prop)
  exact (minusSaddleMellinData_meromorphic
    hε horder ℓ).sub hsum

def plusSaddleFinitePoleRegularPart
    (ε ℓ : ℝ) (N : ℕ) : ℂ → ℂ :=
  toMeromorphicNFOn
    (plusSaddleFinitePoleSubtraction ε ℓ N)
      (saddleFinitePoleHalfPlane N)

def minusSaddleFinitePoleRegularPart
    (ε ℓ : ℝ) (N : ℕ) : ℂ → ℂ :=
  toMeromorphicNFOn
    (minusSaddleFinitePoleSubtraction ε ℓ N)
      (saddleFinitePoleHalfPlane N)

theorem plusSaddleFinitePoleRegularPart_meromorphicNFOn
    (ε ℓ : ℝ) (N : ℕ) :
    MeromorphicNFOn
      (plusSaddleFinitePoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) := by
  unfold plusSaddleFinitePoleRegularPart
  exact meromorphicNFOn_toMeromorphicNFOn _ _

theorem minusSaddleFinitePoleRegularPart_meromorphicNFOn
    (ε ℓ : ℝ) (N : ℕ) :
    MeromorphicNFOn
      (minusSaddleFinitePoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) := by
  unfold minusSaddleFinitePoleRegularPart
  exact meromorphicNFOn_toMeromorphicNFOn _ _

theorem plusSaddleFinitePoleRegularPart_eq_on_punctured
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N) :
    plusSaddleFinitePoleRegularPart ε ℓ N =ᶠ[𝓝[≠] z]
      plusSaddleFinitePoleSubtraction ε ℓ N := by
  unfold plusSaddleFinitePoleRegularPart
  exact (plusSaddleFinitePoleSubtraction_meromorphic
    hε horder ℓ N).meromorphicOn
      |>.toMeromorphicNFOn_eq_self_on_nhdsNE hz

theorem minusSaddleFinitePoleRegularPart_eq_on_punctured
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N) :
    minusSaddleFinitePoleRegularPart ε ℓ N =ᶠ[𝓝[≠] z]
      minusSaddleFinitePoleSubtraction ε ℓ N := by
  unfold minusSaddleFinitePoleRegularPart
  exact (minusSaddleFinitePoleSubtraction_meromorphic
    hε horder ℓ N).meromorphicOn
      |>.toMeromorphicNFOn_eq_self_on_nhdsNE hz

theorem saddlePoleCoordinate_ne_zero_at_other
    {m n : ℕ} (hmn : m ≠ n) :
    -((2 * n : ℕ) : ℂ) +
      ((2 * m : ℕ) : ℂ) ≠ 0 := by
  intro hzero
  apply hmn
  have hreal := congrArg Complex.re hzero
  norm_num [Nat.cast_mul, Complex.mul_re] at hreal
  have heq : (m : ℝ) = (n : ℝ) := by
    linarith
  exact_mod_cast heq

def plusSaddleFinitePoleRemaining
    (ε ℓ : ℝ) (N n : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ (Finset.range (N + 1)).erase n,
    plusSaddlePoleResidue ε ℓ m /
      (z + ((2 * m : ℕ) : ℂ))

def minusSaddleFinitePoleRemaining
    (ε ℓ : ℝ) (N n : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ (Finset.range (N + 1)).erase n,
    minusSaddlePoleResidue ε ℓ m /
      (z + ((2 * m : ℕ) : ℂ))

theorem plusSaddleFinitePoleRemaining_differentiableAt_pole
    (ε ℓ : ℝ) (N n : ℕ) :
    DifferentiableAt ℂ
      (plusSaddleFinitePoleRemaining ε ℓ N n)
      (-((2 * n : ℕ) : ℂ)) := by
  unfold plusSaddleFinitePoleRemaining
  apply DifferentiableAt.fun_sum
  intro m hm
  have hdistinct : m ≠ n :=
    (Finset.mem_erase.mp hm).1
  have hcoordinate :=
    saddlePoleCoordinate_ne_zero_at_other hdistinct
  have hconstant :
      DifferentiableAt ℂ
        (fun _ : ℂ => plusSaddlePoleResidue ε ℓ m)
          (-((2 * n : ℕ) : ℂ)) := by
    fun_prop
  have hdenominator :
      DifferentiableAt ℂ
        (fun z : ℂ => z + ((2 * m : ℕ) : ℂ))
          (-((2 * n : ℕ) : ℂ)) := by
    fun_prop
  exact hconstant.div hdenominator hcoordinate

theorem minusSaddleFinitePoleRemaining_differentiableAt_pole
    (ε ℓ : ℝ) (N n : ℕ) :
    DifferentiableAt ℂ
      (minusSaddleFinitePoleRemaining ε ℓ N n)
      (-((2 * n : ℕ) : ℂ)) := by
  unfold minusSaddleFinitePoleRemaining
  apply DifferentiableAt.fun_sum
  intro m hm
  have hdistinct : m ≠ n :=
    (Finset.mem_erase.mp hm).1
  have hcoordinate :=
    saddlePoleCoordinate_ne_zero_at_other hdistinct
  have hconstant :
      DifferentiableAt ℂ
        (fun _ : ℂ => minusSaddlePoleResidue ε ℓ m)
          (-((2 * n : ℕ) : ℂ)) := by
    fun_prop
  have hdenominator :
      DifferentiableAt ℂ
        (fun z : ℂ => z + ((2 * m : ℕ) : ℂ))
          (-((2 * n : ℕ) : ℂ)) := by
    fun_prop
  exact hconstant.div hdenominator hcoordinate

theorem plusSaddleFinitePoleSubtraction_differentiableAt_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    DifferentiableAt ℂ
      (plusSaddleFinitePoleSubtraction ε ℓ N) z := by
  unfold plusSaddleFinitePoleSubtraction
  apply (plusSaddleMellinData_differentiableAt_of_not_pole
    hε horder ℓ hz).sub
  apply DifferentiableAt.fun_sum
  intro n _
  have hcoordinate :
      z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
    intro hzero
    apply hz n
    linear_combination hzero
  have hconstant :
      DifferentiableAt ℂ
        (fun _ : ℂ => plusSaddlePoleResidue ε ℓ n) z := by
    fun_prop
  have hdenominator :
      DifferentiableAt ℂ
        (fun w : ℂ => w + ((2 * n : ℕ) : ℂ)) z := by
    fun_prop
  exact hconstant.div hdenominator hcoordinate

theorem minusSaddleFinitePoleSubtraction_differentiableAt_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    DifferentiableAt ℂ
      (minusSaddleFinitePoleSubtraction ε ℓ N) z := by
  unfold minusSaddleFinitePoleSubtraction
  apply (minusSaddleMellinData_differentiableAt_of_not_pole
    hε horder ℓ hz).sub
  apply DifferentiableAt.fun_sum
  intro n _
  have hcoordinate :
      z + ((2 * n : ℕ) : ℂ) ≠ 0 := by
    intro hzero
    apply hz n
    linear_combination hzero
  have hconstant :
      DifferentiableAt ℂ
        (fun _ : ℂ => minusSaddlePoleResidue ε ℓ n) z := by
    fun_prop
  have hdenominator :
      DifferentiableAt ℂ
        (fun w : ℂ => w + ((2 * n : ℕ) : ℂ)) z := by
    fun_prop
  exact hconstant.div hdenominator hcoordinate

theorem plusSaddleFinitePoleSubtraction_eventually_eq_poleRegular
    (ε ℓ : ℝ) (N n : ℕ) (hn : n ≤ N) :
    plusSaddleFinitePoleSubtraction ε ℓ N =ᶠ[𝓝[≠]
      (-((2 * n : ℕ) : ℂ))]
        (fun z : ℂ =>
          plusSaddleNthPoleRegularPart ε ℓ n z -
            plusSaddleFinitePoleRemaining ε ℓ N n z) := by
  have hmem : n ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (by omega)
  have hstrip :
      ∀ᶠ z in (𝓝[≠] (-((2 * n : ℕ) : ℂ))),
        z ∈ saddlePoleStrip n :=
    nhdsWithin_le_nhds
      ((isOpen_saddlePoleStrip n).mem_nhds
        (saddlePole_mem_strip n))
  filter_upwards [hstrip, self_mem_nhdsWithin]
    with z hz hne
  simp only [Set.mem_compl_iff,
    Set.mem_singleton_iff] at hne
  have hsum :
      (∑ m ∈ (Finset.range (N + 1)).erase n,
        plusSaddlePoleResidue ε ℓ m /
          (z + ((2 * m : ℕ) : ℂ))) +
        plusSaddlePoleResidue ε ℓ n /
          (z + ((2 * n : ℕ) : ℂ)) =
      ∑ m ∈ Finset.range (N + 1),
        plusSaddlePoleResidue ε ℓ m /
          (z + ((2 * m : ℕ) : ℂ)) :=
    (Finset.range (N + 1)).sum_erase_add
      (fun m : ℕ =>
        plusSaddlePoleResidue ε ℓ m /
          (z + ((2 * m : ℕ) : ℂ))) hmem
  unfold plusSaddleFinitePoleSubtraction
    plusSaddleFinitePoleRemaining
  rw [plusSaddleMellinData_nthPole_decomposition
    ε ℓ hz hne, ← hsum]
  ring

theorem minusSaddleFinitePoleSubtraction_eventually_eq_poleRegular
    (ε ℓ : ℝ) (N n : ℕ) (hn : n ≤ N) :
    minusSaddleFinitePoleSubtraction ε ℓ N =ᶠ[𝓝[≠]
      (-((2 * n : ℕ) : ℂ))]
        (fun z : ℂ =>
          minusSaddleNthPoleRegularPart ε ℓ n z -
            minusSaddleFinitePoleRemaining ε ℓ N n z) := by
  have hmem : n ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (by omega)
  have hstrip :
      ∀ᶠ z in (𝓝[≠] (-((2 * n : ℕ) : ℂ))),
        z ∈ saddlePoleStrip n :=
    nhdsWithin_le_nhds
      ((isOpen_saddlePoleStrip n).mem_nhds
        (saddlePole_mem_strip n))
  filter_upwards [hstrip, self_mem_nhdsWithin]
    with z hz hne
  simp only [Set.mem_compl_iff,
    Set.mem_singleton_iff] at hne
  have hsum :
      (∑ m ∈ (Finset.range (N + 1)).erase n,
        minusSaddlePoleResidue ε ℓ m /
          (z + ((2 * m : ℕ) : ℂ))) +
        minusSaddlePoleResidue ε ℓ n /
          (z + ((2 * n : ℕ) : ℂ)) =
      ∑ m ∈ Finset.range (N + 1),
        minusSaddlePoleResidue ε ℓ m /
          (z + ((2 * m : ℕ) : ℂ)) :=
    (Finset.range (N + 1)).sum_erase_add
      (fun m : ℕ =>
        minusSaddlePoleResidue ε ℓ m /
          (z + ((2 * m : ℕ) : ℂ))) hmem
  unfold minusSaddleFinitePoleSubtraction
    minusSaddleFinitePoleRemaining
  rw [minusSaddleMellinData_nthPole_decomposition
    ε ℓ hz hne, ← hsum]
  ring

theorem plusSaddleFinitePoleSubtraction_tendsto_at_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N n : ℕ) (hn : n ≤ N) :
    Tendsto (plusSaddleFinitePoleSubtraction ε ℓ N)
      (𝓝[≠] (-((2 * n : ℕ) : ℂ)))
      (𝓝 (plusSaddleNthPoleRegularPart ε ℓ n
          (-((2 * n : ℕ) : ℂ)) -
        plusSaddleFinitePoleRemaining ε ℓ N n
          (-((2 * n : ℕ) : ℂ)))) := by
  have hregular :
      DifferentiableAt ℂ
        (plusSaddleNthPoleRegularPart ε ℓ n)
          (-((2 * n : ℕ) : ℂ)) :=
    (plusSaddleNthPoleRegularPart_differentiableOn
      hε horder ℓ n).differentiableAt
        ((isOpen_saddlePoleStrip n).mem_nhds
          (saddlePole_mem_strip n))
  have hremaining :=
    plusSaddleFinitePoleRemaining_differentiableAt_pole
      ε ℓ N n
  have hlimit :
      Tendsto
        (fun z : ℂ =>
          plusSaddleNthPoleRegularPart ε ℓ n z -
            plusSaddleFinitePoleRemaining ε ℓ N n z)
        (𝓝[≠] (-((2 * n : ℕ) : ℂ)))
        (𝓝 (plusSaddleNthPoleRegularPart ε ℓ n
            (-((2 * n : ℕ) : ℂ)) -
          plusSaddleFinitePoleRemaining ε ℓ N n
            (-((2 * n : ℕ) : ℂ)))) :=
    (hregular.sub hremaining).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact hlimit.congr'
    (plusSaddleFinitePoleSubtraction_eventually_eq_poleRegular
      ε ℓ N n hn).symm

theorem minusSaddleFinitePoleSubtraction_tendsto_at_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N n : ℕ) (hn : n ≤ N) :
    Tendsto (minusSaddleFinitePoleSubtraction ε ℓ N)
      (𝓝[≠] (-((2 * n : ℕ) : ℂ)))
      (𝓝 (minusSaddleNthPoleRegularPart ε ℓ n
          (-((2 * n : ℕ) : ℂ)) -
        minusSaddleFinitePoleRemaining ε ℓ N n
          (-((2 * n : ℕ) : ℂ)))) := by
  have hregular :
      DifferentiableAt ℂ
        (minusSaddleNthPoleRegularPart ε ℓ n)
          (-((2 * n : ℕ) : ℂ)) :=
    (minusSaddleNthPoleRegularPart_differentiableOn
      hε horder ℓ n).differentiableAt
        ((isOpen_saddlePoleStrip n).mem_nhds
          (saddlePole_mem_strip n))
  have hremaining :=
    minusSaddleFinitePoleRemaining_differentiableAt_pole
      ε ℓ N n
  have hlimit :
      Tendsto
        (fun z : ℂ =>
          minusSaddleNthPoleRegularPart ε ℓ n z -
            minusSaddleFinitePoleRemaining ε ℓ N n z)
        (𝓝[≠] (-((2 * n : ℕ) : ℂ)))
        (𝓝 (minusSaddleNthPoleRegularPart ε ℓ n
            (-((2 * n : ℕ) : ℂ)) -
          minusSaddleFinitePoleRemaining ε ℓ N n
            (-((2 * n : ℕ) : ℂ)))) :=
    (hregular.sub hremaining).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact hlimit.congr'
    (minusSaddleFinitePoleSubtraction_eventually_eq_poleRegular
      ε ℓ N n hn).symm

theorem plusSaddleFinitePoleSubtraction_tendsto_of_mem
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N) :
    ∃ c : ℂ,
      Tendsto (plusSaddleFinitePoleSubtraction ε ℓ N)
        (𝓝[≠] z) (𝓝 c) := by
  by_cases hpole :
      ∃ n : ℕ, z = (-((2 * n : ℕ) : ℂ))
  · obtain ⟨n, hn⟩ := hpole
    subst z
    have hindex : n ≤ N :=
      (saddlePole_mem_finiteHalfPlane_iff N n).mp hz
    exact ⟨plusSaddleNthPoleRegularPart ε ℓ n
        (-((2 * n : ℕ) : ℂ)) -
      plusSaddleFinitePoleRemaining ε ℓ N n
        (-((2 * n : ℕ) : ℂ)),
      plusSaddleFinitePoleSubtraction_tendsto_at_pole
        hε horder ℓ N n hindex⟩
  · have hnot : ∀ n : ℕ,
        z ≠ (-((2 * n : ℕ) : ℂ)) := by
      intro n hn
      exact hpole ⟨n, hn⟩
    refine ⟨plusSaddleFinitePoleSubtraction ε ℓ N z,
      ?_⟩
    exact (plusSaddleFinitePoleSubtraction_differentiableAt_of_not_pole
      hε horder ℓ N hnot).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds

theorem minusSaddleFinitePoleSubtraction_tendsto_of_mem
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N) :
    ∃ c : ℂ,
      Tendsto (minusSaddleFinitePoleSubtraction ε ℓ N)
        (𝓝[≠] z) (𝓝 c) := by
  by_cases hpole :
      ∃ n : ℕ, z = (-((2 * n : ℕ) : ℂ))
  · obtain ⟨n, hn⟩ := hpole
    subst z
    have hindex : n ≤ N :=
      (saddlePole_mem_finiteHalfPlane_iff N n).mp hz
    exact ⟨minusSaddleNthPoleRegularPart ε ℓ n
        (-((2 * n : ℕ) : ℂ)) -
      minusSaddleFinitePoleRemaining ε ℓ N n
        (-((2 * n : ℕ) : ℂ)),
      minusSaddleFinitePoleSubtraction_tendsto_at_pole
        hε horder ℓ N n hindex⟩
  · have hnot : ∀ n : ℕ,
        z ≠ (-((2 * n : ℕ) : ℂ)) := by
      intro n hn
      exact hpole ⟨n, hn⟩
    refine ⟨minusSaddleFinitePoleSubtraction ε ℓ N z,
      ?_⟩
    exact (minusSaddleFinitePoleSubtraction_differentiableAt_of_not_pole
      hε horder ℓ N hnot).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds

theorem plusSaddleFinitePoleRegularPart_analyticOnNhd
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    AnalyticOnNhd ℂ
      (plusSaddleFinitePoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) := by
  intro z hz
  have hnormal :=
    plusSaddleFinitePoleRegularPart_meromorphicNFOn
      ε ℓ N hz
  obtain ⟨c, hlimit⟩ :=
    plusSaddleFinitePoleSubtraction_tendsto_of_mem
      hε horder ℓ N hz
  have hregular :
      Tendsto (plusSaddleFinitePoleRegularPart ε ℓ N)
        (𝓝[≠] z) (𝓝 c) :=
    hlimit.congr'
      (plusSaddleFinitePoleRegularPart_eq_on_punctured
        hε horder ℓ N hz).symm
  exact hnormal.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg
      hnormal.meromorphicAt).mp ⟨c, hregular⟩)

theorem minusSaddleFinitePoleRegularPart_analyticOnNhd
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    AnalyticOnNhd ℂ
      (minusSaddleFinitePoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) := by
  intro z hz
  have hnormal :=
    minusSaddleFinitePoleRegularPart_meromorphicNFOn
      ε ℓ N hz
  obtain ⟨c, hlimit⟩ :=
    minusSaddleFinitePoleSubtraction_tendsto_of_mem
      hε horder ℓ N hz
  have hregular :
      Tendsto (minusSaddleFinitePoleRegularPart ε ℓ N)
        (𝓝[≠] z) (𝓝 c) :=
    hlimit.congr'
      (minusSaddleFinitePoleRegularPart_eq_on_punctured
        hε horder ℓ N hz).symm
  exact hnormal.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg
      hnormal.meromorphicAt).mp ⟨c, hregular⟩)

theorem plusSaddleFinitePoleRegularPart_eq_subtraction_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N)
    (hpole : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    plusSaddleFinitePoleRegularPart ε ℓ N z =
      plusSaddleFinitePoleSubtraction ε ℓ N z := by
  have hregular :=
    (plusSaddleFinitePoleRegularPart_analyticOnNhd
      hε horder ℓ N z hz).continuousAt
  have hsubtraction :=
    (plusSaddleFinitePoleSubtraction_differentiableAt_of_not_pole
      hε horder ℓ N hpole).continuousAt
  have hpunctured :=
    plusSaddleFinitePoleRegularPart_eq_on_punctured
      hε horder ℓ N hz
  exact ((hregular.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hsubtraction).mp hpunctured).eq_of_nhds

theorem minusSaddleFinitePoleRegularPart_eq_subtraction_of_not_pole
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) {z : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N)
    (hpole : ∀ n : ℕ,
      z ≠ (-((2 * n : ℕ) : ℂ))) :
    minusSaddleFinitePoleRegularPart ε ℓ N z =
      minusSaddleFinitePoleSubtraction ε ℓ N z := by
  have hregular :=
    (minusSaddleFinitePoleRegularPart_analyticOnNhd
      hε horder ℓ N z hz).continuousAt
  have hsubtraction :=
    (minusSaddleFinitePoleSubtraction_differentiableAt_of_not_pole
      hε horder ℓ N hpole).continuousAt
  have hpunctured :=
    minusSaddleFinitePoleRegularPart_eq_on_punctured
      hε horder ℓ N hz
  exact ((hregular.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hsubtraction).mp hpunctured).eq_of_nhds

theorem plusSaddleFinitePoleRegularPart_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    DifferentiableOn ℂ
      (plusSaddleFinitePoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) :=
  (plusSaddleFinitePoleRegularPart_analyticOnNhd
    hε horder ℓ N).differentiableOn

theorem minusSaddleFinitePoleRegularPart_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    DifferentiableOn ℂ
      (minusSaddleFinitePoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) :=
  (minusSaddleFinitePoleRegularPart_analyticOnNhd
    hε horder ℓ N).differentiableOn

theorem saddleFinitePoleHalfPlane_reProdIm_subset
    {N : ℕ} {z w : ℂ}
    (hz : z ∈ saddleFinitePoleHalfPlane N)
    (hw : w ∈ saddleFinitePoleHalfPlane N) :
    ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆
      saddleFinitePoleHalfPlane N := by
  intro u hu
  have hre : u.re ∈ [[z.re, w.re]] :=
    (Complex.mem_reProdIm.mp hu).1
  change -(2 * ((N : ℝ) + 1)) < z.re at hz
  change -(2 * ((N : ℝ) + 1)) < w.re at hw
  change -(2 * ((N : ℝ) + 1)) < u.re
  rcases Set.mem_uIcc.mp hre with hleft | hright
  · exact hz.trans_le hleft.1
  · exact hw.trans_le hright.1

def saddleMellinInversePower (r : ℝ) (z : ℂ) : ℂ :=
  (r : ℂ) ^ (-z)

theorem saddleMellinInversePower_differentiable
    {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (saddleMellinInversePower r) := by
  have hnonzero : (r : ℂ) ≠ 0 := by
    exact_mod_cast hr.ne'
  have hform :
      (fun z : ℂ => (r : ℂ) ^ (-z)) =
        (fun z : ℂ =>
          Complex.exp
            (Complex.log (r : ℂ) * (-z))) := by
    funext z
    exact Complex.cpow_def_of_ne_zero hnonzero (-z)
  change Differentiable ℂ
    (fun z : ℂ => (r : ℂ) ^ (-z))
  rw [hform]
  fun_prop

def saddleGaussianPoleSlope (z : ℂ) : ℂ :=
  dslope (fun w : ℂ => Complex.exp (w ^ 2)) 0 z

theorem saddleGaussianPoleSlope_differentiable :
    Differentiable ℂ saddleGaussianPoleSlope := by
  have hgaussian :
      Differentiable ℂ
        (fun w : ℂ => Complex.exp (w ^ 2)) := by
    fun_prop
  unfold saddleGaussianPoleSlope
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope
      (s := Set.univ) (c := (0 : ℂ))
      (show Set.univ ∈ 𝓝 (0 : ℂ) from univ_mem)).mpr
        hgaussian.differentiableOn)

theorem saddleGaussianPoleSlope_mul (z : ℂ) :
    z * saddleGaussianPoleSlope z =
      Complex.exp (z ^ 2) - 1 := by
  have h := sub_smul_dslope
    (fun w : ℂ => Complex.exp (w ^ 2)) 0 z
  simpa [saddleGaussianPoleSlope, smul_eq_mul] using! h

theorem saddleGaussianPoleSlope_eq_of_ne
    {z : ℂ} (hz : z ≠ 0) :
    saddleGaussianPoleSlope z =
      (Complex.exp (z ^ 2) - 1) / z := by
  apply (eq_div_iff hz).2
  simpa [mul_comm] using! saddleGaussianPoleSlope_mul z

def saddleGaussianPoleRepresentative
    (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((z + ((2 * n : ℕ) : ℂ)) ^ 2) /
    (z + ((2 * n : ℕ) : ℂ))

def plusSaddleFiniteRapidPoleSubtraction
    (ε ℓ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  plusSaddleMellinData ε ℓ z -
    ∑ n ∈ Finset.range (N + 1),
      plusSaddlePoleResidue ε ℓ n *
        saddleGaussianPoleRepresentative n z

def minusSaddleFiniteRapidPoleSubtraction
    (ε ℓ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  minusSaddleMellinData ε ℓ z -
    ∑ n ∈ Finset.range (N + 1),
      minusSaddlePoleResidue ε ℓ n *
        saddleGaussianPoleRepresentative n z

def plusSaddleFiniteRapidPoleRegularPart
    (ε ℓ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  plusSaddleFinitePoleRegularPart ε ℓ N z -
    ∑ n ∈ Finset.range (N + 1),
      plusSaddlePoleResidue ε ℓ n *
        saddleGaussianPoleSlope
          (z + ((2 * n : ℕ) : ℂ))

def minusSaddleFiniteRapidPoleRegularPart
    (ε ℓ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  minusSaddleFinitePoleRegularPart ε ℓ N z -
    ∑ n ∈ Finset.range (N + 1),
      minusSaddlePoleResidue ε ℓ n *
        saddleGaussianPoleSlope
          (z + ((2 * n : ℕ) : ℂ))

theorem plusSaddleFiniteRapidPoleRegularPart_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    DifferentiableOn ℂ
      (plusSaddleFiniteRapidPoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) := by
  unfold plusSaddleFiniteRapidPoleRegularPart
  apply (plusSaddleFinitePoleRegularPart_differentiableOn
    hε horder ℓ N).sub
  apply DifferentiableOn.fun_sum
  intro n _
  have hconstant : DifferentiableOn ℂ
      (fun _ : ℂ => plusSaddlePoleResidue ε ℓ n)
      (saddleFinitePoleHalfPlane N) := by
    fun_prop
  have hslope : Differentiable ℂ
      (fun z : ℂ => saddleGaussianPoleSlope
        (z + ((2 * n : ℕ) : ℂ))) :=
    saddleGaussianPoleSlope_differentiable.comp (by fun_prop)
  exact hconstant.mul hslope.differentiableOn

theorem minusSaddleFiniteRapidPoleRegularPart_differentiableOn
    {ε : ℝ} (hε : 0 < ε)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (ℓ : ℝ) (N : ℕ) :
    DifferentiableOn ℂ
      (minusSaddleFiniteRapidPoleRegularPart ε ℓ N)
      (saddleFinitePoleHalfPlane N) := by
  unfold minusSaddleFiniteRapidPoleRegularPart
  apply (minusSaddleFinitePoleRegularPart_differentiableOn
    hε horder ℓ N).sub
  apply DifferentiableOn.fun_sum
  intro n _
  have hconstant : DifferentiableOn ℂ
      (fun _ : ℂ => minusSaddlePoleResidue ε ℓ n)
      (saddleFinitePoleHalfPlane N) := by
    fun_prop
  have hslope : Differentiable ℂ
      (fun z : ℂ => saddleGaussianPoleSlope
        (z + ((2 * n : ℕ) : ℂ))) :=
    saddleGaussianPoleSlope_differentiable.comp (by fun_prop)
  exact hconstant.mul hslope.differentiableOn

#print axioms minusSaddleFiniteRapidPoleRegularPart_differentiableOn

end

end CohnElkies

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
import OpenCE02B2

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

def stripAngle (σ : ℝ) : ℝ :=
  Real.pi * (1 + σ) / 2

def stripPoissonKernel (σ T : ℝ) : ℝ :=
  Real.sin (stripAngle σ) /
    (4 * (Real.cosh (Real.pi * T / 2) - Real.cos (stripAngle σ)))

def stripBottomMass (σ : ℝ) : ℝ :=
  (1 - σ) / 2

theorem stripAngle_mem_Ioo {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) :
    0 < stripAngle σ ∧ stripAngle σ < Real.pi := by
  unfold stripAngle
  constructor
  · exact div_pos (mul_pos Real.pi_pos (by linarith)) (by norm_num)
  · calc
      Real.pi * (1 + σ) / 2 < Real.pi * 2 / 2 := by
        gcongr
        linarith
      _ = Real.pi := by ring

theorem stripBottomMass_pos {σ : ℝ} (hσ : σ < 1) :
    0 < stripBottomMass σ := by
  unfold stripBottomMass
  linarith

theorem stripBottomMass_lt_one {σ : ℝ} (hσ : -1 < σ) :
    stripBottomMass σ < 1 := by
  unfold stripBottomMass
  linarith

theorem stripPoissonKernel_pos {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) (T : ℝ) :
    0 < stripPoissonKernel σ T := by
  obtain ⟨hangle, hangle'⟩ := stripAngle_mem_Ioo hbelow habove
  have hsin : 0 < Real.sin (stripAngle σ) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hcos : Real.cos (stripAngle σ) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := 0) (y := stripAngle σ) (by norm_num) hangle'.le hangle
    simpa using! h
  have hden : 0 < Real.cosh (Real.pi * T / 2) -
      Real.cos (stripAngle σ) := by
    linarith [Real.one_le_cosh (Real.pi * T / 2)]
  exact div_pos hsin (mul_pos (by norm_num) hden)

end

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

def stripPoissonPrimitive (σ T : ℝ) : ℝ :=
  Real.arctan
      ((Real.exp (Real.pi * T / 2) - Real.cos (stripAngle σ)) /
        Real.sin (stripAngle σ)) / Real.pi

theorem stripPoissonKernel_neg (σ T : ℝ) :
    stripPoissonKernel σ (-T) = stripPoissonKernel σ T := by
  unfold stripPoissonKernel
  have hneg : Real.pi * (-T) / 2 = -(Real.pi * T / 2) := by ring
  rw [hneg, Real.cosh_neg]

theorem stripPoissonKernel_abs (σ T : ℝ) :
    stripPoissonKernel σ |T| = stripPoissonKernel σ T := by
  rcases le_total 0 T with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, stripPoissonKernel_neg]

theorem stripPoissonPrimitive_hasDerivAt {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) (T : ℝ) :
    HasDerivAt (stripPoissonPrimitive σ)
      (stripPoissonKernel σ T) T := by
  obtain ⟨hangle, hangle'⟩ := stripAngle_mem_Ioo hbelow habove
  have hsin : 0 < Real.sin (stripAngle σ) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hsin0 : Real.sin (stripAngle σ) ≠ 0 := hsin.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : 0 < Real.exp (Real.pi * T / 2) := Real.exp_pos _
  have hderiv :
      HasDerivAt
        (fun x : ℝ =>
          (Real.exp (Real.pi * x / 2) - Real.cos (stripAngle σ)) /
            Real.sin (stripAngle σ))
        ((Real.exp (Real.pi * T / 2) * (Real.pi / 2)) /
          Real.sin (stripAngle σ)) T := by
    convert!
      (((Real.hasDerivAt_exp (Real.pi * T / 2)).comp T
        ((hasDerivAt_id T).const_mul Real.pi |>.div_const 2)).sub_const
        (Real.cos (stripAngle σ))).div_const (Real.sin (stripAngle σ)) using 1
    all_goals simp [mul_comm]
  convert!
    ((Real.hasDerivAt_arctan _).comp T hderiv).div_const Real.pi
      using 1
  unfold stripPoissonKernel
  rw [Real.cosh_eq, Real.exp_neg]
  have htrig := Real.sin_sq_add_cos_sq (stripAngle σ)
  have hden : 0 <
      Real.exp (Real.pi * T / 2) ^ 2 + 1 -
        2 * Real.exp (Real.pi * T / 2) * Real.cos (stripAngle σ) := by
    nlinarith [sq_nonneg
      (Real.exp (Real.pi * T / 2) - Real.cos (stripAngle σ)),
      sq_pos_of_pos hsin]
  field_simp [hsin0, hpi, hexp.ne', hden.ne']
  nlinarith

theorem stripPoissonPrimitive_zero {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) :
    stripPoissonPrimitive σ 0 = stripAngle σ / (2 * Real.pi) := by
  obtain ⟨hangle, hangle'⟩ := stripAngle_mem_Ioo hbelow habove
  have hhalf : 0 < stripAngle σ / 2 := half_pos hangle
  have hhalf' : stripAngle σ / 2 < Real.pi / 2 := by linarith
  have hcos : 0 < Real.cos (stripAngle σ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf'⟩
  have hsin : 0 < Real.sin (stripAngle σ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf (by linarith [Real.pi_pos])
  have hratio :
      (1 - Real.cos (stripAngle σ)) / Real.sin (stripAngle σ) =
        Real.tan (stripAngle σ / 2) := by
    conv_lhs =>
      arg 1
      arg 2
      rw [show stripAngle σ = 2 * (stripAngle σ / 2) by ring,
        Real.cos_two_mul_eq_one_sub]
    conv_lhs =>
      arg 2
      rw [show stripAngle σ = 2 * (stripAngle σ / 2) by ring,
        Real.sin_two_mul]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsin.ne', hcos.ne']
    ring
  unfold stripPoissonPrimitive
  simp only [mul_zero, zero_div, Real.exp_zero]
  rw [hratio, Real.arctan_tan (by linarith [Real.pi_pos]) hhalf']
  ring

theorem stripPoissonPrimitive_tendsto_atTop {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) :
    Tendsto (stripPoissonPrimitive σ) atTop (nhds (1 / 2 : ℝ)) := by
  obtain ⟨hangle, hangle'⟩ := stripAngle_mem_Ioo hbelow habove
  have hsin : 0 < Real.sin (stripAngle σ) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hscale : Tendsto (fun T : ℝ => Real.pi * T / 2) atTop atTop := by
    convert! tendsto_id.atTop_mul_const (half_pos Real.pi_pos) using 1
    ext T
    change Real.pi * T / 2 = T * (Real.pi / 2)
    ring
  have hexp : Tendsto (fun T : ℝ => Real.exp (Real.pi * T / 2))
      atTop atTop := Real.tendsto_exp_atTop.comp hscale
  have hshift : Tendsto
      (fun T : ℝ => Real.exp (Real.pi * T / 2) -
        Real.cos (stripAngle σ)) atTop atTop := by
    simpa [sub_eq_add_neg] using!
      (tendsto_atTop_add_const_right atTop
        (-Real.cos (stripAngle σ)) hexp)
  have hratio : Tendsto
      (fun T : ℝ =>
        (Real.exp (Real.pi * T / 2) - Real.cos (stripAngle σ)) /
          Real.sin (stripAngle σ)) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hsin).2 hshift
  have hatan : Tendsto
      (fun T : ℝ =>
        Real.arctan
          ((Real.exp (Real.pi * T / 2) - Real.cos (stripAngle σ)) /
            Real.sin (stripAngle σ)))
      atTop (nhds (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      hratio
  unfold stripPoissonPrimitive
  convert! hatan.div_const Real.pi using 1
  field_simp [Real.pi_ne_zero]

theorem stripPoissonKernel_integrableOn_Ioi {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) :
    IntegrableOn (stripPoissonKernel σ) (Ioi (0 : ℝ)) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun T _ => stripPoissonPrimitive_hasDerivAt hbelow habove T)
    (fun T _ => (stripPoissonKernel_pos hbelow habove T).le)
    (stripPoissonPrimitive_tendsto_atTop hbelow habove)

theorem stripPoissonKernel_integral_Ioi {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) :
    (∫ T in Ioi (0 : ℝ), stripPoissonKernel σ T) =
      1 / 2 - stripAngle σ / (2 * Real.pi) := by
  calc
    (∫ T in Ioi (0 : ℝ), stripPoissonKernel σ T) =
        (1 / 2 : ℝ) - stripPoissonPrimitive σ 0 := by
      exact integral_Ioi_of_hasDerivAt_of_nonneg'
        (fun T _ => stripPoissonPrimitive_hasDerivAt hbelow habove T)
        (fun T _ => (stripPoissonKernel_pos hbelow habove T).le)
        (stripPoissonPrimitive_tendsto_atTop hbelow habove)
    _ = 1 / 2 - stripAngle σ / (2 * Real.pi) := by
      rw [stripPoissonPrimitive_zero hbelow habove]

theorem stripPoissonKernel_integrable {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) :
    Integrable (stripPoissonKernel σ) := by
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  have hright := stripPoissonKernel_integrableOn_Ioi hbelow habove
  refine ⟨?_, hright⟩
  have hreflected :
      IntegrableOn
        ((stripPoissonKernel σ) ∘ (fun T : ℝ => -T))
        ((fun T : ℝ => -T) ⁻¹' Iio (0 : ℝ)) := by
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero,
      stripPoissonKernel_neg] using! hright
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hreflected

theorem integral_stripPoissonKernel {σ : ℝ}
    (hbelow : -1 < σ) (habove : σ < 1) :
    (∫ T : ℝ, stripPoissonKernel σ T) = stripBottomMass σ := by
  calc
    (∫ T : ℝ, stripPoissonKernel σ T) =
        ∫ T : ℝ, stripPoissonKernel σ |T| := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun T => (stripPoissonKernel_abs σ T).symm)
    _ = 2 * ∫ T in Ioi (0 : ℝ), stripPoissonKernel σ T :=
      integral_comp_abs
    _ = 2 * (1 / 2 - stripAngle σ / (2 * Real.pi)) := by
      rw [stripPoissonKernel_integral_Ioi hbelow habove]
    _ = stripBottomMass σ := by
      unfold stripAngle stripBottomMass
      field_simp [Real.pi_ne_zero]
      ring

theorem stripPoissonKernel_antitone_abs
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1)
    {x y : ℝ} (hxy : |x| ≤ |y|) :
    stripPoissonKernel σ y ≤ stripPoissonKernel σ x := by
  obtain ⟨hangle, hangle'⟩ := stripAngle_mem_Ioo hbelow habove
  have hsin : 0 < Real.sin (stripAngle σ) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hcos : Real.cos (stripAngle σ) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := 0) (y := stripAngle σ)
      (by norm_num) hangle'.le hangle
    simpa using! h
  have hxden :
      0 < 4 *
        (Real.cosh (Real.pi * x / 2) -
          Real.cos (stripAngle σ)) := by
    have hxcosh := Real.one_le_cosh (Real.pi * x / 2)
    nlinarith
  have hcosh :
      Real.cosh (Real.pi * x / 2) ≤
        Real.cosh (Real.pi * y / 2) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_div, abs_div, abs_mul, abs_mul]
    gcongr
  have hden :
      4 * (Real.cosh (Real.pi * x / 2) -
          Real.cos (stripAngle σ)) ≤
        4 * (Real.cosh (Real.pi * y / 2) -
          Real.cos (stripAngle σ)) := by
    linarith
  unfold stripPoissonKernel
  exact div_le_div_of_nonneg_left hsin.le hxden hden

theorem stripPoissonPrimitive_centered_hasDerivAt
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1)
    (r x : ℝ) :
    HasDerivAt
      (fun s : ℝ =>
        stripPoissonPrimitive σ (s + r) -
          stripPoissonPrimitive σ (s - r))
      (stripPoissonKernel σ (x + r) -
        stripPoissonKernel σ (x - r)) x := by
  have hplus :=
    (stripPoissonPrimitive_hasDerivAt hbelow habove (x + r)).comp x
      ((hasDerivAt_id x).add_const r)
  have hminus :=
    (stripPoissonPrimitive_hasDerivAt hbelow habove (x - r)).comp x
      ((hasDerivAt_id x).sub_const r)
  convert! hplus.sub hminus using 1
  all_goals simp

theorem stripPoissonPrimitive_centered_antitoneOn
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1)
    {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn
      (fun s : ℝ =>
        stripPoissonPrimitive σ (s + r) -
          stripPoissonPrimitive σ (s - r))
      (Ici (0 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · intro x hx
    exact
      (stripPoissonPrimitive_centered_hasDerivAt
        hbelow habove r x).continuousAt.continuousWithinAt
  · intro x hx
    exact
      (stripPoissonPrimitive_centered_hasDerivAt
        hbelow habove r x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxpos : 0 ≤ x := by
      have hx' : 0 < x := by simpa using! hx
      exact hx'.le
    rw [(stripPoissonPrimitive_centered_hasDerivAt
      hbelow habove r x).deriv]
    apply sub_nonpos.mpr
    apply stripPoissonKernel_antitone_abs hbelow habove
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    nlinarith [mul_nonneg hxpos hr]

theorem intervalIntegral_stripPoissonKernel
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1)
    (a b : ℝ) :
    (∫ x in a..b, stripPoissonKernel σ x) =
      stripPoissonPrimitive σ b -
        stripPoissonPrimitive σ a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact stripPoissonPrimitive_hasDerivAt hbelow habove x
  · exact (stripPoissonKernel_integrable hbelow habove).intervalIntegrable

theorem stripPoissonPrimitive_centered_neg
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1)
    (r s : ℝ) :
    stripPoissonPrimitive σ (-s + r) -
        stripPoissonPrimitive σ (-s - r) =
      stripPoissonPrimitive σ (s + r) -
        stripPoissonPrimitive σ (s - r) := by
  have hneg := intervalIntegral.integral_comp_neg
    (f := stripPoissonKernel σ)
    (a := s - r) (b := s + r)
  simp_rw [stripPoissonKernel_neg] at hneg
  rw [intervalIntegral_stripPoissonKernel hbelow habove,
    intervalIntegral_stripPoissonKernel hbelow habove] at hneg
  convert! hneg.symm using 1
  all_goals ring_nf

theorem stripPoissonPrimitive_centered_le
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    stripPoissonPrimitive σ (s + r) -
        stripPoissonPrimitive σ (s - r) ≤
      stripPoissonPrimitive σ r -
        stripPoissonPrimitive σ (-r) := by
  have hanti :=
    stripPoissonPrimitive_centered_antitoneOn
      hbelow habove hr
  by_cases hs : 0 ≤ s
  · convert! hanti (show (0 : ℝ) ∈ Ici 0 by simp)
      (show s ∈ Ici 0 from hs) hs using 1
    all_goals ring_nf
  · have hsneg : 0 ≤ -s := by linarith
    rw [← stripPoissonPrimitive_centered_neg
      hbelow habove r s]
    convert! hanti (show (0 : ℝ) ∈ Ici 0 by simp)
      (show -s ∈ Ici 0 from hsneg) hsneg using 1
    all_goals ring_nf

theorem stripPoissonKernel_centered_interval_max
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    (∫ x in Icc (s - r) (s + r), stripPoissonKernel σ x) ≤
      ∫ x in Icc (-r) r, stripPoissonKernel σ x := by
  rw [integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : s - r ≤ s + r),
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    intervalIntegral_stripPoissonKernel hbelow habove,
    intervalIntegral_stripPoissonKernel hbelow habove]
  exact stripPoissonPrimitive_centered_le hbelow habove hr s

def stripComplexPoissonKernel (σ T : ℝ) : ℂ :=
  Complex.I *
      ((Complex.exp
          (((Real.pi * T / 2 : ℝ) : ℂ) +
            Complex.I * ((stripAngle σ : ℝ) : ℂ)) + 1) /
        (Complex.exp
          (((Real.pi * T / 2 : ℝ) : ℂ) +
            Complex.I * ((stripAngle σ : ℝ) : ℂ)) - 1)) /
    4

theorem stripComplexPoissonKernel_re
    {σ : ℝ} (hbelow : -1 < σ) (habove : σ < 1) (T : ℝ) :
    (stripComplexPoissonKernel σ T).re =
      stripPoissonKernel σ T := by
  obtain ⟨hangle, hangle'⟩ := stripAngle_mem_Ioo hbelow habove
  have hsin : 0 < Real.sin (stripAngle σ) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hexp : 0 < Real.exp (Real.pi * T / 2) := Real.exp_pos _
  have htrig := Real.sin_sq_add_cos_sq (stripAngle σ)
  have hden :
      0 < Real.exp (Real.pi * T / 2) ^ 2 + 1 -
        2 * Real.exp (Real.pi * T / 2) * Real.cos (stripAngle σ) := by
    nlinarith [sq_nonneg
      (Real.exp (Real.pi * T / 2) - Real.cos (stripAngle σ)),
      sq_pos_of_pos hsin]
  unfold stripComplexPoissonKernel stripPoissonKernel
  rw [Real.cosh_eq, Real.exp_neg]
  simp only [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_re, Complex.exp_im, Complex.mul_im,
    sub_self, add_zero, zero_add, mul_zero,
    Complex.normSq_apply]
  norm_num
  field_simp [hexp.ne', hden.ne']
  nlinarith

def stripSchwarzExponential (ℓ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp
    (((Real.pi : ℂ) *
      (z - (y : ℂ) + Complex.I * (ℓ : ℂ))) /
        (2 * (ℓ : ℂ)))

theorem stripSchwarzExponential_continuous (ℓ : ℝ) (z : ℂ) :
    Continuous (fun y : ℝ => stripSchwarzExponential ℓ z y) := by
  unfold stripSchwarzExponential
  fun_prop

theorem stripSchwarzExponential_hasDerivAt
    (ℓ : ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt
      (fun w : ℂ => stripSchwarzExponential ℓ w y)
      (stripSchwarzExponential ℓ z y *
        ((Real.pi : ℂ) / (2 * (ℓ : ℂ)))) z := by
  have haffine :=
    ((((hasDerivAt_id z).sub_const (y : ℂ)).add_const
      (Complex.I * (ℓ : ℂ))).const_mul (Real.pi : ℂ)).div_const
      (2 * (ℓ : ℂ))
  unfold stripSchwarzExponential
  convert! haffine.cexp using 1
  all_goals simp

theorem norm_stripSchwarzExponential (ℓ : ℝ) (z : ℂ) (y : ℝ) :
    ‖stripSchwarzExponential ℓ z y‖ =
      Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) := by
  unfold stripSchwarzExponential
  rw [Complex.norm_exp,
    show (2 * (ℓ : ℂ)) = ((2 * ℓ : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re]
  congr 1
  simp [Complex.mul_re]

theorem stripSchwarzExponential_re (ℓ : ℝ) (z : ℂ) (y : ℝ) :
    (stripSchwarzExponential ℓ z y).re =
      Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
        Real.cos (Real.pi * (z.im + ℓ) / (2 * ℓ)) := by
  unfold stripSchwarzExponential
  rw [Complex.exp_re,
    show (2 * (ℓ : ℂ)) = ((2 * ℓ : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp [Complex.mul_re, Complex.mul_im]

theorem stripSchwarzExponential_im (ℓ : ℝ) (z : ℂ) (y : ℝ) :
    (stripSchwarzExponential ℓ z y).im =
      Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
        Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) := by
  unfold stripSchwarzExponential
  rw [Complex.exp_im,
    show (2 * (ℓ : ℂ)) = ((2 * ℓ : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp [Complex.mul_re, Complex.mul_im]

theorem stripSchwarzAngle_mem_Ioo
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) :
    0 < Real.pi * (z.im + ℓ) / (2 * ℓ) ∧
      Real.pi * (z.im + ℓ) / (2 * ℓ) < Real.pi := by
  change -ℓ < z.im ∧ z.im < ℓ at hz
  constructor
  · exact div_pos (mul_pos Real.pi_pos (by linarith))
      (mul_pos (by norm_num) hℓ)
  · apply (div_lt_iff₀ (mul_pos (by norm_num) hℓ)).2
    nlinarith [mul_pos Real.pi_pos (show 0 < ℓ - z.im by linarith)]

theorem stripSchwarzExponential_sub_one_norm_ge_sin
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) (y : ℝ) :
    Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ≤
      ‖stripSchwarzExponential ℓ z y - 1‖ := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  have hsin :
      0 < Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have htrig :=
    Real.sin_sq_add_cos_sq (Real.pi * (z.im + ℓ) / (2 * ℓ))
  have hsquare :
      Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ^ 2 ≤
        ‖stripSchwarzExponential ℓ z y - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero,
      stripSchwarzExponential_re, stripSchwarzExponential_im]
    nlinarith [sq_nonneg
      (Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) -
        Real.cos (Real.pi * (z.im + ℓ) / (2 * ℓ)))]
  nlinarith [norm_nonneg (stripSchwarzExponential ℓ z y - 1)]

theorem stripSchwarzExponential_sub_one_norm_ge_exp_mul_sin
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) (y : ℝ) :
    Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
        Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ≤
      ‖stripSchwarzExponential ℓ z y - 1‖ := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  have hsin :
      0 < Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  calc
    Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
        Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) =
      |(stripSchwarzExponential ℓ z y - 1).im| := by
        rw [Complex.sub_im, Complex.one_im, sub_zero,
          stripSchwarzExponential_im,
          abs_of_pos (mul_pos (Real.exp_pos _) hsin)]
    _ ≤ ‖stripSchwarzExponential ℓ z y - 1‖ :=
      Complex.abs_im_le_norm _

def stripHolomorphicPoissonKernel (ℓ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (Complex.I *
      ((Complex.exp
          (((Real.pi : ℂ) *
            (z - (y : ℂ) + Complex.I * (ℓ : ℂ))) /
              (2 * (ℓ : ℂ))) + 1) /
        (Complex.exp
          (((Real.pi : ℂ) *
            (z - (y : ℂ) + Complex.I * (ℓ : ℂ))) /
              (2 * (ℓ : ℂ))) - 1)) /
    4) / (ℓ : ℂ)

theorem stripHolomorphicPoissonKernel_denominator_ne_zero
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) (y : ℝ) :
    Complex.exp
      (((Real.pi : ℂ) *
        (z - (y : ℂ) + Complex.I * (ℓ : ℂ))) /
          (2 * (ℓ : ℂ))) - 1 ≠ 0 := by
  change -ℓ < z.im ∧ z.im < ℓ at hz
  have hargument :
      (((Real.pi : ℂ) *
        (z - (y : ℂ) + Complex.I * (ℓ : ℂ))) /
          (2 * (ℓ : ℂ))).im =
        Real.pi * (z.im + ℓ) / (2 * ℓ) := by
    rw [show (2 * (ℓ : ℂ)) = ((2 * ℓ : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im]
    simp [Complex.mul_im]
  have hpositive : 0 < Real.pi * (z.im + ℓ) / (2 * ℓ) := by
    exact div_pos (mul_pos Real.pi_pos (by linarith))
      (mul_pos (by norm_num) hℓ)
  have hless : Real.pi * (z.im + ℓ) / (2 * ℓ) < Real.pi := by
    apply (div_lt_iff₀ (mul_pos (by norm_num) hℓ)).2
    nlinarith [mul_pos Real.pi_pos (show 0 < ℓ - z.im by linarith)]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpositive hless
  intro hzero
  have him := congrArg Complex.im hzero
  simp only [Complex.sub_im, Complex.one_im, sub_zero,
    Complex.exp_im, hargument] at him
  exact (mul_pos (Real.exp_pos _) hsin).ne' him

theorem stripHolomorphicPoissonKernel_eq_scaled
    {ℓ : ℝ} (hℓ : 0 < ℓ) (σ s y : ℝ) :
    stripHolomorphicPoissonKernel ℓ
        ((s : ℂ) + Complex.I * ((σ * ℓ : ℝ) : ℂ)) y =
      stripComplexPoissonKernel σ ((s - y) / ℓ) / (ℓ : ℂ) := by
  have hℓc : (ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hℓ.ne'
  have hargument :
      ((Real.pi : ℂ) *
          (((s : ℂ) + Complex.I * ((σ * ℓ : ℝ) : ℂ)) -
            (y : ℂ) + Complex.I * (ℓ : ℂ))) /
            (2 * (ℓ : ℂ)) =
        ((Real.pi * ((s - y) / ℓ) / 2 : ℝ) : ℂ) +
          Complex.I * ((stripAngle σ : ℝ) : ℂ) := by
    unfold stripAngle
    push_cast
    field_simp [hℓc]
    ring
  unfold stripHolomorphicPoissonKernel stripComplexPoissonKernel
  rw [hargument]

theorem stripHolomorphicPoissonKernel_re
    {ℓ σ : ℝ} (hℓ : 0 < ℓ)
    (hbelow : -1 < σ) (habove : σ < 1) (s y : ℝ) :
    (stripHolomorphicPoissonKernel ℓ
      ((s : ℂ) + Complex.I * ((σ * ℓ : ℝ) : ℂ)) y).re =
      stripPoissonKernel σ ((s - y) / ℓ) / ℓ := by
  rw [stripHolomorphicPoissonKernel_eq_scaled hℓ,
    Complex.div_ofReal_re,
    stripComplexPoissonKernel_re hbelow habove]

def stripRegularizedHolomorphicPoissonKernel
    (ℓ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  stripHolomorphicPoissonKernel ℓ z y +
    (if 0 ≤ y then Complex.I else -Complex.I) /
      ((4 * ℓ : ℝ) : ℂ)

theorem stripRegularizedHolomorphicPoissonKernel_hasDerivAt
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) (y : ℝ) :
    HasDerivAt
      (fun w : ℂ => stripRegularizedHolomorphicPoissonKernel ℓ w y)
      (-(Complex.I * (Real.pi : ℂ) *
          stripSchwarzExponential ℓ z y) /
        (4 * (ℓ : ℂ) ^ 2 *
          (stripSchwarzExponential ℓ z y - 1) ^ 2)) z := by
  have hℓc : (ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hℓ.ne'
  have hden : stripSchwarzExponential ℓ z y - 1 ≠ 0 := by
    simpa [stripSchwarzExponential] using!
      stripHolomorphicPoissonKernel_denominator_ne_zero hℓ hz y
  have hexp := stripSchwarzExponential_hasDerivAt ℓ z y
  have hratio :=
    (hexp.add_const 1).div (hexp.sub_const 1) hden
  have hkernel :=
    ((((hratio.const_mul Complex.I).div_const (4 : ℂ)).div_const
      (ℓ : ℂ))).add_const
      ((if 0 ≤ y then Complex.I else -Complex.I) /
        ((4 * ℓ : ℝ) : ℂ))
  unfold stripRegularizedHolomorphicPoissonKernel
    stripHolomorphicPoissonKernel
  convert! hkernel using 1
  field_simp [hℓc, hden]
  ring

def stripRegularizedHolomorphicPoissonKernelDeriv
    (ℓ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  -(Complex.I * (Real.pi : ℂ) *
      stripSchwarzExponential ℓ z y) /
    (4 * (ℓ : ℂ) ^ 2 *
      (stripSchwarzExponential ℓ z y - 1) ^ 2)

theorem stripRegularizedHolomorphicPoissonKernel_hasDerivAt_deriv
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) (y : ℝ) :
    HasDerivAt
      (fun w : ℂ => stripRegularizedHolomorphicPoissonKernel ℓ w y)
      (stripRegularizedHolomorphicPoissonKernelDeriv ℓ z y) z := by
  simpa [stripRegularizedHolomorphicPoissonKernelDeriv] using!
    stripRegularizedHolomorphicPoissonKernel_hasDerivAt hℓ hz y

theorem norm_stripRegularizedHolomorphicPoissonKernelDeriv_pos
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    (y : ℝ) :
    ‖stripRegularizedHolomorphicPoissonKernelDeriv ℓ z y‖ ≤
      Real.pi * Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (4 * ℓ ^ 2 *
          Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ^ 2) := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  have hsin :
      0 < Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hden :=
    stripSchwarzExponential_sub_one_norm_ge_sin hℓ hz y
  have hsq :
      Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ^ 2 ≤
        ‖stripSchwarzExponential ℓ z y - 1‖ ^ 2 := by
    nlinarith [norm_nonneg (stripSchwarzExponential ℓ z y - 1)]
  calc
    ‖stripRegularizedHolomorphicPoissonKernelDeriv ℓ z y‖ =
      Real.pi * Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (4 * ℓ ^ 2 *
          ‖stripSchwarzExponential ℓ z y - 1‖ ^ 2) := by
      unfold stripRegularizedHolomorphicPoissonKernelDeriv
      rw [norm_div, norm_neg, norm_mul, norm_mul,
        norm_mul, norm_mul, norm_pow, norm_pow,
        norm_stripSchwarzExponential]
      simp [Real.norm_eq_abs, abs_of_pos hℓ,
        abs_of_pos Real.pi_pos]
    _ ≤ Real.pi * Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (4 * ℓ ^ 2 *
          Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ^ 2) := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)
        (by positivity)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem norm_stripRegularizedHolomorphicPoissonKernelDeriv_neg
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    (y : ℝ) :
    ‖stripRegularizedHolomorphicPoissonKernelDeriv ℓ z y‖ ≤
      Real.pi * Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) /
        (4 * ℓ ^ 2 *
          Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ^ 2) := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  have hsin :
      0 < Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hexp :
      0 < Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) :=
    Real.exp_pos _
  have hden :=
    stripSchwarzExponential_sub_one_norm_ge_exp_mul_sin hℓ hz y
  have hsq :
      (Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
          Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ))) ^ 2 ≤
        ‖stripSchwarzExponential ℓ z y - 1‖ ^ 2 := by
    exact
      (sq_le_sq₀ (mul_pos hexp hsin).le
        (norm_nonneg (stripSchwarzExponential ℓ z y - 1))).2 hden
  calc
    ‖stripRegularizedHolomorphicPoissonKernelDeriv ℓ z y‖ =
      Real.pi * Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (4 * ℓ ^ 2 *
          ‖stripSchwarzExponential ℓ z y - 1‖ ^ 2) := by
      unfold stripRegularizedHolomorphicPoissonKernelDeriv
      rw [norm_div, norm_neg, norm_mul, norm_mul,
        norm_mul, norm_mul, norm_pow, norm_pow,
        norm_stripSchwarzExponential]
      simp [Real.norm_eq_abs, abs_of_pos hℓ,
        abs_of_pos Real.pi_pos]
    _ ≤ Real.pi * Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (4 * ℓ ^ 2 *
          (Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
            Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ))) ^ 2) := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)
        (by positivity)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Real.pi * Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) /
        (4 * ℓ ^ 2 *
          Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) ^ 2) := by
      rw [Real.exp_neg]
      field_simp [hℓ.ne', hexp.ne', hsin.ne']

theorem stripRegularizedHolomorphicPoissonKernelDeriv_continuous
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) :
    Continuous
      (fun y : ℝ => stripRegularizedHolomorphicPoissonKernelDeriv ℓ z y) := by
  have hcoordinate := stripSchwarzExponential_continuous ℓ z
  unfold stripRegularizedHolomorphicPoissonKernelDeriv
  have aux (a b : ℂ) (f : ℝ → ℂ) (hf : Continuous f)
      (hne : ∀ y, b * (f y - 1)^2 ≠ 0) :
      Continuous (fun y => -(a * f y) / (b * (f y - 1)^2)) :=
    (continuous_const.mul hf).neg.div (continuous_const.mul ((hf.sub continuous_const).pow 2)) hne
  refine aux (Complex.I * (Real.pi : ℂ)) (4 * (ℓ : ℂ)^2)
    (stripSchwarzExponential ℓ z) hcoordinate ?_
  · intro y
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hℓ.ne'))
    · apply pow_ne_zero
      simpa [stripSchwarzExponential] using!
        stripHolomorphicPoissonKernel_denominator_ne_zero hℓ hz y

theorem stripRegularizedHolomorphicPoissonKernelDeriv_local_bound
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) :
    ∃ S ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ S, ∀ y : ℝ,
        ‖stripRegularizedHolomorphicPoissonKernelDeriv ℓ w y‖ ≤
          C * Real.exp (-(Real.pi / (2 * ℓ)) * |y|) := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  let a : ℝ := Real.pi / (2 * ℓ)
  let A : ℂ → ℝ :=
    fun w => Real.sin (Real.pi * (w.im + ℓ) / (2 * ℓ))
  let sin0 : ℝ := A z
  let D : ℝ := 4 * ℓ ^ 2 * (sin0 / 2) ^ 2
  let Cpos : ℝ := Real.pi * Real.exp (a * (z.re + 1)) / D
  let Cneg : ℝ := Real.pi * Real.exp (-a * (z.re - 1)) / D
  have ha : 0 < a := by
    try dsimp [a]
    exact div_pos Real.pi_pos (mul_pos (by norm_num) hℓ)
  have hsin0 : 0 < sin0 := by
    try dsimp [sin0, A]
    exact Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hD : 0 < D := by
    try dsimp [D]
    positivity
  have hA : Continuous A := by
    try dsimp [A]
    fun_prop
  have hstrip :
      Complex.im ⁻¹' Ioo (-ℓ) ℓ ∈ 𝓝 z := by
    have him : Continuous (fun w : ℂ => w.im) := by
      fun_prop
    exact (isOpen_Ioo.preimage him).mem_nhds hz
  have hsinset : A ⁻¹' Ioi (sin0 / 2) ∈ 𝓝 z := by
    apply (isOpen_Ioi.preimage hA).mem_nhds
    change sin0 / 2 < sin0
    linarith
  have hCpos : 0 ≤ Cpos := by
    try dsimp [Cpos]
    positivity
  have hCneg : 0 ≤ Cneg := by
    try dsimp [Cneg]
    positivity
  refine ⟨Metric.ball z 1 ∩
      (Complex.im ⁻¹' Ioo (-ℓ) ℓ) ∩
      (A ⁻¹' Ioi (sin0 / 2)),
    inter_mem (inter_mem (Metric.ball_mem_nhds z (by norm_num))
      hstrip) hsinset,
    Cpos + Cneg, add_nonneg hCpos hCneg, ?_⟩
  intro w hw y
  obtain ⟨⟨hwball, hwstrip⟩, hwsin⟩ := hw
  have hdist : ‖w - z‖ < (1 : ℝ) := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using! hwball
  have hreabs := Complex.abs_re_le_norm (w - z)
  simp only [Complex.sub_re] at hreabs
  have hreupper : w.re ≤ z.re + 1 := by
    linarith [le_abs_self (w.re - z.re)]
  have hrelower : z.re - 1 ≤ w.re := by
    linarith [neg_le_abs (w.re - z.re)]
  have hsinw : sin0 / 2 <
      Real.sin (Real.pi * (w.im + ℓ) / (2 * ℓ)) := by
    exact hwsin
  have hden :
      D ≤ 4 * ℓ ^ 2 *
        Real.sin (Real.pi * (w.im + ℓ) / (2 * ℓ)) ^ 2 := by
    try dsimp [D]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact
      (sq_le_sq₀ (by positivity) (le_trans
        (by positivity : 0 ≤ sin0 / 2) hsinw.le)).2 hsinw.le
  rcases le_total 0 y with hy | hy
  · have hnum :
        Real.pi * Real.exp (Real.pi * (w.re - y) / (2 * ℓ)) ≤
          Real.pi * Real.exp (a * (z.re + 1 - y)) := by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      apply Real.exp_le_exp.mpr
      calc
        Real.pi * (w.re - y) / (2 * ℓ) =
            a * (w.re - y) := by
          try dsimp [a]
          ring
        _ ≤ a * (z.re + 1 - y) :=
          mul_le_mul_of_nonneg_left (by linarith) ha.le
    calc
      ‖stripRegularizedHolomorphicPoissonKernelDeriv ℓ w y‖ ≤
          Real.pi * Real.exp (Real.pi * (w.re - y) / (2 * ℓ)) /
            (4 * ℓ ^ 2 *
              Real.sin (Real.pi * (w.im + ℓ) / (2 * ℓ)) ^ 2) :=
        norm_stripRegularizedHolomorphicPoissonKernelDeriv_pos
          hℓ hwstrip y
      _ ≤ Real.pi * Real.exp (a * (z.re + 1 - y)) / D := by
        exact div_le_div₀
          (by positivity) hnum hD hden
      _ = Cpos * Real.exp ((-a) * y) := by
        have hsplit :
            Real.exp (a * (z.re + 1 - y)) =
              Real.exp (a * (z.re + 1)) * Real.exp ((-a) * y) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hsplit]
        try dsimp [Cpos]
        ring
      _ ≤ (Cpos + Cneg) *
          Real.exp (-(Real.pi / (2 * ℓ)) * |y|) := by
        rw [abs_of_nonneg hy]
        change
          Cpos * Real.exp ((-a) * y) ≤
            (Cpos + Cneg) * Real.exp ((-a) * y)
        exact mul_le_mul_of_nonneg_right
          (by linarith) (Real.exp_pos _).le
  · have hnum :
        Real.pi * Real.exp (-(Real.pi * (w.re - y) / (2 * ℓ))) ≤
          Real.pi * Real.exp (-a * (z.re - 1 - y)) := by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      apply Real.exp_le_exp.mpr
      calc
        -(Real.pi * (w.re - y) / (2 * ℓ)) =
            -(a * (w.re - y)) := by
          try dsimp [a]
          ring
        _ ≤ -(a * (z.re - 1 - y)) := by
          apply neg_le_neg
          exact mul_le_mul_of_nonneg_left (by linarith) ha.le
        _ = -a * (z.re - 1 - y) := by ring
    calc
      ‖stripRegularizedHolomorphicPoissonKernelDeriv ℓ w y‖ ≤
          Real.pi *
            Real.exp (-(Real.pi * (w.re - y) / (2 * ℓ))) /
            (4 * ℓ ^ 2 *
              Real.sin (Real.pi * (w.im + ℓ) / (2 * ℓ)) ^ 2) :=
        norm_stripRegularizedHolomorphicPoissonKernelDeriv_neg
          hℓ hwstrip y
      _ ≤ Real.pi * Real.exp (-a * (z.re - 1 - y)) / D := by
        exact div_le_div₀
          (by positivity) hnum hD hden
      _ = Cneg * Real.exp (a * y) := by
        have hsplit :
            Real.exp (-a * (z.re - 1 - y)) =
              Real.exp (-a * (z.re - 1)) * Real.exp (a * y) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hsplit]
        try dsimp [Cneg]
        ring
      _ ≤ (Cpos + Cneg) *
          Real.exp (-(Real.pi / (2 * ℓ)) * |y|) := by
        rw [abs_of_nonpos hy]
        change
          Cneg * Real.exp (a * y) ≤
            (Cpos + Cneg) * Real.exp ((-a) * (-y))
        have hexp : Real.exp ((-a) * (-y)) = Real.exp (a * y) := by
          congr 1
          ring
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          (by linarith) (Real.exp_pos _).le

theorem stripRegularizedHolomorphicPoissonKernel_of_nonneg
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    {y : ℝ} (hy : 0 ≤ y) :
    stripRegularizedHolomorphicPoissonKernel ℓ z y =
      Complex.I * stripSchwarzExponential ℓ z y /
        (2 * (ℓ : ℂ) * (stripSchwarzExponential ℓ z y - 1)) := by
  have hℓc : (ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hℓ.ne'
  have hden := stripHolomorphicPoissonKernel_denominator_ne_zero
    hℓ hz y
  let w := stripSchwarzExponential ℓ z y
  have hw : w - 1 ≠ 0 := by
    simpa [w, stripSchwarzExponential] using! hden
  unfold stripRegularizedHolomorphicPoissonKernel
    stripHolomorphicPoissonKernel
  rw [if_pos hy]
  change
    (Complex.I * ((w + 1) / (w - 1)) / 4) / (ℓ : ℂ) +
        Complex.I / ((4 * ℓ : ℝ) : ℂ) =
      Complex.I * w / (2 * (ℓ : ℂ) * (w - 1))
  rw [show ((4 * ℓ : ℝ) : ℂ) = 4 * (ℓ : ℂ) by push_cast; rfl]
  field_simp [hℓc, hw]
  ring

theorem stripRegularizedHolomorphicPoissonKernel_of_neg
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    {y : ℝ} (hy : y < 0) :
    stripRegularizedHolomorphicPoissonKernel ℓ z y =
      Complex.I /
        (2 * (ℓ : ℂ) * (stripSchwarzExponential ℓ z y - 1)) := by
  have hℓc : (ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hℓ.ne'
  have hden := stripHolomorphicPoissonKernel_denominator_ne_zero
    hℓ hz y
  let w := stripSchwarzExponential ℓ z y
  have hw : w - 1 ≠ 0 := by
    simpa [w, stripSchwarzExponential] using! hden
  unfold stripRegularizedHolomorphicPoissonKernel
    stripHolomorphicPoissonKernel
  rw [if_neg (not_le.mpr hy)]
  change
    (Complex.I * ((w + 1) / (w - 1)) / 4) / (ℓ : ℂ) +
        (-Complex.I) / ((4 * ℓ : ℝ) : ℂ) =
      Complex.I / (2 * (ℓ : ℂ) * (w - 1))
  rw [show ((4 * ℓ : ℝ) : ℂ) = 4 * (ℓ : ℂ) by push_cast; rfl]
  field_simp [hℓc, hw]
  ring

theorem norm_stripRegularizedHolomorphicPoissonKernel_of_nonneg
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    {y : ℝ} (hy : 0 ≤ y) :
    ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ ≤
      Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (2 * ℓ * Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ))) := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  have hsin :
      0 < Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hden :=
    stripSchwarzExponential_sub_one_norm_ge_sin hℓ hz y
  calc
    ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ =
      Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (2 * ℓ * ‖stripSchwarzExponential ℓ z y - 1‖) := by
      rw [stripRegularizedHolomorphicPoissonKernel_of_nonneg
        hℓ hz hy, norm_div, norm_mul, norm_mul,
        norm_stripSchwarzExponential]
      simp [abs_of_pos hℓ]
    _ ≤ Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) /
        (2 * ℓ * Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ))) := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos (mul_pos (by norm_num) hℓ) hsin)
      exact mul_le_mul_of_nonneg_left hden
        (mul_pos (by norm_num) hℓ).le

theorem norm_stripRegularizedHolomorphicPoissonKernel_of_neg
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ)
    {y : ℝ} (hy : y < 0) :
    ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ ≤
      Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) /
        (2 * ℓ * Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ))) := by
  obtain ⟨hangle, hangle'⟩ := stripSchwarzAngle_mem_Ioo hℓ hz
  have hsin :
      0 < Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)) :=
    Real.sin_pos_of_pos_of_lt_pi hangle hangle'
  have hexp : 0 < Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) :=
    Real.exp_pos _
  have hden :=
    stripSchwarzExponential_sub_one_norm_ge_exp_mul_sin hℓ hz y
  calc
    ‖stripRegularizedHolomorphicPoissonKernel ℓ z y‖ =
      1 / (2 * ℓ * ‖stripSchwarzExponential ℓ z y - 1‖) := by
      rw [stripRegularizedHolomorphicPoissonKernel_of_neg
        hℓ hz hy, norm_div, norm_mul, norm_mul]
      simp [abs_of_pos hℓ]
    _ ≤ 1 /
        (2 * ℓ *
          (Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
            Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ)))) := by
      apply div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (mul_pos (by norm_num) hℓ)
          (mul_pos hexp hsin))
      exact mul_le_mul_of_nonneg_left hden
        (mul_pos (by norm_num) hℓ).le
    _ = Real.exp (-(Real.pi * (z.re - y) / (2 * ℓ))) /
        (2 * ℓ * Real.sin (Real.pi * (z.im + ℓ) / (2 * ℓ))) := by
      rw [Real.exp_neg]
      field_simp [hℓ.ne', hexp.ne', hsin.ne']

theorem stripRegularizedHolomorphicPoissonKernel_continuousOn_Ioi
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) :
    ContinuousOn
      (fun y : ℝ => stripRegularizedHolomorphicPoissonKernel ℓ z y)
      (Ioi (0 : ℝ)) := by
  have hcoordinate := stripSchwarzExponential_continuous ℓ z
  have hden : ∀ y : ℝ,
      stripSchwarzExponential ℓ z y - 1 ≠ 0 := by
    intro y
    simpa [stripSchwarzExponential] using!
      stripHolomorphicPoissonKernel_denominator_ne_zero hℓ hz y
  have hform :
      Continuous (fun y : ℝ =>
        Complex.I * stripSchwarzExponential ℓ z y /
          (2 * (ℓ : ℂ) *
            (stripSchwarzExponential ℓ z y - 1))) := by
    apply (continuous_const.mul hcoordinate).div
      (continuous_const.mul (hcoordinate.sub continuous_const))
    intro y
    exact mul_ne_zero
      (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr hℓ.ne'))
      (hden y)
  refine hform.continuousOn.congr ?_
  intro y hy
  exact stripRegularizedHolomorphicPoissonKernel_of_nonneg
    hℓ hz (mem_Ioi.mp hy).le

theorem stripRegularizedHolomorphicPoissonKernel_continuousOn_Iio
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ Complex.im ⁻¹' Ioo (-ℓ) ℓ) :
    ContinuousOn
      (fun y : ℝ => stripRegularizedHolomorphicPoissonKernel ℓ z y)
      (Iio (0 : ℝ)) := by
  have hcoordinate := stripSchwarzExponential_continuous ℓ z
  have hden : ∀ y : ℝ,
      stripSchwarzExponential ℓ z y - 1 ≠ 0 := by
    intro y
    simpa [stripSchwarzExponential] using!
      stripHolomorphicPoissonKernel_denominator_ne_zero hℓ hz y
  have hform :
      Continuous (fun y : ℝ =>
        Complex.I /
          (2 * (ℓ : ℂ) *
            (stripSchwarzExponential ℓ z y - 1))) := by
    apply continuous_const.div
      (continuous_const.mul (hcoordinate.sub continuous_const))
    intro y
    exact mul_ne_zero
      (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr hℓ.ne'))
      (hden y)
  refine hform.continuousOn.congr ?_
  intro y hy
  exact stripRegularizedHolomorphicPoissonKernel_of_neg
    hℓ hz (mem_Iio.mp hy)

theorem strip_exp_abs_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp ((-a) * |y|)) := by
  have hright :
      IntegrableOn (fun y : ℝ => Real.exp ((-a) * |y|))
        (Ioi (0 : ℝ)) := by
    refine
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
        ?_ measurableSet_Ioi
    intro y hy
    try dsimp
    rw [abs_of_pos (mem_Ioi.mp hy)]
  have hreflected :
      IntegrableOn
        ((fun y : ℝ => Real.exp ((-a) * |y|)) ∘
          (fun y : ℝ => -y))
        ((fun y : ℝ => -y) ⁻¹' Iio (0 : ℝ)) := by
    simpa [Function.comp_def, neg_preimage, neg_Iio,
      abs_neg] using! hright
  have hleft :
      IntegrableOn (fun y : ℝ => Real.exp ((-a) * |y|))
        (Iio (0 : ℝ)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hreflected
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hleft, hright⟩

theorem strip_abs_log_le_add_rpow {x : ℝ} (hx : 0 < x) :
    |Real.log x| ≤ x + 2 * x ^ (-(1 / 2 : ℝ)) := by
  by_cases hlarge : 1 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg hlarge)]
    have hlog := Real.log_le_sub_one_of_pos hx
    have hpower := Real.rpow_pos_of_pos hx (-(1 / 2 : ℝ))
    nlinarith
  · have hsmall : x ≤ 1 := le_of_not_ge hlarge
    rw [abs_of_nonpos (Real.log_nonpos hx.le hsmall)]
    have hpower := Real.rpow_pos_of_pos hx (-(1 / 2 : ℝ))
    have hlog := Real.log_le_sub_one_of_pos hpower
    rw [Real.log_rpow hx] at hlog
    nlinarith

theorem strip_exp_abs_log_integrableOn_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun x : ℝ => Real.exp ((-a) * x) * |Real.log x|)
      (Ioi (0 : ℝ)) := by
  have hlinear :
      IntegrableOn (fun x : ℝ =>
        x * Real.exp ((-a) * x)) (Ioi (0 : ℝ)) := by
    simpa [Real.rpow_one] using!
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := (1 : ℝ)) (s := (1 : ℝ)) (b := a)
        (by norm_num) (by norm_num) ha)
  have hhalf :
      IntegrableOn (fun x : ℝ =>
        x ^ (-(1 / 2 : ℝ)) * Real.exp ((-a) * x))
        (Ioi (0 : ℝ)) := by
    simpa [Real.rpow_one] using!
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := (1 : ℝ)) (s := -(1 / 2 : ℝ)) (b := a)
        (by norm_num) (by norm_num) ha)
  have hmajorant :
      IntegrableOn (fun x : ℝ =>
        x * Real.exp ((-a) * x) +
          2 * (x ^ (-(1 / 2 : ℝ)) * Real.exp ((-a) * x)))
        (Ioi (0 : ℝ)) := hlinear.add (hhalf.const_mul 2)
  have hlogcontinuous :
      ContinuousOn (fun x : ℝ => Real.log x) (Ioi (0 : ℝ)) :=
    continuousOn_id.log (fun x hx => (mem_Ioi.mp hx).ne')
  have hexpcontinuous :
      ContinuousOn (fun x : ℝ => Real.exp ((-a) * x))
        (Ioi (0 : ℝ)) := by
    fun_prop
  apply hmajorant.mono'
    ((hexpcontinuous.mul hlogcontinuous.abs).aestronglyMeasurable
      measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hlog := strip_abs_log_le_add_rpow (mem_Ioi.mp hx)
  change ‖Real.exp ((-a) * x) * |Real.log x|‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_abs]
  calc
    Real.exp ((-a) * x) * |Real.log x| ≤
        Real.exp ((-a) * x) *
          (x + 2 * x ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
    _ = x * Real.exp ((-a) * x) +
        2 * (x ^ (-(1 / 2 : ℝ)) * Real.exp ((-a) * x)) := by
      ring

theorem strip_exp_abs_log_integrableOn_Iio {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun x : ℝ => Real.exp (a * x) * |Real.log (-x)|)
      (Iio (0 : ℝ)) := by
  have hright := strip_exp_abs_log_integrableOn_Ioi ha
  have hreflected :
      IntegrableOn
        ((fun x : ℝ => Real.exp (a * x) * |Real.log (-x)|) ∘
          (fun x : ℝ => -x))
        ((fun x : ℝ => -x) ⁻¹' Iio (0 : ℝ)) := by
    simpa [Function.comp_def, neg_preimage, neg_Iio, mul_neg,
      neg_mul] using! hright
  exact
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hreflected

theorem strip_exp_abs_log_abs_integrable {a : ℝ} (ha : 0 < a) :
    Integrable
      (fun x : ℝ =>
        Real.exp ((-a) * |x|) * |Real.log (|x|)|) := by
  have hright :
      IntegrableOn
        (fun x : ℝ =>
          Real.exp ((-a) * |x|) * |Real.log (|x|)|)
        (Ioi (0 : ℝ)) := by
    refine (strip_exp_abs_log_integrableOn_Ioi ha).congr_fun ?_
      measurableSet_Ioi
    intro x hx
    try dsimp
    rw [abs_of_pos (mem_Ioi.mp hx)]
  have hleft :
      IntegrableOn
        (fun x : ℝ =>
          Real.exp ((-a) * |x|) * |Real.log (|x|)|)
        (Iio (0 : ℝ)) := by
    refine (strip_exp_abs_log_integrableOn_Iio ha).congr_fun ?_
      measurableSet_Iio
    intro x hx
    try dsimp
    rw [abs_of_neg (mem_Iio.mp hx)]
    simp [mul_neg, neg_mul]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ),
    integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hleft, hright⟩

theorem stripRegularizedHolomorphicPoissonKernel_re
    {ℓ σ : ℝ} (hℓ : 0 < ℓ)
    (hbelow : -1 < σ) (habove : σ < 1) (s y : ℝ) :
    (stripRegularizedHolomorphicPoissonKernel ℓ
      ((s : ℂ) + Complex.I * ((σ * ℓ : ℝ) : ℂ)) y).re =
      stripPoissonKernel σ ((s - y) / ℓ) / ℓ := by
  unfold stripRegularizedHolomorphicPoissonKernel
  rw [Complex.add_re, Complex.div_ofReal_re,
    stripHolomorphicPoissonKernel_re hℓ hbelow habove]
  split <;> simp

#print axioms stripRegularizedHolomorphicPoissonKernel_re

end

end CohnElkies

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

-- Adapted for Lean 4.37 from openai/ten-proofs, 94bc0fe, SpherePacking.lean lines 46268–48017.
import OpenCE08
import Mathlib.Analysis.Fourier.Convolution

namespace CohnElkies

set_option maxHeartbeats 800000

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

theorem uniformAntiFourierSignRadius :
    UniformAntiFourierSignRadius := by
  apply uniformAntiFourierSignRadius_of_capped_poisson_majorization
  intro d hd R hR w
  exact exists_antiFourierWitness_capped_poisson_majorization
    hd hR w

end

noncomputable section

open Set

def quotientRootMap (d : ℕ) (x : ℝ) : ℝ :=
  x ^ ((d : ℝ)⁻¹) / Real.sqrt (d : ℝ)

theorem continuous_quotientRootMap (d : ℕ) :
    Continuous (quotientRootMap d) := by
  unfold quotientRootMap
  exact (Real.continuous_rpow_const (by positivity)).div_const _

theorem monotoneOn_quotientRootMap (d : ℕ) :
    MonotoneOn (quotientRootMap d) (quotientSet d) := by
  intro x hx y _ hxy
  rcases hx with ⟨f, rfl⟩
  unfold quotientRootMap
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (quotient_pos f).le hxy (by positivity))
    (Real.sqrt_nonneg _)

theorem normalizedCostRange_eq_quotientRootImage (d : ℕ) :
    Set.range (normalizedCost (d := d)) =
      quotientRootMap d '' quotientSet d := by
  ext y
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨quotient f, ⟨f, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨f, rfl⟩

theorem normalizedProgram_eq_quotientInf_root
    (d : ℕ) (hadmissible : Nonempty (Admissible d)) :
    normalizedProgram d =
      quotientRootMap d (sInf (quotientSet d)) := by
  obtain ⟨f⟩ := hadmissible
  have hnonempty : (quotientSet d).Nonempty :=
    ⟨quotient f, ⟨f, rfl⟩⟩
  unfold normalizedProgram
  rw [normalizedCostRange_eq_quotientRootImage]
  exact
    (MonotoneOn.map_csInf_of_continuousWithinAt
      (continuous_quotientRootMap d).continuousWithinAt
      (monotoneOn_quotientRootMap d) hnonempty
      (quotientSet_bddBelow d)).symm

theorem quotientInf_nonneg
    (d : ℕ) (hadmissible : Nonempty (Admissible d)) :
    0 ≤ sInf (quotientSet d) := by
  obtain ⟨f⟩ := hadmissible
  refine le_csInf ⟨quotient f, f, rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  exact (quotient_pos g).le

def packingGeometricRoot (d : ℕ) : ℝ :=
  (unitBallVolume d / (2 : ℝ) ^ d) ^ ((d : ℝ)⁻¹) *
    Real.sqrt (d : ℝ)

theorem linearProgram_root_eq_geometric_mul_normalizedProgram
    {d : ℕ} (hd : 0 < d) (hadmissible : Nonempty (Admissible d)) :
    (linearProgram d) ^ ((d : ℝ)⁻¹) =
      packingGeometricRoot d * normalizedProgram d := by
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  rw [normalizedProgram_eq_quotientInf_root d hadmissible]
  unfold linearProgram packingGeometricRoot quotientRootMap
  rw [Real.mul_rpow (geometricFactor_pos d).le
    (quotientInf_nonneg d hadmissible)]
  field_simp

end

noncomputable section

open Filter
open scoped Nat Topology

theorem unitBallVolume_odd (k : ℕ) :
    unitBallVolume (2 * k + 1) =
      Real.pi ^ k * 2 ^ (k + 1) / ((2 * k + 1)‼ : ℝ) := by
  have hhalf :
      ((↑(2 * k + 1) : ℝ) / 2) = (k : ℝ) + 1 / 2 := by
    push_cast
    ring
  have hgamma :
      Real.Gamma (((↑(2 * k + 1) : ℝ) / 2) + 1) =
        ((2 * k + 1)‼ : ℝ) * Real.sqrt Real.pi /
          (2 : ℝ) ^ (k + 1) := by
    rw [hhalf]
    convert! Real.Gamma_nat_add_one_add_half k using 1; ring_nf
  have hpi :
      Real.pi ^ (((2 * k + 1 : ℕ) : ℝ) / 2) =
        Real.pi ^ k * Real.sqrt Real.pi := by
    rw [hhalf, Real.rpow_add Real.pi_pos,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hdouble : (0 : ℝ) < ((2 * k + 1)‼ : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * k + 1)
  unfold unitBallVolume
  rw [hpi, hgamma]
  field_simp

theorem oddDoubleFactorial_mul_two_pow_factorial (k : ℕ) :
    ((2 * k + 1)‼ : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ) =
      ((2 * k + 1).factorial : ℝ) := by
  exact_mod_cast
    (by
      rw [mul_assoc, ← Nat.doubleFactorial_two_mul,
        ← Nat.factorial_eq_mul_doubleFactorial]
      : (2 * k + 1)‼ * 2 ^ k * k.factorial =
          (2 * k + 1).factorial)

theorem unitBallVolume_odd_factorial (k : ℕ) :
    unitBallVolume (2 * k + 1) =
      Real.pi ^ k * (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) /
        ((2 * k + 1).factorial : ℝ) := by
  rw [unitBallVolume_odd]
  have hdouble : ((2 * k + 1)‼ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.doubleFactorial_pos (2 * k + 1)))
  have hfactorial : ((2 * k + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.factorial_pos (2 * k + 1)))
  have hidentity := oddDoubleFactorial_mul_two_pow_factorial k
  have hpower :
      (2 : ℝ) ^ (2 * k + 1) =
        (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpower]
  field_simp
  nlinarith [hidentity]

theorem tendsto_factorialStirlingSequence :
    Tendsto Stirling.stirlingSeq atTop
      (nhds (Real.sqrt Real.pi)) :=
  Stirling.tendsto_stirlingSeq_sqrt_pi

theorem tendsto_log_factorialStirlingSequence :
    Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k))
      atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
  exact (Real.continuousAt_log (by positivity)).tendsto.comp
    tendsto_factorialStirlingSequence

theorem tendsto_log_nat_div_nat :
    Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ))
      atTop (nhds 0) := by
  simpa using!
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
      (by norm_num : (1 : ℝ) ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_log_factorialStirlingSequence_div_nat :
    Tendsto
      (fun k : ℕ => Real.log (Stirling.stirlingSeq k) / (k : ℝ))
      atTop (nhds 0) := by
  convert! tendsto_log_factorialStirlingSequence.mul
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1;
    simp

theorem tendsto_log_two_mul_nat_div_nat :
    Tendsto (fun k : ℕ =>
      Real.log ((2 : ℝ) * (k : ℝ)) / (k : ℝ))
      atTop (nhds 0) := by
  have hsum :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log (2 : ℝ))).add
      tendsto_log_nat_div_nat
  have hsum' :
      Tendsto
        (fun k : ℕ =>
          Real.log (2 : ℝ) / (k : ℝ) +
            Real.log (k : ℝ) / (k : ℝ))
        atTop (nhds 0) := by
    simpa using! hsum
  refine hsum'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [← add_div, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (by exact_mod_cast (Nat.ne_of_gt hk))]

theorem tendsto_log_factorial_div_nat_sub_log_nat :
    Tendsto
      (fun k : ℕ =>
        Real.log (k.factorial : ℝ) / (k : ℝ) - Real.log (k : ℝ))
      atTop (nhds (-1)) := by
  have hlimit :=
    (tendsto_log_factorialStirlingSequence_div_nat.add
      (tendsto_log_two_mul_nat_div_nat.const_mul (1 / 2 : ℝ))).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  have htarget :
      Tendsto
        (fun k : ℕ =>
          Real.log (Stirling.stirlingSeq k) / (k : ℝ) +
            (1 / 2 : ℝ) *
              (Real.log ((2 : ℝ) * (k : ℝ)) / (k : ℝ)) - 1)
        atTop (nhds (-1)) := by
    convert! hlimit using 1; norm_num
  refine htarget.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkreal : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hformula := Stirling.log_stirlingSeq_formula k
  rw [Real.log_div hkreal (Real.exp_ne_zero 1), Real.log_exp]
    at hformula
  have hcomm :
      Real.log ((k : ℝ) * 2) = Real.log (2 * (k : ℝ)) := by
    rw [mul_comm]
  field_simp
  nlinarith [hformula, hcomm]

theorem tendsto_oddDimension_atTop :
    Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
  exact tendsto_atTop_mono
    (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id

theorem tendsto_log_nat_div_oddDimension :
    Tendsto
      (fun k : ℕ => Real.log (k : ℝ) / (2 * (k : ℝ) + 1))
      atTop (nhds 0) := by
  have hproduct := tendsto_log_nat_div_nat.mul
    Stirling.tendsto_self_div_two_mul_self_add_one
  have hlimit :
      Tendsto
        (fun k : ℕ =>
          (Real.log (k : ℝ) / (k : ℝ)) *
            ((k : ℝ) / (2 * (k : ℝ) + 1)))
        atTop (nhds 0) := by
    convert! hproduct using 1; norm_num
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkreal : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  field_simp

theorem tendsto_log_nat_sub_log_oddDimension :
    Tendsto
      (fun k : ℕ =>
        Real.log (k : ℝ) - Real.log (2 * (k : ℝ) + 1))
      atTop (nhds (Real.log (1 / 2 : ℝ))) := by
  have hratio :=
    Stirling.tendsto_self_div_two_mul_self_add_one.log
      (by norm_num : (1 / 2 : ℝ) ≠ 0)
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkreal : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hodd : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  exact Real.log_div hkreal hodd

def normalizedVolumeLog (d : ℕ) : ℝ :=
  Real.log (unitBallVolume d) / (d : ℝ) +
    Real.log (d : ℝ) / 2

theorem normalizedVolumeLog_odd_eq (k : ℕ) (hk : 0 < k) :
    normalizedVolumeLog (2 * k + 1) =
      (k : ℝ) / (2 * (k : ℝ) + 1) * Real.log Real.pi +
      Real.log 2 +
      ((k : ℝ) / (2 * (k : ℝ) + 1)) *
        (Real.log (k.factorial : ℝ) / (k : ℝ) -
          Real.log (k : ℝ)) -
      (Real.log ((2 * k + 1).factorial : ℝ) /
          (2 * (k : ℝ) + 1) -
        Real.log (2 * (k : ℝ) + 1)) +
      ((k : ℝ) / (2 * (k : ℝ) + 1) - (1 / 2 : ℝ)) *
        Real.log (k : ℝ) +
      (1 / 2 : ℝ) *
        (Real.log (k : ℝ) - Real.log (2 * (k : ℝ) + 1)) := by
  have hkreal : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hodd : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hkfactorial : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.factorial_pos k))
  have hoddfactorial : ((2 * k + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.factorial_pos (2 * k + 1)))
  have hpipow : Real.pi ^ k ≠ (0 : ℝ) :=
    pow_ne_zero k Real.pi_ne_zero
  have htwopow : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  unfold normalizedVolumeLog
  rw [unitBallVolume_odd_factorial,
    Real.log_div
      (mul_ne_zero (mul_ne_zero hpipow htwopow) hkfactorial)
      hoddfactorial,
    Real.log_mul (mul_ne_zero hpipow htwopow) hkfactorial,
    Real.log_mul hpipow htwopow,
    Real.log_pow, Real.log_pow]
  push_cast
  field_simp
  ring

theorem tendsto_normalizedVolumeLog_even :
    Tendsto (fun k : ℕ => normalizedVolumeLog (2 * k))
      atTop (nhds ((Real.log (2 * Real.pi) + 1) / 2)) := by
  have hcore :=
    (tendsto_const_nhds
      (x := Real.log (2 * Real.pi) / 2)).sub
      (tendsto_log_factorial_div_nat_sub_log_nat.const_mul
        (1 / 2 : ℝ))
  have hlimit :
      Tendsto
        (fun k : ℕ =>
          Real.log (2 * Real.pi) / 2 -
            (1 / 2 : ℝ) *
              (Real.log (k.factorial : ℝ) / (k : ℝ) -
                Real.log (k : ℝ)))
        atTop (nhds ((Real.log (2 * Real.pi) + 1) / 2)) := by
    convert! hcore using 1; norm_num; ring
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkreal : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hkfactorial : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.factorial_pos k))
  have hpipow : Real.pi ^ k ≠ (0 : ℝ) :=
    pow_ne_zero k Real.pi_ne_zero
  unfold normalizedVolumeLog
  rw [unitBallVolume_even,
    Real.log_div hpipow hkfactorial,
    Real.log_pow,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  push_cast
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hkreal]
  field_simp
  ring

theorem tendsto_odd_halfDimension_log_correction :
    Tendsto
      (fun k : ℕ =>
        ((k : ℝ) / (2 * (k : ℝ) + 1) - (1 / 2 : ℝ)) *
          Real.log (k : ℝ))
      atTop (nhds 0) := by
  have hscaled :=
    tendsto_log_nat_div_oddDimension.const_mul (-1 / 2 : ℝ)
  have hlimit :
      Tendsto
        (fun k : ℕ =>
          (-1 / 2 : ℝ) *
            (Real.log (k : ℝ) / (2 * (k : ℝ) + 1)))
        atTop (nhds 0) := by
    convert! hscaled using 1; norm_num
  refine hlimit.congr' (Filter.Eventually.of_forall ?_)
  intro k
  have hodd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem tendsto_log_oddFactorial_div_oddDimension_sub_log :
    Tendsto
      (fun k : ℕ =>
        Real.log ((2 * k + 1).factorial : ℝ) /
            (2 * (k : ℝ) + 1) -
          Real.log (2 * (k : ℝ) + 1))
      atTop (nhds (-1)) := by
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_mul] using!
    tendsto_log_factorial_div_nat_sub_log_nat.comp
      tendsto_oddDimension_atTop

theorem tendsto_normalizedVolumeLog_odd :
    Tendsto (fun k : ℕ => normalizedVolumeLog (2 * k + 1))
      atTop (nhds ((Real.log (2 * Real.pi) + 1) / 2)) := by
  have hq := Stirling.tendsto_self_div_two_mul_self_add_one
  have hparts :=
    (((((hq.mul_const (Real.log Real.pi)).add
      (tendsto_const_nhds (x := Real.log (2 : ℝ)))).add
      (hq.mul tendsto_log_factorial_div_nat_sub_log_nat)).sub
      tendsto_log_oddFactorial_div_oddDimension_sub_log).add
      tendsto_odd_halfDimension_log_correction).add
      (tendsto_log_nat_sub_log_oddDimension.const_mul (1 / 2 : ℝ))
  have hconstant :
      (1 / 2 : ℝ) * Real.log Real.pi + Real.log 2 +
        (1 / 2 : ℝ) * (-1) - (-1) + 0 +
        (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) =
          (Real.log (2 * Real.pi) + 1) / 2 := by
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
    norm_num
    ring
  have hlimit :
      Tendsto
        (fun k : ℕ =>
          (k : ℝ) / (2 * (k : ℝ) + 1) * Real.log Real.pi +
          Real.log 2 +
          ((k : ℝ) / (2 * (k : ℝ) + 1)) *
            (Real.log (k.factorial : ℝ) / (k : ℝ) -
              Real.log (k : ℝ)) -
          (Real.log ((2 * k + 1).factorial : ℝ) /
              (2 * (k : ℝ) + 1) -
            Real.log (2 * (k : ℝ) + 1)) +
          ((k : ℝ) / (2 * (k : ℝ) + 1) - (1 / 2 : ℝ)) *
            Real.log (k : ℝ) +
          (1 / 2 : ℝ) *
            (Real.log (k : ℝ) - Real.log (2 * (k : ℝ) + 1)))
        atTop (nhds ((Real.log (2 * Real.pi) + 1) / 2)) := by
    simpa only [hconstant] using! hparts
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact (normalizedVolumeLog_odd_eq k hk).symm

theorem tendsto_of_even_and_odd {X : Type*} [TopologicalSpace X]
    {f : ℕ → X} {x : X}
    (heven : Tendsto (fun k : ℕ => f (2 * k)) atTop (nhds x))
    (hodd : Tendsto (fun k : ℕ => f (2 * k + 1)) atTop (nhds x)) :
    Tendsto f atTop (nhds x) := by
  refine Filter.tendsto_iff_forall_eventually_mem.2 ?_
  intro s hs
  obtain ⟨Ne, hNe⟩ :=
    Filter.eventually_atTop.1 (heven.eventually hs)
  obtain ⟨No, hNo⟩ :=
    Filter.eventually_atTop.1 (hodd.eventually hs)
  refine Filter.eventually_atTop.2
    ⟨2 * max Ne No + 1, ?_⟩
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp he
    apply hNe
    omega
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp ho
    apply hNo
    omega

theorem tendsto_normalizedVolumeLog :
    Tendsto normalizedVolumeLog atTop
      (nhds ((Real.log (2 * Real.pi) + 1) / 2)) := by
  exact tendsto_of_even_and_odd tendsto_normalizedVolumeLog_even
    tendsto_normalizedVolumeLog_odd

def normalizedVolumeRoot (d : ℕ) : ℝ :=
  unitBallVolume d ^ ((d : ℝ)⁻¹) * Real.sqrt (d : ℝ)

theorem normalizedVolumeRoot_pos {d : ℕ} (hd : 0 < d) :
    0 < normalizedVolumeRoot d := by
  unfold normalizedVolumeRoot
  exact mul_pos (Real.rpow_pos_of_pos (unitBallVolume_pos d) _)
    (Real.sqrt_pos.2 (by exact_mod_cast hd))

theorem log_normalizedVolumeRoot {d : ℕ} (hd : 0 < d) :
    Real.log (normalizedVolumeRoot d) = normalizedVolumeLog d := by
  unfold normalizedVolumeRoot normalizedVolumeLog
  rw [Real.log_mul
    (Real.rpow_pos_of_pos (unitBallVolume_pos d) _).ne'
    (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne',
    Real.log_rpow (unitBallVolume_pos d),
    Real.log_sqrt (by exact_mod_cast (Nat.zero_le d))]
  ring

theorem exp_normalizedVolumeLog_limit :
    Real.exp ((Real.log (2 * Real.pi) + 1) / 2) =
      Real.sqrt (2 * Real.pi * Real.exp 1) := by
  have hbase : 0 < (2 : ℝ) * Real.pi := by positivity
  have htarget : 0 ≤ (2 : ℝ) * Real.pi * Real.exp 1 := by positivity
  have hsq :
      (Real.exp ((Real.log (2 * Real.pi) + 1) / 2)) ^ 2 =
        2 * Real.pi * Real.exp 1 := by
    calc
      (Real.exp ((Real.log (2 * Real.pi) + 1) / 2)) ^ 2 =
          Real.exp
            (((Real.log (2 * Real.pi) + 1) / 2) +
              ((Real.log (2 * Real.pi) + 1) / 2)) := by
            rw [Real.exp_add]
            ring
      _ = Real.exp (Real.log (2 * Real.pi) + 1) := by
            congr 1
            ring
      _ = 2 * Real.pi * Real.exp 1 := by
            rw [Real.exp_add, Real.exp_log hbase]
  have hroot := Real.sq_sqrt htarget
  nlinarith [Real.exp_pos ((Real.log (2 * Real.pi) + 1) / 2),
    Real.sqrt_nonneg (2 * Real.pi * Real.exp 1)]

theorem tendsto_normalizedVolumeRoot :
    Tendsto normalizedVolumeRoot atTop
      (nhds (Real.sqrt (2 * Real.pi * Real.exp 1))) := by
  have hexp :
      Tendsto (fun d : ℕ => Real.exp (normalizedVolumeLog d)) atTop
        (nhds (Real.exp ((Real.log (2 * Real.pi) + 1) / 2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      tendsto_normalizedVolumeLog
  rw [exp_normalizedVolumeLog_limit] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  rw [← log_normalizedVolumeRoot hd,
    Real.exp_log (normalizedVolumeRoot_pos hd)]

theorem rpow_two_pow_inv_dimension {d : ℕ} (hd : 0 < d) :
    ((2 : ℝ) ^ d) ^ ((d : ℝ)⁻¹) = 2 := by
  have hdreal : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  calc
    ((2 : ℝ) ^ d) ^ ((d : ℝ)⁻¹) =
        ((2 : ℝ) ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) := by
          rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((d : ℝ) * (d : ℝ)⁻¹) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = 2 := by rw [mul_inv_cancel₀ hdreal, Real.rpow_one]

theorem packingGeometricRoot_eq_normalizedVolumeRoot_div_two
    {d : ℕ} (hd : 0 < d) :
    packingGeometricRoot d = normalizedVolumeRoot d / 2 := by
  unfold packingGeometricRoot normalizedVolumeRoot
  rw [Real.div_rpow (unitBallVolume_pos d).le (by positivity),
    rpow_two_pow_inv_dimension hd]
  ring

theorem tendsto_packingGeometricRoot :
    Tendsto packingGeometricRoot atTop
      (nhds (Real.sqrt (2 * Real.pi * Real.exp 1) / 2)) := by
  have hlimit := tendsto_normalizedVolumeRoot.div_const (2 : ℝ)
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  exact (packingGeometricRoot_eq_normalizedVolumeRoot_div_two hd).symm

end

noncomputable section

open Filter Function MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology RealInnerProductSpace Pointwise ContDiff

def radialFlatBumpReal (d : ℕ) (x : Euclidean d) : ℝ :=
  expNegInvGlue (1 - 4 * ‖x‖ ^ 2)

def radialFlatBumpFun (d : ℕ) (x : Euclidean d) : ℂ :=
  (radialFlatBumpReal d x : ℂ)

theorem radialFlatBumpReal_nonneg (d : ℕ) (x : Euclidean d) :
    0 ≤ radialFlatBumpReal d x :=
  expNegInvGlue.nonneg _

theorem radialFlatBumpReal_zero_pos (d : ℕ) :
    0 < radialFlatBumpReal d (0 : Euclidean d) := by
  unfold radialFlatBumpReal
  simpa using! expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1)

theorem support_radialFlatBumpReal (d : ℕ) :
    Function.support (radialFlatBumpReal d) =
      Metric.ball (0 : Euclidean d) (1 / 2 : ℝ) := by
  ext x
  simp only [Function.mem_support, radialFlatBumpReal,
    Metric.mem_ball, dist_zero_right]
  constructor
  · intro hx
    have hpos : 0 < 1 - 4 * ‖x‖ ^ 2 := by
      exact lt_of_not_ge (fun h => hx (expNegInvGlue.zero_of_nonpos h))
    nlinarith [norm_nonneg x]
  · intro hx
    have hpos : 0 < 1 - 4 * ‖x‖ ^ 2 := by
      nlinarith [norm_nonneg x]
    exact (expNegInvGlue.pos_of_pos hpos).ne'

theorem support_radialFlatBumpFun (d : ℕ) :
    Function.support (radialFlatBumpFun d) =
      Metric.ball (0 : Euclidean d) (1 / 2 : ℝ) := by
  rw [← support_radialFlatBumpReal d]
  ext x
  simp [radialFlatBumpFun]

theorem radialFlatBumpFun_contDiff (d : ℕ) :
    ContDiff ℝ ∞ (radialFlatBumpFun d) := by
  change ContDiff ℝ ∞
    (fun x : Euclidean d =>
      Complex.ofRealCLM (expNegInvGlue (1 - 4 * ‖x‖ ^ 2)))
  exact Complex.ofRealCLM.contDiff.comp
    (expNegInvGlue.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))

theorem radialFlatBumpFun_hasCompactSupport (d : ℕ) :
    HasCompactSupport (radialFlatBumpFun d) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euclidean d) (1 / 2 : ℝ))
  rw [support_radialFlatBumpFun]
  exact Metric.ball_subset_closedBall

def radialFlatBump (d : ℕ) : TestFunction d :=
  (radialFlatBumpFun_hasCompactSupport d).toSchwartzMap
    (radialFlatBumpFun_contDiff d)

@[simp] theorem radialFlatBump_apply (d : ℕ) (x : Euclidean d) :
    radialFlatBump d x = (radialFlatBumpReal d x : ℂ) := by
  rfl

theorem radialFlatBump_real (d : ℕ) : IsRealValued (radialFlatBump d) := by
  intro x
  simp

theorem radialFlatBump_radial (d : ℕ) : IsRadial (radialFlatBump d) := by
  intro x y hxy
  simp [radialFlatBumpReal, hxy]

theorem integral_radialFlatBumpReal_pos (d : ℕ) :
    0 < ∫ x : Euclidean d, radialFlatBumpReal d x := by
  apply integral_pos_of_integrable_nonneg_nonzero
    (show Continuous (radialFlatBumpReal d) by
      unfold radialFlatBumpReal
      fun_prop)
  · have hcomplex :
        Integrable (radialFlatBump d : Euclidean d → ℂ) :=
      (radialFlatBump d).integrable
    simpa using! hcomplex.re
  · exact radialFlatBumpReal_nonneg d
  · exact (radialFlatBumpReal_zero_pos d).ne'

theorem IsRadial.fourier {d : ℕ} {f : TestFunction d}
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

theorem fourier_conj_apply_of_real {d : ℕ} (f : TestFunction d)
    (hf : IsRealValued f) (ξ : Euclidean d) :
    starRingEnd ℂ ((𝓕 f : TestFunction d) ξ) =
      ((𝓕 f : TestFunction d) (-ξ)) := by
  change starRingEnd ℂ ((𝓕 (f : Euclidean d → ℂ)) ξ) =
    (𝓕 (f : Euclidean d → ℂ)) (-ξ)
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  have hreal : starRingEnd ℂ (f x) = f x :=
    Complex.conj_eq_iff_im.mpr (hf x)
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_ofNat 2
  simp [smul_eq_mul, map_mul, ← Complex.exp_conj, hreal, htwo]

theorem IsRealValued.fourier_of_radial {d : ℕ} {f : TestFunction d}
    (hf : IsRealValued f) (hrad : IsRadial f) :
    IsRealValued (𝓕 f : TestFunction d) := by
  intro ξ
  apply Complex.conj_eq_iff_im.mp
  rw [fourier_conj_apply_of_real f hf]
  exact hrad.fourier (-ξ) ξ (by simp)

def radialAutocorrelation (d : ℕ) : TestFunction d :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
    (radialFlatBump d) (radialFlatBump d)

theorem fourier_radialAutocorrelation_apply (d : ℕ) (ξ : Euclidean d) :
    ((𝓕 (radialAutocorrelation d) : TestFunction d) ξ) =
      ((𝓕 (radialFlatBump d) : TestFunction d) ξ) ^ 2 := by
  unfold radialAutocorrelation
  rw [SchwartzMap.fourier_convolution]
  simp [pow_two]

theorem fourier_radialFlatBump_real (d : ℕ) :
    IsRealValued (𝓕 (radialFlatBump d) : TestFunction d) :=
  (radialFlatBump_real d).fourier_of_radial (radialFlatBump_radial d)

theorem fourier_radialAutocorrelation_real (d : ℕ) :
    IsRealValued (𝓕 (radialAutocorrelation d) : TestFunction d) := by
  intro ξ
  rw [fourier_radialAutocorrelation_apply]
  simp [pow_two, Complex.mul_im, fourier_radialFlatBump_real d ξ]

theorem fourier_radialAutocorrelation_nonneg (d : ℕ) (ξ : Euclidean d) :
    0 ≤ ((𝓕 (radialAutocorrelation d) : TestFunction d) ξ).re := by
  rw [fourier_radialAutocorrelation_apply]
  simp only [pow_two, Complex.mul_re, fourier_radialFlatBump_real d ξ,
    mul_zero, sub_zero]
  exact mul_self_nonneg _

theorem fourier_radialFlatBump_zero (d : ℕ) :
    ((𝓕 (radialFlatBump d) : TestFunction d) (0 : Euclidean d)) =
      (↑(∫ x : Euclidean d, radialFlatBumpReal d x) : ℂ) := by
  change (𝓕 (radialFlatBump d : Euclidean d → ℂ)) 0 = _
  rw [Real.fourier_eq']
  simpa [radialFlatBump_apply] using!
    (integral_ofReal (𝕜 := ℂ)
      (f := radialFlatBumpReal d)
      (μ := (volume : Measure (Euclidean d))))

theorem fourier_radialAutocorrelation_zero_pos (d : ℕ) :
    0 < ((𝓕 (radialAutocorrelation d) : TestFunction d)
      (0 : Euclidean d)).re := by
  rw [fourier_radialAutocorrelation_apply,
    fourier_radialFlatBump_zero]
  simpa [pow_two, Complex.mul_re] using!
    mul_pos (integral_radialFlatBumpReal_pos d)
      (integral_radialFlatBumpReal_pos d)

theorem support_radialFlatBump (d : ℕ) :
    Function.support (radialFlatBump d : Euclidean d → ℂ) =
      Metric.ball (0 : Euclidean d) (1 / 2 : ℝ) :=
  support_radialFlatBumpFun d

theorem support_radialAutocorrelation_subset (d : ℕ) :
    Function.support (radialAutocorrelation d : Euclidean d → ℂ) ⊆
      Metric.ball (0 : Euclidean d) (1 : ℝ) := by
  have hconv :
      (radialAutocorrelation d : Euclidean d → ℂ) =
        MeasureTheory.convolution
          (radialFlatBump d : Euclidean d → ℂ)
          (radialFlatBump d : Euclidean d → ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext x
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ)
      (radialFlatBump d) (radialFlatBump d) x
  rw [hconv]
  calc
    Function.support
        (MeasureTheory.convolution
          (radialFlatBump d : Euclidean d → ℂ)
          (radialFlatBump d : Euclidean d → ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) volume) ⊆
        Function.support (radialFlatBump d : Euclidean d → ℂ) +
          Function.support (radialFlatBump d : Euclidean d → ℂ) :=
      MeasureTheory.support_convolution_subset
        (ContinuousLinearMap.mul ℂ ℂ)
    _ = Metric.ball (0 : Euclidean d) (1 : ℝ) := by
      rw [support_radialFlatBump]
      rw [ball_add_ball (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num

theorem radialAutocorrelation_outside_eq_zero (d : ℕ)
    (x : Euclidean d) (hx : 1 ≤ ‖x‖) :
    radialAutocorrelation d x = 0 := by
  by_contra hne
  have hsupport : x ∈ Function.support
      (radialAutocorrelation d : Euclidean d → ℂ) := hne
  have hball := support_radialAutocorrelation_subset d hsupport
  have hnorm : ‖x‖ < (1 : ℝ) := by
    simpa [Metric.mem_ball, dist_zero_right] using! hball
  linarith

theorem radialAutocorrelation_real (d : ℕ) :
    IsRealValued (radialAutocorrelation d) := by
  intro x
  rw [radialAutocorrelation, SchwartzMap.convolution_apply,
    MeasureTheory.convolution_def]
  change
    (∫ t : Euclidean d,
      (radialFlatBumpReal d t : ℂ) *
        (radialFlatBumpReal d (x - t) : ℂ)).im = 0
  simp_rw [← Complex.ofReal_mul]
  have hreal :
      (∫ t : Euclidean d,
        (↑(radialFlatBumpReal d t *
          radialFlatBumpReal d (x - t)) : ℂ)) =
        (↑(∫ t : Euclidean d,
          radialFlatBumpReal d t * radialFlatBumpReal d (x - t)) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hreal]
  simp

theorem fourier_radialAutocorrelation_radial (d : ℕ) :
    IsRadial (𝓕 (radialAutocorrelation d) : TestFunction d) := by
  intro x y hxy
  rw [fourier_radialAutocorrelation_apply,
    fourier_radialAutocorrelation_apply]
  rw [(radialFlatBump_radial d).fourier x y hxy]

theorem radialAutocorrelation_radial (d : ℕ) :
    IsRadial (radialAutocorrelation d) := by
  intro x y hxy
  have h := (fourier_radialAutocorrelation_radial d).fourier
    (-x) (-y) (by simpa using! hxy)
  simpa [fourier_sq_apply] using! h

def autocorrelationAdmissible (d : ℕ) : Admissible d where
  function := radialAutocorrelation d
  real := radialAutocorrelation_real d
  radial := radialAutocorrelation_radial d
  fourier_real := fourier_radialAutocorrelation_real d
  fourier_nonneg := fourier_radialAutocorrelation_nonneg d
  fourier_zero_pos := fourier_radialAutocorrelation_zero_pos d
  outside_nonpos := by
    intro x hx
    rw [radialAutocorrelation_outside_eq_zero d x hx]
    simp

theorem admissible_nonempty (d : ℕ) : Nonempty (Admissible d) :=
  ⟨autocorrelationAdmissible d⟩

theorem quotientSet_nonempty (d : ℕ) : (quotientSet d).Nonempty :=
  ⟨quotient (autocorrelationAdmissible d),
    ⟨autocorrelationAdmissible d, rfl⟩⟩

end

noncomputable section

theorem log_criticalPackingBase :
    Real.log criticalPackingBase =
      (1 / 2 : ℝ) * Real.log (Real.exp 1 / (2 * Real.pi)) := by
  unfold criticalPackingBase
  rw [Real.log_sqrt (by positivity)]
  ring

theorem logb_criticalPackingBase :
    Real.logb 2 criticalPackingBase = -criticalBinaryExponent := by
  rw [Real.logb, log_criticalPackingBase]
  unfold criticalBinaryExponent
  rw [Real.logb]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp]
  ring

theorem criticalPackingBase_lt_one : criticalPackingBase < 1 := by
  unfold criticalPackingBase
  have hratio : Real.exp 1 / (2 * Real.pi) < 1 := by
    apply (div_lt_one (by positivity)).2
    nlinarith [Real.exp_one_lt_three, Real.pi_gt_three]
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2
    (by simpa using! hratio)

theorem criticalBinaryExponent_pos : 0 < criticalBinaryExponent := by
  have hlog : Real.logb 2 criticalPackingBase < 0 := by
    exact (Real.logb_neg (by norm_num) criticalPackingBase_pos
      criticalPackingBase_lt_one)
  rw [logb_criticalPackingBase] at hlog
  linarith

end

noncomputable section

open Filter
open scoped Topology

theorem uniformAdmissibleLowerBound_of_signRadius
    (hsign : UniformAntiFourierSignRadius) :
    UniformAdmissibleLowerBound := by
  intro c hc
  by_cases hpositive : 0 < c
  · filter_upwards [hsign c hpositive hc,
      eventually_gt_atTop (0 : ℕ)] with d hno hd
    intro f
    exact normalizedCost_ge_of_no_antiFourierWitness f hd c hno
  · exact Filter.Eventually.of_forall fun d f =>
      (le_of_not_gt hpositive).trans (normalizedCost_nonneg f)

theorem normalizedProgram_eq_quotientInf_root_unconditional (d : ℕ) :
    normalizedProgram d =
      quotientRootMap d (sInf (quotientSet d)) :=
  normalizedProgram_eq_quotientInf_root d (admissible_nonempty d)

theorem quotientInf_nonneg_unconditional (d : ℕ) :
    0 ≤ sInf (quotientSet d) :=
  quotientInf_nonneg d (admissible_nonempty d)

theorem linearProgram_nonneg (d : ℕ) : 0 ≤ linearProgram d := by
  unfold linearProgram
  exact mul_nonneg (geometricFactor_pos d).le
    (quotientInf_nonneg_unconditional d)

theorem linearProgram_root_eq_geometric_mul_normalizedProgram_unconditional
    {d : ℕ} (hd : 0 < d) :
    (linearProgram d) ^ ((d : ℝ)⁻¹) =
      packingGeometricRoot d * normalizedProgram d :=
  linearProgram_root_eq_geometric_mul_normalizedProgram hd
    (admissible_nonempty d)

theorem geometricLimit_mul_criticalRadius :
    (Real.sqrt (2 * Real.pi * Real.exp 1) / 2) *
        criticalRadius = criticalPackingBase := by
  have hleft :
      (Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 =
        2 * Real.pi * Real.exp 1 :=
    Real.sq_sqrt (by positivity)
  have hright :
      (2 * Real.pi * Real.sqrt (Real.exp 1 / (2 * Real.pi))) ^ 2 =
        2 * Real.pi * Real.exp 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have heq :
      Real.sqrt (2 * Real.pi * Real.exp 1) =
        2 * Real.pi * Real.sqrt (Real.exp 1 / (2 * Real.pi)) := by
    have hleft_nonneg : 0 ≤ Real.sqrt (2 * Real.pi * Real.exp 1) :=
      Real.sqrt_nonneg _
    have hright_nonneg :
        0 ≤ 2 * Real.pi * Real.sqrt (Real.exp 1 / (2 * Real.pi)) := by
      positivity
    nlinarith
  unfold criticalRadius criticalPackingBase
  rw [heq]
  field_simp

theorem sharpPackingRoot_of_sharpQuotient
    (hquotient : SharpQuotientAsymptotic) :
    SharpPackingRootAsymptotic := by
  unfold SharpQuotientAsymptotic at hquotient
  unfold SharpPackingRootAsymptotic
  have hproduct := tendsto_packingGeometricRoot.mul hquotient
  rw [geometricLimit_mul_criticalRadius] at hproduct
  refine hproduct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  exact
    (linearProgram_root_eq_geometric_mul_normalizedProgram_unconditional
      hd).symm

theorem eventually_linearProgram_pos_of_sharpQuotient
    (hquotient : SharpQuotientAsymptotic) :
    ∀ᶠ d : ℕ in atTop, 0 < linearProgram d := by
  have hnorm : ∀ᶠ d : ℕ in atTop, 0 < normalizedProgram d :=
    hquotient.eventually (Ioi_mem_nhds criticalRadius_pos)
  filter_upwards [hnorm, eventually_gt_atTop (0 : ℕ)] with d hpositive hd
  have hnonneg := quotientInf_nonneg_unconditional d
  have hinf : 0 < sInf (quotientSet d) := by
    by_contra hnot
    have hzero : sInf (quotientSet d) = 0 :=
      le_antisymm (le_of_not_gt hnot) hnonneg
    rw [normalizedProgram_eq_quotientInf_root_unconditional d,
      hzero] at hpositive
    have hdreal : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hd)
    simp [quotientRootMap, hdreal] at hpositive
  unfold linearProgram
  exact mul_pos (geometricFactor_pos d) hinf

theorem sharpLog_of_sharpQuotient
    (hquotient : SharpQuotientAsymptotic) :
    SharpLogAsymptotic := by
  have hroot := sharpPackingRoot_of_sharpQuotient hquotient
  unfold SharpPackingRootAsymptotic at hroot
  have hlogs := hroot.log criticalPackingBase_pos.ne'
  rw [log_criticalPackingBase] at hlogs
  unfold SharpLogAsymptotic
  refine hlogs.congr' ?_
  filter_upwards [eventually_linearProgram_pos_of_sharpQuotient hquotient]
    with d hd
  rw [Real.log_rpow hd]
  ring

def SharpBinaryLogAsymptotic : Prop :=
  Tendsto
    (fun d : ℕ => Real.logb 2 (linearProgram d) / (d : ℝ))
    atTop (nhds (-criticalBinaryExponent))

theorem sharpBinaryLog_of_sharpQuotient
    (hquotient : SharpQuotientAsymptotic) :
    SharpBinaryLogAsymptotic := by
  have hnatural := sharpLog_of_sharpQuotient hquotient
  unfold SharpLogAsymptotic at hnatural
  have hscaled := hnatural.div_const (Real.log 2)
  have hconstant :
      ((1 / 2 : ℝ) * Real.log (Real.exp 1 / (2 * Real.pi))) /
          Real.log 2 = -criticalBinaryExponent := by
    calc
      _ = Real.log criticalPackingBase / Real.log 2 := by
        rw [log_criticalPackingBase]
      _ = Real.logb 2 criticalPackingBase := by
        rfl
      _ = -criticalBinaryExponent := logb_criticalPackingBase
  rw [hconstant] at hscaled
  unfold SharpBinaryLogAsymptotic
  refine hscaled.congr' (Filter.Eventually.of_forall ?_)
  intro d
  change
    (Real.log (linearProgram d) / (d : ℝ)) / Real.log 2 =
      (Real.log (linearProgram d) / Real.log 2) / (d : ℝ)
  ring

theorem sharpAsymptotics_of_uniform_lower_and_ordered_upper
    (hlower : UniformAdmissibleLowerBound)
    (construction : OrderedEpsilonUpperConstruction) :
    SharpQuotientAsymptotic ∧ SharpPackingRootAsymptotic ∧
      SharpLogAsymptotic ∧ SharpBinaryLogAsymptotic := by
  have hquotient :=
    sharpQuotient_of_uniform_lower_and_ordered_upper hlower construction
  exact ⟨hquotient, sharpPackingRoot_of_sharpQuotient hquotient,
    sharpLog_of_sharpQuotient hquotient,
    sharpBinaryLog_of_sharpQuotient hquotient⟩

theorem sharpAsymptotics_of_signRadius_and_ordered_upper
    (hsign : UniformAntiFourierSignRadius)
    (construction : OrderedEpsilonUpperConstruction) :
    SharpQuotientAsymptotic ∧ SharpPackingRootAsymptotic ∧
      SharpLogAsymptotic ∧ SharpBinaryLogAsymptotic :=
  sharpAsymptotics_of_uniform_lower_and_ordered_upper
    (uniformAdmissibleLowerBound_of_signRadius hsign) construction

theorem saddleSourceSchwartzRealization :
    SaddleSourceSchwartzRealization := by
  intro ε hε horder d hd
  refine ⟨minusSaddleSchwartz hε hd horder,
    plusSaddleSchwartz hε hd horder, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    rfl

noncomputable def saddleOrderedUpperConstruction_of_sourceSigns
    (hsigns : SaddleSourceEventualSigns) :
    OrderedEpsilonUpperConstruction :=
  saddleOrderedUpperConstruction
    saddleSourceSchwartzRealization hsigns

theorem sharpAsymptotics_of_saddleSourceEventualSigns
    (hsigns : SaddleSourceEventualSigns) :
    SharpQuotientAsymptotic ∧ SharpPackingRootAsymptotic ∧
      SharpLogAsymptotic ∧ SharpBinaryLogAsymptotic :=
  sharpAsymptotics_of_signRadius_and_ordered_upper
    uniformAntiFourierSignRadius
    (saddleOrderedUpperConstruction_of_sourceSigns hsigns)

end

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology

theorem eventually_plusSaddleProfile_nonneg_on_star :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ r : ℝ, 0 ≤ r → r ≤ saddleSmallRadiusStar ε d →
          0 ≤ (plusSaddleProfile ε ((d : ℝ) / 2) r).re := by
  filter_upwards [eventually_plusSaddleProfile_re_pos_on_star]
    with ε hε
  filter_upwards [hε] with d hd
  intro r hr hstar
  exact (hd r hr hstar).le

theorem plusSaddleProfile_re_pos_at_sourceSaddle_of_gaussian_error
    {ε : ℝ} {d : ℕ} {u : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hV : 0 < saddleSourceGaussianVariance ε ((d : ℝ) / 2) u)
    (herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredPlusIntegrand ε ((d : ℝ) / 2) u
            (saddleLogRadius ε d u) T) -
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand ε ((d : ℝ) / 2) u T)‖ <
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand ε ((d : ℝ) / 2) u T).re) :
    0 < (plusSaddleProfile ε ((d : ℝ) / 2)
      (Real.exp (saddleLogRadius ε d u))).re := by
  have hℓ : 0 < (d : ℝ) / 2 := by positivity
  exact plusSaddleProfile_exp_re_pos_of_gaussian_error
    hε hℓ hu horder hV herror

theorem minusSaddleProfile_re_neg_at_sourceSaddle_of_gaussian_error
    {ε : ℝ} {d : ℕ} {u : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hu : -1 < u)
    (horder : shortCutoff ε ≤ shortEndpoint ε)
    (hV : 0 < saddleSourceGaussianVariance ε ((d : ℝ) / 2) u)
    (herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredMinusIntegrand ε ((d : ℝ) / 2) u
            (saddleLogRadius ε d u) T) -
        (∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand ε ((d : ℝ) / 2) u T)‖ <
        -(∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand ε ((d : ℝ) / 2) u T).re) :
    (minusSaddleProfile ε ((d : ℝ) / 2)
      (Real.exp (saddleLogRadius ε d u))).re < 0 := by
  have hℓ : 0 < (d : ℝ) / 2 := by positivity
  exact minusSaddleProfile_exp_re_neg_of_gaussian_error
    hε hℓ hu horder hV herror

theorem saddleSourceGaussianPlusIntegrand_integral_re_eq_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hu : -1 < u) :
    (∫ T : ℝ, saddleSourceGaussianPlusIntegrand ε ℓ u T).re =
      ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ *
        (∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T) := by
  have hvalue : 0 < beta ε + (1 - u) ^ 2 * (1 + u) := by
    have h := plusPolynomial_imaginary_re_pos hε hu
    rw [plusPolynomial_imaginary, Complex.ofReal_re] at h
    exact h
  rw [saddleSourceGaussianPlusIntegrand_integral,
    saddleSourceGaussianKernel_integral,
    plusPolynomial_imaginary]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hvalue]
  ring

theorem saddleSourceGaussianMinusIntegrand_neg_integral_re_eq_norm
    {ε ℓ u : ℝ}
    (hε : 0 < ε) (hu : 1 + ε / 4 ≤ u) :
    -(∫ T : ℝ, saddleSourceGaussianMinusIntegrand ε ℓ u T).re =
      ‖minusPolynomial ε (Complex.I * (u : ℂ))‖ *
        (∫ T : ℝ, saddleSourceGaussianKernel ε ℓ u T) := by
  have hvalue : beta ε + (1 - u) * (1 + u) ^ 2 < 0 := by
    have h := minusPolynomial_imaginary_re_neg hε hu
    rw [minusPolynomial_imaginary, Complex.ofReal_re] at h
    exact h
  rw [saddleSourceGaussianMinusIntegrand_integral,
    saddleSourceGaussianKernel_integral,
    minusPolynomial_imaginary]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg hvalue]
  ring

theorem saddleSmallRadiusStarOrdinate_sourceScale
    {d : ℕ} (hd : 0 < d) (ε : ℝ)
    {u : ℝ}
    (hu : saddleSmallRadiusStarOrdinate ε d ≤ u) :
    Real.log ((d : ℝ) / 2) / 4 ≤
      ((d : ℝ) / 2) * (1 + u) := by
  let ℓ : ℝ := (d : ℝ) / 2
  have hℓ : 0 < ℓ := by
    try dsimp [ℓ]
    positivity
  have hstar :
      ℓ * (1 + saddleSmallRadiusStarOrdinate ε d) =
        Real.log ℓ / 4 := by
    unfold saddleSmallRadiusStarOrdinate
    try dsimp [ℓ]
    field_simp [hℓ.ne']
    ring
  change Real.log ℓ / 4 ≤ ℓ * (1 + u)
  rw [← hstar]
  apply mul_le_mul_of_nonneg_left _ hℓ.le
  linarith

theorem saddleSource_positiveOrdinate_sourceScale
    {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : 1 ≤ u) :
    Real.log ℓ / 4 ≤ ℓ * (1 + u) := by
  have hlog := Real.log_le_sub_one_of_pos hℓ
  have hproduct :=
    mul_nonneg hℓ.le (sub_nonneg.mpr hu)
  nlinarith

theorem eventually_plusSaddleProfile_re_pos_at_firstBranchSaddles :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ u : ℝ,
          saddleSmallRadiusStarOrdinate ε d ≤ u →
            u ≤ 1 + ε / 2 →
              0 < (plusSaddleProfile ε ((d : ℝ) / 2)
                (Real.exp (saddleLogRadius ε d u))).re := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_saddleSourceGaussianVariance_firstBranch_pos,
    eventually_saddleSourceFirstBranch_fullGaussianErrors]
    with ε hε horder hvariance hfull
  change 0 < ε at hε
  have hdimension :=
    tendsto_saddleResidue_dimension_half.eventually hfull
  filter_upwards [hdimension,
    eventually_saddleSmallRadiusStarOrdinate_gt_neg_one ε,
    eventually_gt_atTop (0 : ℕ)]
    with d hdimen hstar hd
  intro u hu hupper
  have hulower : -1 < u := hstar.trans_le hu
  have hℓ : 0 < (d : ℝ) / 2 := by positivity
  have hscale := saddleSmallRadiusStarOrdinate_sourceScale hd ε hu
  have herr := (hdimen u hulower hupper hscale).1
  have hV := hvariance ((d : ℝ) / 2) hℓ u hulower hupper
  have herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredPlusIntegrand ε ((d : ℝ) / 2) u
            (saddleLogRadius ε d u) T) -
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand ε ((d : ℝ) / 2) u T)‖ <
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand
            ε ((d : ℝ) / 2) u T).re := by
    rw [saddleSourceGaussianPlusIntegrand_integral_re_eq_norm
      hε hulower]
    simpa [saddleSourceStationaryLogRadius_eq_saddleLogRadius] using! herr
  exact plusSaddleProfile_re_pos_at_sourceSaddle_of_gaussian_error
    hε hd hulower horder hV herror

theorem eventually_minusSaddleProfile_re_neg_at_firstBranchSaddles :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ u : ℝ,
          1 + ε / 4 ≤ u →
            u ≤ 1 + ε / 2 →
              (minusSaddleProfile ε ((d : ℝ) / 2)
                (Real.exp (saddleLogRadius ε d u))).re < 0 := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_saddleSourceGaussianVariance_firstBranch_pos,
    eventually_saddleSourceFirstBranch_fullGaussianErrors]
    with ε hε horder hvariance hfull
  change 0 < ε at hε
  have hdimension :=
    tendsto_saddleResidue_dimension_half.eventually hfull
  filter_upwards [hdimension,
    eventually_gt_atTop (0 : ℕ)] with d hdimen hd
  intro u hulower hupper
  have hℓ : 0 < (d : ℝ) / 2 := by positivity
  have hu : -1 < u := by linarith
  have huone : 1 ≤ u := by linarith
  have hscale := saddleSource_positiveOrdinate_sourceScale hℓ huone
  have herr := (hdimen u hu hupper hscale).2 hulower
  have hV := hvariance ((d : ℝ) / 2) hℓ u hu hupper
  have herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredMinusIntegrand ε ((d : ℝ) / 2) u
            (saddleLogRadius ε d u) T) -
        (∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand ε ((d : ℝ) / 2) u T)‖ <
        -(∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand
            ε ((d : ℝ) / 2) u T).re := by
    rw [saddleSourceGaussianMinusIntegrand_neg_integral_re_eq_norm
      hε hulower]
    simpa [saddleSourceStationaryLogRadius_eq_saddleLogRadius] using! herr
  exact minusSaddleProfile_re_neg_at_sourceSaddle_of_gaussian_error
    hε hd hu horder hV herror

theorem eventually_plusSaddleProfile_re_pos_at_secondBranchSaddles :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ u : ℝ, 1 + ε / 2 ≤ u →
          0 < (plusSaddleProfile ε ((d : ℝ) / 2)
            (Real.exp (saddleLogRadius ε d u))).re := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_saddleSourceGaussianVariance_secondBranch_pos,
    eventually_saddleSourceSecondBranch_fullGaussianErrors]
    with ε hε horder hvariance hfull
  change 0 < ε at hε
  have hdimension :=
    tendsto_saddleResidue_dimension_half.eventually hfull
  filter_upwards [hdimension,
    eventually_gt_atTop (0 : ℕ)] with d hdimen hd
  intro u hu
  let δ : ℝ := u - 1
  have hδ : ε / 2 ≤ δ := by
    try dsimp [δ]
    linarith
  have hidentity : 1 + δ = u := by
    try dsimp [δ]
    ring
  have hulower : -1 < u := by linarith
  have hℓ : 0 < (d : ℝ) / 2 := by positivity
  have hV : 0 <
      saddleSourceGaussianVariance ε ((d : ℝ) / 2) u := by
    simpa only [hidentity] using!
      hvariance ((d : ℝ) / 2) hℓ δ hδ
  have herr := (hdimen δ hδ).1
  rw [hidentity] at herr
  have herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredPlusIntegrand ε ((d : ℝ) / 2) u
            (saddleLogRadius ε d u) T) -
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand ε ((d : ℝ) / 2) u T)‖ <
        (∫ T : ℝ,
          saddleSourceGaussianPlusIntegrand
            ε ((d : ℝ) / 2) u T).re := by
    rw [saddleSourceGaussianPlusIntegrand_integral_re_eq_norm
      hε hulower]
    simpa [saddleSourceStationaryLogRadius_eq_saddleLogRadius] using! herr
  exact plusSaddleProfile_re_pos_at_sourceSaddle_of_gaussian_error
    hε hd hulower horder hV herror

theorem eventually_minusSaddleProfile_re_neg_at_secondBranchSaddles :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ u : ℝ, 1 + ε / 2 ≤ u →
          (minusSaddleProfile ε ((d : ℝ) / 2)
            (Real.exp (saddleLogRadius ε d u))).re < 0 := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_upper_shortCutoff_le_shortEndpoint,
    eventually_saddleSourceGaussianVariance_secondBranch_pos,
    eventually_saddleSourceSecondBranch_fullGaussianErrors]
    with ε hε horder hvariance hfull
  change 0 < ε at hε
  have hdimension :=
    tendsto_saddleResidue_dimension_half.eventually hfull
  filter_upwards [hdimension,
    eventually_gt_atTop (0 : ℕ)] with d hdimen hd
  intro u hu
  let δ : ℝ := u - 1
  have hδ : ε / 2 ≤ δ := by
    try dsimp [δ]
    linarith
  have hidentity : 1 + δ = u := by
    try dsimp [δ]
    ring
  have hulower : -1 < u := by linarith
  have huminus : 1 + ε / 4 ≤ u := by linarith
  have hℓ : 0 < (d : ℝ) / 2 := by positivity
  have hV : 0 <
      saddleSourceGaussianVariance ε ((d : ℝ) / 2) u := by
    simpa only [hidentity] using!
      hvariance ((d : ℝ) / 2) hℓ δ hδ
  have herr := (hdimen δ hδ).2
  rw [hidentity] at herr
  have herror :
      ‖(∫ T : ℝ,
          saddleSourceCenteredMinusIntegrand ε ((d : ℝ) / 2) u
            (saddleLogRadius ε d u) T) -
        (∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand ε ((d : ℝ) / 2) u T)‖ <
        -(∫ T : ℝ,
          saddleSourceGaussianMinusIntegrand
            ε ((d : ℝ) / 2) u T).re := by
    rw [saddleSourceGaussianMinusIntegrand_neg_integral_re_eq_norm
      hε huminus]
    simpa [saddleSourceStationaryLogRadius_eq_saddleLogRadius] using! herr
  exact minusSaddleProfile_re_neg_at_sourceSaddle_of_gaussian_error
    hε hd hulower horder hV herror

theorem eventually_plusSaddleProfile_nonneg_of_star :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ r : ℝ,
          saddleSmallRadiusStar ε d ≤ r →
            0 ≤ (plusSaddleProfile ε ((d : ℝ) / 2) r).re := by
  filter_upwards [eventually_saddleSmallRadiusStar_log_coverage,
    eventually_plusSaddleProfile_re_pos_at_firstBranchSaddles,
    eventually_plusSaddleProfile_re_pos_at_secondBranchSaddles]
    with ε hcoverage hfirst hsecond
  filter_upwards [hcoverage, hfirst, hsecond]
    with d hcoverage_d hfirst_d hsecond_d
  intro r hr
  obtain ⟨u, hu, hlog⟩ := hcoverage_d r hr
  have hrpos : 0 < r :=
    (saddleSmallRadiusStar_pos ε d).trans_le hr
  have hexp : Real.exp (saddleLogRadius ε d u) = r := by
    rw [hlog, Real.exp_log hrpos]
  by_cases hbranch : u ≤ 1 + ε / 2
  · have h := hfirst_d u hu hbranch
    rw [hexp] at h
    exact h.le
  · have hupper : 1 + ε / 2 ≤ u :=
      (lt_of_not_ge hbranch).le
    have h := hsecond_d u hupper
    rw [hexp] at h
    exact h.le

theorem eventually_minusSaddleProfile_nonpos_of_sourceRadius :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ d : ℕ in atTop,
        ∀ r : ℝ,
          saddleSourceRadius ε d ≤ r →
            (minusSaddleProfile ε ((d : ℝ) / 2) r).re ≤ 0 := by
  filter_upwards [eventually_saddleSourceRadius_log_coverage,
    eventually_minusSaddleProfile_re_neg_at_firstBranchSaddles,
    eventually_minusSaddleProfile_re_neg_at_secondBranchSaddles]
    with ε hcoverage hfirst hsecond
  filter_upwards [hfirst, hsecond,
    eventually_gt_atTop (0 : ℕ)] with d hfirst_d hsecond_d hd
  intro r hr
  obtain ⟨u, hu, hlog⟩ := hcoverage d hd r hr
  have hrpos : 0 < r :=
    (saddleSourceRadius_pos ε d).trans_le hr
  have hexp : Real.exp (saddleLogRadius ε d u) = r := by
    rw [hlog, Real.exp_log hrpos]
  by_cases hbranch : u ≤ 1 + ε / 2
  · have h := hfirst_d u hu hbranch
    rw [hexp] at h
    exact h.le
  · have hupper : 1 + ε / 2 ≤ u :=
      (lt_of_not_ge hbranch).le
    have h := hsecond_d u hupper
    rw [hexp] at h
    exact h.le

theorem saddleSourceEventualSigns : SaddleSourceEventualSigns := by
  unfold SaddleSourceEventualSigns
  filter_upwards [eventually_plusSaddleProfile_nonneg_on_star,
    eventually_plusSaddleProfile_nonneg_of_star,
    eventually_minusSaddleProfile_nonpos_of_sourceRadius]
    with ε hsmall hlarge hminus
  filter_upwards [hsmall, hlarge, hminus]
    with d hsmall_d hlarge_d hminus_d
  constructor
  · intro x
    change 0 ≤ (plusSaddleProfile ε ((d : ℝ) / 2) ‖x‖).re
    rcases le_total ‖x‖ (saddleSmallRadiusStar ε d) with hx | hx
    · exact hsmall_d ‖x‖ (norm_nonneg x) hx
    · exact hlarge_d ‖x‖ hx
  · intro x hx
    change (minusSaddleProfile ε ((d : ℝ) / 2) ‖x‖).re ≤ 0
    exact hminus_d ‖x‖ hx

theorem sharpAsymptotics :
    SharpQuotientAsymptotic ∧ SharpPackingRootAsymptotic ∧
      SharpLogAsymptotic ∧ SharpBinaryLogAsymptotic :=
  sharpAsymptotics_of_saddleSourceEventualSigns saddleSourceEventualSigns

theorem sharpQuotientAsymptotic : SharpQuotientAsymptotic :=
  sharpAsymptotics.1

theorem sharpPackingRootAsymptotic : SharpPackingRootAsymptotic :=
  sharpAsymptotics.2.1

#print axioms sharpPackingRootAsymptotic

end
end CohnElkies

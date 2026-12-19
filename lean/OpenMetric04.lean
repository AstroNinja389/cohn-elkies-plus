/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 50079–53048.
-/
import OpenMetric03

set_option maxHeartbeats 800000

namespace MetricCodes
namespace Spherical

noncomputable section

open scoped BigOperators

namespace HigherChannel

def FiniteInterlacing {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ) : Prop :=
  2 * r + 4 ≤ n ∧
    ∀ m : Fin r, mu m ≤ lam m.castSucc ∧ lam m.succ ≤ mu m

def ambientShift {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (ℓ : Fin (r + 1)) : ℝ :=
  (lam ℓ : ℝ) + (n : ℝ) / 2 - ((ℓ.val : ℝ) + 1)

def stabilizerShift {r : ℕ} (n : ℕ) (mu : Fin r → ℕ)
    (m : Fin r) : ℝ :=
  (mu m : ℝ) + ((n : ℝ) - 1) / 2 - ((m.val : ℝ) + 1)

def wallShift (n r : ℕ) : ℝ :=
  (n : ℝ) / 2 - (r : ℝ) - 1

theorem FiniteInterlacing.wallShift_pos {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) : 0 < wallShift n r := by
  have hn : (2 * r + 4 : ℝ) ≤ n := by exact_mod_cast h.1
  unfold wallShift
  linarith

theorem FiniteInterlacing.one_le_wallShift {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) : 1 ≤ wallShift n r := by
  have hn : (2 * r + 4 : ℝ) ≤ n := by exact_mod_cast h.1
  unfold wallShift
  linarith

theorem FiniteInterlacing.ambientShift_succ_add_one_le {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    ambientShift n lam m.succ + 1 ≤ ambientShift n lam m.castSucc := by
  have hweight : lam m.succ ≤ lam m.castSucc := (h.2 m).2.trans (h.2 m).1
  have hweight' : (lam m.succ : ℝ) ≤ lam m.castSucc := by exact_mod_cast hweight
  unfold ambientShift
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  linarith

theorem FiniteInterlacing.ambientShift_strictAnti {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) :
    StrictAnti (ambientShift n lam) := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro m
  linarith [h.ambientShift_succ_add_one_le m]

theorem ambientShift_last {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    ambientShift n lam (Fin.last r) =
      (lam (Fin.last r) : ℝ) + wallShift n r := by
  simp [ambientShift, wallShift]
  ring

theorem FiniteInterlacing.ambientShift_pos {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    0 < ambientShift n lam ℓ := by
  have hlast : 0 < ambientShift n lam (Fin.last r) := by
    rw [ambientShift_last]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h.wallShift_pos
  exact hlast.trans_le
    (h.ambientShift_strictAnti.antitone ℓ.le_last)

theorem FiniteInterlacing.wallShift_le_ambientShift {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    wallShift n r ≤ ambientShift n lam ℓ := by
  have hlast : wallShift n r ≤ ambientShift n lam (Fin.last r) := by
    rw [ambientShift_last]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact hlast.trans (h.ambientShift_strictAnti.antitone ℓ.le_last)

theorem FiniteInterlacing.ambientShift_castSucc_ge {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    stabilizerShift n mu m + 1 / 2 ≤
      ambientShift n lam m.castSucc := by
  have hweight : (mu m : ℝ) ≤ lam m.castSucc := by exact_mod_cast (h.2 m).1
  unfold ambientShift stabilizerShift
  simp only [Fin.val_castSucc]
  linarith

theorem FiniteInterlacing.stabilizerShift_ge_succ {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    ambientShift n lam m.succ + 1 / 2 ≤ stabilizerShift n mu m := by
  have hweight : (lam m.succ : ℝ) ≤ mu m := by exact_mod_cast (h.2 m).2
  unfold ambientShift stabilizerShift
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  linarith

theorem FiniteInterlacing.stabilizerShift_pos {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    0 < stabilizerShift n mu m := by
  have ha := h.ambientShift_pos m.succ
  linarith [h.stabilizerShift_ge_succ m]

def activeDenominator {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) : ℝ :=
  2 * L ℓ * ∏ q : Fin r,
    (L ℓ ^ 2 - L (ℓ.succAbove q) ^ 2)

def plusProbability {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (ℓ : Fin (r + 1)) : ℝ :=
  ((ambientShift n lam ℓ + wallShift n r) *
    ∏ m : Fin r,
      ((ambientShift n lam ℓ + 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2)) /
      activeDenominator (ambientShift n lam) ℓ

def minusProbability {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (ℓ : Fin (r + 1)) : ℝ :=
  ((ambientShift n lam ℓ - wallShift n r) *
    ∏ m : Fin r,
      ((ambientShift n lam ℓ - 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2)) /
      activeDenominator (ambientShift n lam) ℓ

theorem FiniteInterlacing.activeDenominator_ne_zero {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    activeDenominator (ambientShift n lam) ℓ ≠ 0 := by
  unfold activeDenominator
  apply mul_ne_zero
  · exact mul_ne_zero (by norm_num) (h.ambientShift_pos ℓ).ne'
  · apply Finset.prod_ne_zero_iff.mpr
    intro q _
    apply sub_ne_zero.mpr
    intro heq
    have hpos := h.ambientShift_pos ℓ
    have hpos' := h.ambientShift_pos (ℓ.succAbove q)
    have hsame : ambientShift n lam ℓ =
        ambientShift n lam (ℓ.succAbove q) := by nlinarith
    exact (Fin.ne_succAbove ℓ q)
      (h.ambientShift_strictAnti.injective hsame)

theorem FiniteInterlacing.plusFactor_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (ℓ : Fin (r + 1)) (m : Fin r) :
    0 ≤ ((ambientShift n lam ℓ + 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2) /
      (ambientShift n lam ℓ ^ 2 -
        ambientShift n lam (ℓ.succAbove m) ^ 2) := by
  by_cases hm : m.castSucc < ℓ
  · rw [Fin.succAbove_of_castSucc_lt ℓ m hm]
    have hindex : m.succ ≤ ℓ := Fin.castSucc_lt_iff_succ_le.mp hm
    have hL : ambientShift n lam ℓ ≤ ambientShift n lam m.succ :=
      h.ambientShift_strictAnti.antitone hindex
    have hupper : ambientShift n lam ℓ + 1 / 2 ≤ stabilizerShift n mu m := by
      linarith [h.stabilizerShift_ge_succ m]
    have hnonneg : 0 ≤ ambientShift n lam ℓ + 1 / 2 := by
      linarith [h.ambientShift_pos ℓ]
    have hnum :
        (ambientShift n lam ℓ + 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 ≤ 0 := by
      linarith [(sq_le_sq₀ hnonneg (h.stabilizerShift_pos m).le).2 hupper]
    have hlt : ambientShift n lam ℓ < ambientShift n lam m.castSucc :=
      h.ambientShift_strictAnti hm
    have hden : ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.castSucc ^ 2 < 0 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.castSucc]
    exact div_nonneg_of_nonpos hnum hden.le
  · have hm' : ℓ ≤ m.castSucc := le_of_not_gt hm
    rw [Fin.succAbove_of_le_castSucc ℓ m hm']
    have hL : ambientShift n lam m.castSucc ≤ ambientShift n lam ℓ :=
      h.ambientShift_strictAnti.antitone hm'
    have hlower : stabilizerShift n mu m ≤ ambientShift n lam ℓ + 1 / 2 := by
      linarith [h.ambientShift_castSucc_ge m]
    have hnum : 0 ≤
        (ambientShift n lam ℓ + 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 := by
      have hnonneg : 0 ≤ ambientShift n lam ℓ + 1 / 2 := by
        linarith [h.ambientShift_pos ℓ]
      linarith [(sq_le_sq₀ (h.stabilizerShift_pos m).le hnonneg).2 hlower]
    have hlt : ambientShift n lam m.succ < ambientShift n lam ℓ :=
      h.ambientShift_strictAnti (Fin.le_castSucc_iff.mp hm')
    have hden : 0 ≤ ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.succ ^ 2 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.succ]
    exact div_nonneg hnum hden

theorem FiniteInterlacing.minusFactor_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (ℓ : Fin (r + 1)) (m : Fin r) :
    0 ≤ ((ambientShift n lam ℓ - 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2) /
      (ambientShift n lam ℓ ^ 2 -
        ambientShift n lam (ℓ.succAbove m) ^ 2) := by
  have hhalf : 0 ≤ ambientShift n lam ℓ - 1 / 2 := by
    linarith [h.one_le_wallShift, h.wallShift_le_ambientShift ℓ]
  by_cases hm : m.castSucc < ℓ
  · rw [Fin.succAbove_of_castSucc_lt ℓ m hm]
    have hindex : m.succ ≤ ℓ := Fin.castSucc_lt_iff_succ_le.mp hm
    have hL : ambientShift n lam ℓ ≤ ambientShift n lam m.succ :=
      h.ambientShift_strictAnti.antitone hindex
    have hupper : ambientShift n lam ℓ - 1 / 2 ≤ stabilizerShift n mu m := by
      linarith [h.stabilizerShift_ge_succ m]
    have hnum :
        (ambientShift n lam ℓ - 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 ≤ 0 := by
      linarith [(sq_le_sq₀ hhalf (h.stabilizerShift_pos m).le).2 hupper]
    have hlt : ambientShift n lam ℓ < ambientShift n lam m.castSucc :=
      h.ambientShift_strictAnti hm
    have hden : ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.castSucc ^ 2 < 0 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.castSucc]
    exact div_nonneg_of_nonpos hnum hden.le
  · have hm' : ℓ ≤ m.castSucc := le_of_not_gt hm
    rw [Fin.succAbove_of_le_castSucc ℓ m hm']
    have hL : ambientShift n lam m.castSucc ≤ ambientShift n lam ℓ :=
      h.ambientShift_strictAnti.antitone hm'
    have hlower : stabilizerShift n mu m ≤ ambientShift n lam ℓ - 1 / 2 := by
      linarith [h.ambientShift_castSucc_ge m]
    have hnum : 0 ≤
        (ambientShift n lam ℓ - 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 := by
      linarith [(sq_le_sq₀ (h.stabilizerShift_pos m).le hhalf).2 hlower]
    have hlt : ambientShift n lam m.succ < ambientShift n lam ℓ :=
      h.ambientShift_strictAnti (Fin.le_castSucc_iff.mp hm')
    have hden : 0 ≤ ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.succ ^ 2 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.succ]
    exact div_nonneg hnum hden

theorem FiniteInterlacing.plusProbability_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    0 ≤ plusProbability n lam mu ℓ := by
  unfold plusProbability activeDenominator
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
  exact mul_nonneg
    (div_nonneg (by linarith [h.ambientShift_pos ℓ, h.wallShift_pos])
      (mul_pos (by norm_num) (h.ambientShift_pos ℓ)).le)
    (Finset.prod_nonneg fun m _ => h.plusFactor_nonneg ℓ m)

theorem FiniteInterlacing.minusProbability_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    0 ≤ minusProbability n lam mu ℓ := by
  unfold minusProbability activeDenominator
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
  exact mul_nonneg
    (div_nonneg (by linarith [h.wallShift_le_ambientShift ℓ])
      (mul_pos (by norm_num) (h.ambientShift_pos ℓ)).le)
    (Finset.prod_nonneg fun m _ => h.minusFactor_nonneg ℓ m)

def signedNode {r : ℕ} (L : Fin (r + 1) → ℝ)
    (z : Fin (r + 1) × Bool) : ℝ :=
  if z.2 then L z.1 else -L z.1

theorem signedNode_injective {r : ℕ}
    {L : Fin (r + 1) → ℝ}
    (hpos : ∀ ℓ, 0 < L ℓ) (hinj : Function.Injective L) :
    Function.Injective (signedNode L) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  cases a <;> cases b <;>
    simp only [signedNode, Bool.false_eq_true, if_false, if_true] at heq
  · exact Prod.ext (hinj (neg_injective heq)) rfl
  · exfalso
    linarith [hpos i, hpos j]
  · exfalso
    linarith [hpos i, hpos j]
  · exact Prod.ext (hinj heq) rfl

def channelNumeratorPolynomial {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C rho) *
    ∏ m : Fin r,
      ((Polynomial.X + Polynomial.C (1 / 2 - M m)) *
        (Polynomial.X + Polynomial.C (1 / 2 + M m)))

theorem channelNumeratorPolynomial_eval_pos {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) (t : ℝ) :
    (channelNumeratorPolynomial rho M).eval t =
      (t + rho) * ∏ m : Fin r, ((t + 1 / 2) ^ 2 - M m ^ 2) := by
  unfold channelNumeratorPolynomial
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro m _
  ring

private theorem signed_erase_pos_metriccodes2_e052d2d1 {r : ℕ} (ℓ : Fin (r + 1)) :
    (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, true) =
      ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)) ∪
        {(ℓ, false)} := by
  ext ⟨q, b⟩
  cases b <;> by_cases hq : q = ℓ <;> simp [hq]

private theorem signed_erase_neg_metriccodes2_e052d2d1 {r : ℕ} (ℓ : Fin (r + 1)) :
    (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, false) =
      ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)) ∪
        {(ℓ, true)} := by
  ext ⟨q, b⟩
  cases b <;> by_cases hq : q = ℓ <;> simp [hq]

theorem signedNode_denominator_pos {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, true),
      (L ℓ - signedNode L z)) =
        2 * L ℓ * ∏ j ∈ Finset.univ.erase ℓ,
          (L ℓ ^ 2 - L j ^ 2) := by
  rw [signed_erase_pos_metriccodes2_e052d2d1]
  have hdisjoint :
      Disjoint (((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)))
        {(ℓ, false)} := by
    simp [Finset.disjoint_singleton_right]
  rw [Finset.prod_union hdisjoint, Finset.prod_singleton]
  have hproduct :
      (∏ z ∈ ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)),
        (L ℓ - signedNode L z)) =
      ∏ j ∈ Finset.univ.erase ℓ,
        ∏ b : Bool, (L ℓ - signedNode L (j, b)) := by
    exact Finset.prod_product (Finset.univ.erase ℓ)
      (Finset.univ : Finset Bool) (fun z => L ℓ - signedNode L z)
  rw [hproduct]
  simp only [signedNode, Bool.false_eq_true, if_false, if_true,
    Fintype.prod_bool]
  have hfactor : ∀ j : Fin (r + 1),
      (L ℓ - L j) * (L ℓ - -L j) = L ℓ ^ 2 - L j ^ 2 := by
    intro j
    ring
  simp_rw [hfactor]
  ring

theorem signedNode_denominator_neg {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, false),
      (-L ℓ - signedNode L z)) =
        -(2 * L ℓ * ∏ j ∈ Finset.univ.erase ℓ,
          (L ℓ ^ 2 - L j ^ 2)) := by
  rw [signed_erase_neg_metriccodes2_e052d2d1]
  have hdisjoint :
      Disjoint (((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)))
        {(ℓ, true)} := by
    simp [Finset.disjoint_singleton_right]
  rw [Finset.prod_union hdisjoint, Finset.prod_singleton]
  have hproduct :
      (∏ z ∈ ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)),
        (-L ℓ - signedNode L z)) =
      ∏ j ∈ Finset.univ.erase ℓ,
        ∏ b : Bool, (-L ℓ - signedNode L (j, b)) := by
    exact Finset.prod_product (Finset.univ.erase ℓ)
      (Finset.univ : Finset Bool) (fun z => -L ℓ - signedNode L z)
  rw [hproduct]
  simp only [signedNode, Bool.false_eq_true, if_false, if_true,
    Fintype.prod_bool]
  have hfactor : ∀ j : Fin (r + 1),
      (-L ℓ - L j) * (-L ℓ - -L j) = L ℓ ^ 2 - L j ^ 2 := by
    intro j
    ring
  simp_rw [hfactor]
  ring

theorem activeQuadraticDenominator_eq_prod_erase {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ m : Fin r, (L ℓ ^ 2 - L (ℓ.succAbove m) ^ 2)) =
      ∏ j ∈ Finset.univ.erase ℓ, (L ℓ ^ 2 - L j ^ 2) := by
  classical
  refine Finset.prod_bij (fun j _ => ℓ.succAbove j)
    (fun j _ => ?_) (fun i _ j _ hij => ?_) (fun j hj => ?_)
    (fun _ _ => rfl)
  · simp [Fin.succAbove_ne]
  · exact Fin.succAbove_right_injective hij
  · obtain ⟨hj', _⟩ := Finset.mem_erase.mp hj
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨i, Finset.mem_univ i, hi⟩

theorem signedNode_denominator_pos_eq_active {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, true),
      (L ℓ - signedNode L z)) = activeDenominator L ℓ := by
  rw [signedNode_denominator_pos, activeDenominator,
    activeQuadraticDenominator_eq_prod_erase]

theorem signedNode_denominator_neg_eq_active {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, false),
      (-L ℓ - signedNode L z)) = -activeDenominator L ℓ := by
  rw [signedNode_denominator_neg, activeDenominator,
    activeQuadraticDenominator_eq_prod_erase]

end HigherChannel

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ThreeRowYoungBranching

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

def transverseVariableIndex {r n : ℕ}
    (a : Fin ((r + 1) * n)) : Fin ((r + 2) * (n + 1)) :=
  let z := finProdFinEquiv.symm a
  variableIndex (r := r + 1) z.1.castSucc z.2.castSucc

@[simp] theorem transverseVariableIndex_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    transverseVariableIndex (variableIndex i j) =
      variableIndex (r := r + 1) i.castSucc j.castSucc := by
  simp [transverseVariableIndex, variableIndex]

theorem transverseVariableIndex_injective {r n : ℕ} :
    Function.Injective (transverseVariableIndex (r := r) (n := n)) := by
  intro a b hab
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2.castSucc) =
      ((finProdFinEquiv.symm b).1.castSucc,
        (finProdFinEquiv.symm b).2.castSucc) :=
    variableIndex_injective (r := r + 1) (n := n + 1) hab
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · exact Fin.castSucc_injective _ (congrArg Prod.fst hpair)
  · exact Fin.castSucc_injective _ (congrArg Prod.snd hpair)

def transversePolynomial {r : ℕ} (n : ℕ) :
    PolynomialSpace r n →ₐ[ℝ] PolynomialSpace (r + 1) (n + 1) :=
  MvPolynomial.rename (transverseVariableIndex (r := r) (n := n))

@[simp] theorem transversePolynomial_X {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    transversePolynomial (r := r) n (MvPolynomial.X (variableIndex i j)) =
      MvPolynomial.X (variableIndex (r := r + 1) i.castSucc j.castSucc) := by
  simp [transversePolynomial]

@[simp] theorem pderiv_transversePolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) i.castSucc j.castSucc)
        (transversePolynomial n p) =
      transversePolynomial n (MvPolynomial.pderiv (variableIndex i j) p) := by
  simpa [transversePolynomial] using
    MvPolynomial.pderiv_rename
      (transverseVariableIndex_injective (r := r) (n := n))
      (variableIndex i j) p

@[simp] theorem pderiv_transversePolynomial_lastCoordinate {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) i (Fin.last n))
        (transversePolynomial n p) = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨a, _, ha⟩ :=
    MvPolynomial.mem_vars_rename
      (transverseVariableIndex (r := r) (n := n)) p hmem
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2.castSucc) = (i, Fin.last n) :=
    variableIndex_injective (r := r + 1) (n := n + 1) ha
  exact Fin.castSucc_ne_last _ (congrArg Prod.snd hpair)

@[simp] theorem pderiv_transversePolynomial_lastRow {r n : ℕ}
    (j : Fin (n + 1)) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) (Fin.last (r + 1)) j)
        (transversePolynomial n p) = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨a, _, ha⟩ :=
    MvPolynomial.mem_vars_rename
      (transverseVariableIndex (r := r) (n := n)) p hmem
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2.castSucc) =
        (Fin.last (r + 1), j) :=
    variableIndex_injective (r := r + 1) (n := n + 1) ha
  exact Fin.castSucc_ne_last _ (congrArg Prod.fst hpair)

def appendZeroWeight {r : ℕ} (mu : Fin (r + 1) → ℕ) :
    Fin (r + 2) → ℕ :=
  Fin.lastCases 0 mu

@[simp] theorem appendZeroWeight_castSucc {r : ℕ}
    (mu : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    appendZeroWeight mu i.castSucc = mu i := by
  simp [appendZeroWeight]

@[simp] theorem appendZeroWeight_last {r : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    appendZeroWeight mu (Fin.last (r + 1)) = 0 := by
  simp [appendZeroWeight]

@[simp] theorem sum_appendZeroWeight {r : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    (∑ i, appendZeroWeight mu i) = ∑ i, mu i := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem rowEuler_transversePolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler (r + 1) (n + 1) i.castSucc
        (transversePolynomial n p) =
      transversePolynomial n (rowEuler r n i p) := by
  rw [rowEuler_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_transversePolynomial_castSucc,
    pderiv_transversePolynomial_lastCoordinate, mul_zero, add_zero]
  rw [rowEuler_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, transversePolynomial_X]

theorem traceOperator_transversePolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) (n + 1) i.castSucc j.castSucc
        (transversePolynomial n p) =
      transversePolynomial n (traceOperator r n i j p) := by
  rw [traceOperator_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_transversePolynomial_lastCoordinate, map_zero,
    pderiv_transversePolynomial_castSucc, add_zero]
  simp [traceOperator_apply, map_sum]

@[simp] theorem traceOperator_transversePolynomial_last_right {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) (n + 1) i (Fin.last (r + 1))
      (transversePolynomial n p) = 0 := by
  simp [traceOperator_apply]

@[simp] theorem traceOperator_transversePolynomial_last_left {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) (n + 1) (Fin.last (r + 1)) i
      (transversePolynomial n p) = 0 := by
  rw [traceOperator_comm]
  exact traceOperator_transversePolynomial_last_right i p

theorem polarization_transversePolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization (r + 1) (n + 1) i.castSucc j.castSucc
        (transversePolynomial n p) =
      transversePolynomial n (polarization r n i j p) := by
  rw [polarization_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_transversePolynomial_lastCoordinate, mul_zero,
    pderiv_transversePolynomial_castSucc, add_zero]
  rw [polarization_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, transversePolynomial_X]

theorem transversePolynomial_mem_harmonicYoung {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : PolynomialSpace r n)
    (hp : p ∈ harmonicYoungSubmodule (n := n) mu) :
    transversePolynomial n p ∈
      harmonicYoungSubmodule (n := n + 1) (appendZeroWeight mu) := by
  rw [mem_harmonicYoungSubmodule] at hp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_appendZeroWeight]
    exact hp.1.rename_isHomogeneous
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        rw [rowEuler_transversePolynomial_castSucc, hp.2.1 i]
        simp
  · intro i j
    induction i using Fin.lastCases with
    | last => exact traceOperator_transversePolynomial_last_left j p
    | cast i =>
        induction j using Fin.lastCases with
        | last => exact traceOperator_transversePolynomial_last_right i.castSucc p
        | cast j =>
            rw [traceOperator_transversePolynomial_castSucc,
              hp.2.2.1 i j, map_zero]
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
        exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j =>
            have hij' : i < j := by simpa using hij
            rw [polarization_transversePolynomial_castSucc,
              hp.2.2.2 i j hij', map_zero]

def appendZeroYoungEmbedding {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu) where
  toFun (p : HarmonicYoungSpace (n := n) mu) :=
    ⟨transversePolynomial (r := r) n (p : PolynomialSpace r n),
      transversePolynomial_mem_harmonicYoung (r := r) (n := n) mu
        (p : PolynomialSpace r n) p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (transversePolynomial n)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (transversePolynomial n) c
      (p : PolynomialSpace r n)

def appendZeroYoungIsometry {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu) :=
  (appendZeroYoungEmbedding mu).isometryOfInner (by
    intro p q
    calc
      ⟪appendZeroYoungEmbedding mu p,
        appendZeroYoungEmbedding mu q⟫_ℝ =
          SpherePacking.Fischer.polynomialInner ((r + 2) * (n + 1))
            (transversePolynomial n (p : PolynomialSpace r n))
            (transversePolynomial n (q : PolynomialSpace r n)) :=
        young_inner_eq_polynomialInner (appendZeroWeight mu)
          (appendZeroYoungEmbedding mu p) (appendZeroYoungEmbedding mu q)
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n) (q : PolynomialSpace r n) :=
        MetricCodes.Spherical.HigherYoungBranchingFibres.polynomialInner_rename_injective
          (transverseVariableIndex (r := r) (n := n))
          transverseVariableIndex_injective
          (p : PolynomialSpace r n) (q : PolynomialSpace r n)
      _ = ⟪p, q⟫_ℝ := (young_inner_eq_polynomialInner mu p q).symm)

def zeroRowVariableIndex {r n : ℕ}
    (a : Fin ((r + 1) * n)) : Fin ((r + 2) * n) :=
  let z := finProdFinEquiv.symm a
  variableIndex (r := r + 1) z.1.castSucc z.2

@[simp] theorem zeroRowVariableIndex_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    zeroRowVariableIndex (variableIndex i j) =
      variableIndex (r := r + 1) i.castSucc j := by
  simp [zeroRowVariableIndex, variableIndex]

theorem zeroRowVariableIndex_injective {r n : ℕ} :
    Function.Injective (zeroRowVariableIndex (r := r) (n := n)) := by
  intro a b hab
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2) =
      ((finProdFinEquiv.symm b).1.castSucc,
        (finProdFinEquiv.symm b).2) :=
    variableIndex_injective (r := r + 1) (n := n) hab
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · exact Fin.castSucc_injective _ (congrArg Prod.fst hpair)
  · exact congrArg (fun z : Fin (r + 2) × Fin n => z.2) hpair

def zeroRowPolynomial {r : ℕ} (n : ℕ) :
    PolynomialSpace r n →ₐ[ℝ] PolynomialSpace (r + 1) n :=
  MvPolynomial.rename (zeroRowVariableIndex (r := r) (n := n))

@[simp] theorem zeroRowPolynomial_X {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    zeroRowPolynomial (r := r) n (MvPolynomial.X (variableIndex i j)) =
      MvPolynomial.X (variableIndex (r := r + 1) i.castSucc j) := by
  simp [zeroRowPolynomial]

@[simp] theorem pderiv_zeroRowPolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv (variableIndex (r := r + 1) i.castSucc j)
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n (MvPolynomial.pderiv (variableIndex i j) p) := by
  simpa [zeroRowPolynomial] using
    MvPolynomial.pderiv_rename
      (zeroRowVariableIndex_injective (r := r) (n := n))
      (variableIndex i j) p

@[simp] theorem pderiv_zeroRowPolynomial_lastRow {r n : ℕ}
    (j : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) (Fin.last (r + 1)) j)
        (zeroRowPolynomial n p) = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨a, _, ha⟩ :=
    MvPolynomial.mem_vars_rename
      (zeroRowVariableIndex (r := r) (n := n)) p hmem
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2) =
        (Fin.last (r + 1), j) :=
    variableIndex_injective (r := r + 1) (n := n) ha
  exact Fin.castSucc_ne_last _ (congrArg Prod.fst hpair)

theorem rowEuler_zeroRowPolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler (r + 1) n i.castSucc (zeroRowPolynomial n p) =
      zeroRowPolynomial n (rowEuler r n i p) := by
  rw [rowEuler_apply, rowEuler_apply, map_sum]
  simp_rw [pderiv_zeroRowPolynomial_castSucc]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, zeroRowPolynomial_X]

theorem traceOperator_zeroRowPolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) n i.castSucc j.castSucc
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n (traceOperator r n i j p) := by
  simp [traceOperator_apply, map_sum]

@[simp] theorem traceOperator_zeroRowPolynomial_last_right {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) n i (Fin.last (r + 1))
      (zeroRowPolynomial n p) = 0 := by
  simp [traceOperator_apply]

@[simp] theorem traceOperator_zeroRowPolynomial_last_left {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) n (Fin.last (r + 1)) i
      (zeroRowPolynomial n p) = 0 := by
  rw [traceOperator_comm]
  exact traceOperator_zeroRowPolynomial_last_right i p

theorem polarization_zeroRowPolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization (r + 1) n i.castSucc j.castSucc
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n (polarization r n i j p) := by
  rw [polarization_apply, polarization_apply, map_sum]
  simp_rw [pderiv_zeroRowPolynomial_castSucc]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, zeroRowPolynomial_X]

theorem zeroRowPolynomial_mem_harmonicYoung {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : PolynomialSpace r n)
    (hp : p ∈ harmonicYoungSubmodule (n := n) mu) :
    zeroRowPolynomial n p ∈
      harmonicYoungSubmodule (n := n) (appendZeroWeight mu) := by
  rw [mem_harmonicYoungSubmodule] at hp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_appendZeroWeight]
    exact hp.1.rename_isHomogeneous
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        rw [rowEuler_zeroRowPolynomial_castSucc, hp.2.1 i]
        simp
  · intro i j
    induction i using Fin.lastCases with
    | last => exact traceOperator_zeroRowPolynomial_last_left j p
    | cast i =>
        induction j using Fin.lastCases with
        | last => exact traceOperator_zeroRowPolynomial_last_right i.castSucc p
        | cast j =>
            rw [traceOperator_zeroRowPolynomial_castSucc,
              hp.2.2.1 i j, map_zero]
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
        exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j =>
            have hij' : i < j := by simpa using hij
            rw [polarization_zeroRowPolynomial_castSucc,
              hp.2.2.2 i j hij', map_zero]

theorem zeroRowPolynomial_mem_harmonicYoung_iff {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : PolynomialSpace r n) :
    zeroRowPolynomial n p ∈
        harmonicYoungSubmodule (n := n) (appendZeroWeight mu) ↔
      p ∈ harmonicYoungSubmodule (n := n) mu := by
  constructor
  · intro hp
    rw [mem_harmonicYoungSubmodule] at hp ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_appendZeroWeight] at hp
      exact
        (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff
          (zeroRowVariableIndex_injective (r := r) (n := n))).mp hp.1
    · intro i
      apply MvPolynomial.rename_injective
        (zeroRowVariableIndex (r := r) (n := n))
        zeroRowVariableIndex_injective
      change zeroRowPolynomial n (rowEuler r n i p) =
        zeroRowPolynomial n ((mu i : ℝ) • p)
      rw [← rowEuler_zeroRowPolynomial_castSucc,
        hp.2.1 i.castSucc, appendZeroWeight_castSucc, map_smul]
    · intro i j
      apply MvPolynomial.rename_injective
        (zeroRowVariableIndex (r := r) (n := n))
        zeroRowVariableIndex_injective
      change zeroRowPolynomial n (traceOperator r n i j p) =
        zeroRowPolynomial n 0
      rw [← traceOperator_zeroRowPolynomial_castSucc,
        hp.2.2.1 i.castSucc j.castSucc, map_zero]
    · intro i j hij
      apply MvPolynomial.rename_injective
        (zeroRowVariableIndex (r := r) (n := n))
        zeroRowVariableIndex_injective
      change zeroRowPolynomial n (polarization r n i j p) =
        zeroRowPolynomial n 0
      rw [← polarization_zeroRowPolynomial_castSucc,
        hp.2.2.2 i.castSucc j.castSucc (by simpa using hij), map_zero]
  · exact zeroRowPolynomial_mem_harmonicYoung mu p

def appendZeroRowEmbedding {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (appendZeroWeight mu) where
  toFun (p : HarmonicYoungSpace (n := n) mu) :=
    ⟨zeroRowPolynomial (r := r) n (p : PolynomialSpace r n),
      zeroRowPolynomial_mem_harmonicYoung (r := r) (n := n) mu
        (p : PolynomialSpace r n) p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (zeroRowPolynomial n)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (zeroRowPolynomial n) c
      (p : PolynomialSpace r n)

theorem vars_appendZeroYoung_subset_range {r n : ℕ}
    (mu : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) (appendZeroWeight mu)) :
    (↑(p : PolynomialSpace (r + 1) n).vars :
      Set (Fin ((r + 2) * n))) ⊆
        Set.range (zeroRowVariableIndex (r := r) (n := n)) := by
  intro a ha
  let z := (finProdFinEquiv (m := r + 2) (n := n)).symm a
  have hindex : variableIndex z.1 z.2 = a := by
    exact (finProdFinEquiv (m := r + 2) (n := n)).apply_symm_apply a
  have hrow : z.1 ≠ Fin.last (r + 1) := by
    intro hlast
    obtain ⟨d, hd, hda⟩ :=
      (MvPolynomial.mem_vars_iff_mem_support a).mp ha
    have hcoeff : (p : PolynomialSpace (r + 1) n).coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    have hdegree :=
      harmonicYoung_rowExponent_degree (appendZeroWeight mu) p d hcoeff
        (Fin.last (r + 1))
    have hzero : rowExponent d (Fin.last (r + 1)) = 0 :=
      (Finsupp.degree_eq_zero_iff _).mp (by simpa using hdegree)
    have hatcoord :=
      congrArg (fun e : Fin n →₀ ℕ => e z.2) hzero
    apply (Finsupp.mem_support_iff.mp hda)
    calc
      d a = d (variableIndex z.1 z.2) := congrArg d hindex.symm
      _ = d (variableIndex (Fin.last (r + 1)) z.2) := by rw [hlast]
      _ = 0 := by simpa [rowExponent_apply] using hatcoord
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hrow
  refine ⟨variableIndex i z.2, ?_⟩
  rw [zeroRowVariableIndex_variableIndex, hi, hindex]

theorem appendZeroRowEmbedding_surjective {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    Function.Surjective (appendZeroRowEmbedding (n := n) mu) := by
  intro p
  obtain ⟨q, hq⟩ :=
    MvPolynomial.exists_rename_eq_of_vars_subset_range
      (p : PolynomialSpace (r + 1) n)
      (zeroRowVariableIndex (r := r) (n := n))
      zeroRowVariableIndex_injective
      (vars_appendZeroYoung_subset_range mu p)
  have hq' : zeroRowPolynomial n q =
      (p : PolynomialSpace (r + 1) n) := hq
  have hyoung : q ∈ harmonicYoungSubmodule (n := n) mu :=
    (zeroRowPolynomial_mem_harmonicYoung_iff mu q).mp
      (by rw [hq']; exact p.property)
  refine ⟨⟨q, hyoung⟩, ?_⟩
  apply Subtype.ext
  exact hq'

def appendZeroRowIsometry {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) (appendZeroWeight mu) :=
  (appendZeroRowEmbedding mu).isometryOfInner (by
    intro p q
    calc
      ⟪appendZeroRowEmbedding mu p,
        appendZeroRowEmbedding mu q⟫_ℝ =
          SpherePacking.Fischer.polynomialInner ((r + 2) * n)
            (zeroRowPolynomial n (p : PolynomialSpace r n))
            (zeroRowPolynomial n (q : PolynomialSpace r n)) :=
        young_inner_eq_polynomialInner (appendZeroWeight mu)
          (appendZeroRowEmbedding mu p) (appendZeroRowEmbedding mu q)
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n) (q : PolynomialSpace r n) :=
        MetricCodes.Spherical.HigherYoungBranchingFibres.polynomialInner_rename_injective
          (zeroRowVariableIndex (r := r) (n := n))
          zeroRowVariableIndex_injective
          (p : PolynomialSpace r n) (q : PolynomialSpace r n)
      _ = ⟪p, q⟫_ℝ := (young_inner_eq_polynomialInner mu p q).symm)

def appendZeroRowIsometryEquiv {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) (appendZeroWeight mu) :=
  LinearIsometryEquiv.ofSurjective (appendZeroRowIsometry mu)
    (appendZeroRowEmbedding_surjective mu)

theorem finrank_harmonicYoung_appendZero_eq {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    Module.finrank ℝ
        (HarmonicYoungSpace (n := n) (appendZeroWeight mu)) =
      Module.finrank ℝ (HarmonicYoungSpace (n := n) mu) :=
  (appendZeroRowIsometryEquiv (n := n) mu).toLinearEquiv.finrank_eq.symm

end ThreeRowYoungBranching

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankBranching

open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem appendZeroWeight_eq_snoc {r : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    appendZeroWeight mu = Fin.snoc mu 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [appendZeroWeight]

theorem fullBranchOfInterlaces_signature_eq_appendZeroWeight
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    fullBranchSignature (fullBranchOfInterlaces mu h) =
      appendZeroWeight mu := by
  rw [fullBranchOfInterlaces_signature, appendZeroWeight_eq_snoc]

def terminalZeroSelectedBranchIsometry {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu) :=
  appendZeroYoungIsometry mu

theorem interlaces_antitone_stabilizer {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) : Antitone mu := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (h i.succ).1.trans (h i.castSucc).2

theorem finrank_selectedStabilizer_pos {r n : ℕ}
    {lam : Fin (r + 2) → ℕ} (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (hn : 2 * (r + 1) ≤ n - 1) :
    0 < Module.finrank ℝ
      (HarmonicYoungSpace (n := n - 1) mu) :=
  finrank_harmonicYoung_pos_of_antitone hn mu
    (interlaces_antitone_stabilizer h)

end ArbitraryRankBranching

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

theorem projectedCoordinateLower_axis_add {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (v w : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateLower mu lam hdeg row (v + w) p =
      projectedCoordinateLower mu lam hdeg row v p +
        projectedCoordinateLower mu lam hdeg row w p := by
  unfold projectedCoordinateLower
  change
    youngHomogeneousProjection mu
      (rowDirectionalHomogeneous mu lam hdeg row (v + w) p) =
        youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg row v p) +
        youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg row w p)
  rw [← map_add]
  congr 1
  apply Subtype.ext
  change
    rowDirectionalDerivative r n row (v + w)
        (p : PolynomialSpace r n) =
      rowDirectionalDerivative r n row v
        (p : PolynomialSpace r n) +
        rowDirectionalDerivative r n row w
          (p : PolynomialSpace r n)
  simp [rowDirectionalDerivative_apply, add_smul,
    Finset.sum_add_distrib]

theorem projectedCoordinateLower_axis_smul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateLower mu lam hdeg row (c • v) p =
      c • projectedCoordinateLower mu lam hdeg row v p := by
  unfold projectedCoordinateLower
  change
    youngHomogeneousProjection mu
      (rowDirectionalHomogeneous mu lam hdeg row (c • v) p) =
        c • youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg row v p)
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  change
    rowDirectionalDerivative r n row (c • v)
        (p : PolynomialSpace r n) =
      c • rowDirectionalDerivative r n row v
        (p : PolynomialSpace r n)
  simp [rowDirectionalDerivative_apply, Finset.smul_sum, smul_smul]

def projectedCoordinateLowerAxis {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    SpherePacking.Euclidean n →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu where
  toFun v := projectedCoordinateLower mu lam hdeg row v p
  map_add' v w := projectedCoordinateLower_axis_add mu lam hdeg row v w p
  map_smul' c v := projectedCoordinateLower_axis_smul mu lam hdeg row c v p

theorem projectedCoordinateRaise_axis_add {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (v w : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateRaise mu lam hdeg row (v + w) p =
      projectedCoordinateRaise mu lam hdeg row v p +
        projectedCoordinateRaise mu lam hdeg row w p := by
  apply ext_inner_right ℝ
  intro q
  calc
    ⟪projectedCoordinateRaise mu lam hdeg row (v + w) p, q⟫_ℝ =
        ⟪p, projectedCoordinateLower lam mu hdeg row (v + w) q⟫_ℝ :=
      projectedCoordinateRaise_inner mu lam hdeg row (v + w) p q
    _ = ⟪p, projectedCoordinateLower lam mu hdeg row v q +
          projectedCoordinateLower lam mu hdeg row w q⟫_ℝ := by
      rw [projectedCoordinateLower_axis_add]
    _ = ⟪p, projectedCoordinateLower lam mu hdeg row v q⟫_ℝ +
          ⟪p, projectedCoordinateLower lam mu hdeg row w q⟫_ℝ :=
      inner_add_right _ _ _
    _ = ⟪projectedCoordinateRaise mu lam hdeg row v p, q⟫_ℝ +
          ⟪projectedCoordinateRaise mu lam hdeg row w p, q⟫_ℝ := by
      rw [projectedCoordinateRaise_inner mu lam hdeg row v p q,
        projectedCoordinateRaise_inner mu lam hdeg row w p q]
    _ = ⟪projectedCoordinateRaise mu lam hdeg row v p +
          projectedCoordinateRaise mu lam hdeg row w p, q⟫_ℝ :=
      (inner_add_left _ _ _).symm

theorem projectedCoordinateRaise_axis_smul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateRaise mu lam hdeg row (c • v) p =
      c • projectedCoordinateRaise mu lam hdeg row v p := by
  apply ext_inner_right ℝ
  intro q
  calc
    ⟪projectedCoordinateRaise mu lam hdeg row (c • v) p, q⟫_ℝ =
        ⟪p, projectedCoordinateLower lam mu hdeg row (c • v) q⟫_ℝ :=
      projectedCoordinateRaise_inner mu lam hdeg row (c • v) p q
    _ = ⟪p, c • projectedCoordinateLower lam mu hdeg row v q⟫_ℝ := by
      rw [projectedCoordinateLower_axis_smul]
    _ = c * ⟪p, projectedCoordinateLower lam mu hdeg row v q⟫_ℝ :=
      real_inner_smul_right _ _ _
    _ = c * ⟪projectedCoordinateRaise mu lam hdeg row v p, q⟫_ℝ := by
      rw [projectedCoordinateRaise_inner mu lam hdeg row v p q]
    _ = ⟪c • projectedCoordinateRaise mu lam hdeg row v p, q⟫_ℝ :=
      (real_inner_smul_left _ _ _).symm

def projectedCoordinateRaiseAxis {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    SpherePacking.Euclidean n →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu where
  toFun v := projectedCoordinateRaise mu lam hdeg row v p
  map_add' v w := projectedCoordinateRaise_axis_add mu lam hdeg row v w p
  map_smul' c v := projectedCoordinateRaise_axis_smul mu lam hdeg row c v p

def youngClebschRaise {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) where
  toFun p := ∑ j : Fin n,
    (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
      projectedCoordinateRaise mu lam hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) p
  map_add' p q := by
    simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]

@[simp] theorem youngClebschRaise_apply {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    youngClebschRaise mu lam hdeg row p =
      ∑ j : Fin n,
        (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
          projectedCoordinateRaise mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) p := rfl

def youngClebschLower {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) where
  toFun p := ∑ j : Fin n,
    (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
      projectedCoordinateLower mu lam hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) p
  map_add' p q := by
    simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]

@[simp] theorem youngClebschLower_apply {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    youngClebschLower mu lam hdeg row p =
      ∑ j : Fin n,
        (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
          projectedCoordinateLower mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) p := rfl

theorem youngClebschLower_inner {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngClebschLower mu lam hdeg row p,
      youngClebschLower mu lam hdeg row q⟫_ℝ =
      ∑ j : Fin n,
        ⟪projectedCoordinateLower mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) p,
          projectedCoordinateLower mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) q⟫_ℝ := by
  simp only [youngClebschLower_apply, sum_inner, inner_sum,
    TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rfl

theorem youngClebschRaise_inner_basis_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (j : Fin n)
    (p : HarmonicYoungSpace (n := n) lam)
    (q : HarmonicYoungSpace (n := n) mu) :
    ⟪youngClebschRaise mu lam hdeg row p,
      (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ] q⟫_ℝ =
      ⟪p, projectedCoordinateLower lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q⟫_ℝ := by
  simp only [youngClebschRaise_apply, sum_inner,
    TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact projectedCoordinateRaise_inner mu lam hdeg row
    (EuclideanSpace.basisFun (Fin n) ℝ j) p q

theorem youngClebschRaise_adjoint_basis_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (j : Fin n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschRaise mu lam hdeg row).adjoint
        ((EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ] q) =
      projectedCoordinateLower lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q := by
  apply ext_inner_left ℝ
  intro p
  rw [LinearMap.adjoint_inner_right]
  exact youngClebschRaise_inner_basis_tmul mu lam hdeg row j p q

theorem youngClebschRaise_adjoint_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschRaise mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q) =
      projectedCoordinateLower lam mu hdeg row v q := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : (∑ j : Fin n, v j • b j) = v := by
    simpa [b] using b.sum_repr v
  calc
    (youngClebschRaise mu lam hdeg row).adjoint (v ⊗ₜ[ℝ] q) =
        (youngClebschRaise mu lam hdeg row).adjoint
          ((∑ j : Fin n, v j • b j) ⊗ₜ[ℝ] q) := by rw [hv]
    _ = ∑ j : Fin n,
        v j • (youngClebschRaise mu lam hdeg row).adjoint
          (b j ⊗ₜ[ℝ] q) := by
      rw [TensorProduct.sum_tmul, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← TensorProduct.smul_tmul', map_smul]
    _ = ∑ j : Fin n,
        v j • projectedCoordinateLower lam mu hdeg row (b j) q := by
      apply Finset.sum_congr rfl
      intro j _
      rw [youngClebschRaise_adjoint_basis_tmul]
    _ = projectedCoordinateLowerAxis lam mu hdeg row q
          (∑ j : Fin n, v j • b j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    _ = projectedCoordinateLower lam mu hdeg row v q := by rw [hv]; rfl

theorem youngClebschLower_adjoint_basis_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (j : Fin n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschLower mu lam hdeg row).adjoint
        ((EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ] q) =
      projectedCoordinateRaise lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q := by
  apply ext_inner_left ℝ
  intro p
  rw [LinearMap.adjoint_inner_right]
  simp only [youngClebschLower_apply, sum_inner,
    TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  calc
    ⟪projectedCoordinateLower mu lam hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) p, q⟫_ℝ =
        ⟪q, projectedCoordinateLower mu lam hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j) p⟫_ℝ :=
      real_inner_comm _ _
    _ = ⟪projectedCoordinateRaise lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j) q, p⟫_ℝ :=
      (projectedCoordinateRaise_inner lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q p).symm
    _ = ⟪p, projectedCoordinateRaise lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j) q⟫_ℝ :=
      real_inner_comm _ _

theorem youngClebschRaise_adjoint_comp_self {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) :
    (youngClebschRaise mu lam hdeg row).adjoint.comp
        (youngClebschRaise mu lam hdeg row) =
      ∑ j : Fin n,
        (projectedCoordinateLower lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j)).comp
            (projectedCoordinateRaise mu lam hdeg row
              (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, youngClebschRaise_apply,
    map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact youngClebschRaise_adjoint_basis_tmul mu lam hdeg row j
    (projectedCoordinateRaise mu lam hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j) p)

theorem youngClebschLower_adjoint_comp_self {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) :
    (youngClebschLower mu lam hdeg row).adjoint.comp
        (youngClebschLower mu lam hdeg row) =
      ∑ j : Fin n,
        (projectedCoordinateRaise lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j)).comp
            (projectedCoordinateLower mu lam hdeg row
              (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, youngClebschLower_apply,
    map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact youngClebschLower_adjoint_basis_tmul mu lam hdeg row j
    (projectedCoordinateLower mu lam hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j) p)

namespace FullRankClebsch

theorem oppositePolarization_commutator {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n i j (polarization r n j i p) +
        rowEuler r n j p =
      polarization r n j i (polarization r n i j p) +
        rowEuler r n i p := by
  classical
  have hcross :
      (∑ k : Fin n,
        MvPolynomial.X (variableIndex i k) *
          polarization r n j i
            (MvPolynomial.pderiv (variableIndex j k) p)) =
        ∑ k : Fin n,
          MvPolynomial.X (variableIndex j k) *
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex i k) p) := by
    simp_rw [polarization_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex i k) (variableIndex j l) p]
    ring
  have hraise :
      polarization r n i j (polarization r n j i p) =
        rowEuler r n i p +
          ∑ k : Fin n,
            MvPolynomial.X (variableIndex i k) *
              polarization r n j i
                (MvPolynomial.pderiv (variableIndex j k) p) := by
    rw [polarization_apply, rowEuler_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    simp [mul_add, Finset.sum_add_distrib]
  have hlower :
      polarization r n j i (polarization r n i j p) =
        rowEuler r n j p +
          ∑ k : Fin n,
            MvPolynomial.X (variableIndex j k) *
              polarization r n i j
                (MvPolynomial.pderiv (variableIndex i k) p) := by
    rw [polarization_apply, rowEuler_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    simp [mul_add, Finset.sum_add_distrib]
  rw [hraise, hlower, hcross]
  abel

end FullRankClebsch

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def jointHarmonicWeightSubmodule {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (youngMultihomogeneousSubmodule n lam) :=
  (traceFreeSubmodule r n).comap
    (youngMultihomogeneousSubmodule n lam).subtype

abbrev JointHarmonicWeightSpace {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :=
  ↥(jointHarmonicWeightSubmodule n lam)

@[simp] theorem mem_jointHarmonicWeightSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam) :
    p ∈ jointHarmonicWeightSubmodule n lam ↔
      (p : PolynomialSpace r n) ∈ traceFreeSubmodule r n := Iff.rfl

instance jointHarmonicWeightSpace_finiteDimensional
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    FiniteDimensional ℝ (JointHarmonicWeightSpace n lam) := by
  exact FiniteDimensional.of_injective
    (jointHarmonicWeightSubmodule n lam).subtype
    (jointHarmonicWeightSubmodule n lam).subtype_injective

def jointHarmonicWeightHomogeneousEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    JointHarmonicWeightSpace n lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ i, lam i) where
  toFun p := ⟨(p.val : PolynomialSpace r n),
    youngMultihomogeneous_isHomogeneous lam p.val⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

theorem jointHarmonicWeightHomogeneousEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective (jointHarmonicWeightHomogeneousEmbedding n lam) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i) =>
        (z : PolynomialSpace r n)) h

def jointHarmonicWeightCoefficientEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    JointHarmonicWeightSpace n lam →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (SpherePacking.Fischer.coefficientEmbedding
    ((r + 1) * n) (∑ i, lam i)).comp
      (jointHarmonicWeightHomogeneousEmbedding n lam)

theorem jointHarmonicWeightCoefficientEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective
      (jointHarmonicWeightCoefficientEmbedding n lam) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) (∑ i, lam i)).comp
      (jointHarmonicWeightHomogeneousEmbedding_injective n lam)

@[implicit_reducible] def jointHarmonicWeightFischerCore
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (JointHarmonicWeightSpace n lam) :=
  SpherePacking.Fischer.embeddingInnerCore
    (jointHarmonicWeightCoefficientEmbedding n lam)
    (jointHarmonicWeightCoefficientEmbedding_injective n lam)

theorem jointHarmonicWeightFischerCore_inner
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : JointHarmonicWeightSpace n lam) :
    (jointHarmonicWeightFischerCore n lam).inner p q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p.val : PolynomialSpace r n)
        (q.val : PolynomialSpace r n) := by
  change
    SpherePacking.Fischer.homogeneousInner
      ((r + 1) * n) (∑ i, lam i)
        (jointHarmonicWeightHomogeneousEmbedding n lam p)
        (jointHarmonicWeightHomogeneousEmbedding n lam q) = _
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i)
    (jointHarmonicWeightHomogeneousEmbedding n lam p)
    (jointHarmonicWeightHomogeneousEmbedding n lam q)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

theorem traceOperator_pderiv_comm {r n : ℕ}
    (a b row : Fin (r + 1)) (j : Fin n)
    (p : PolynomialSpace r n) :
    traceOperator r n a b
        (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
        (traceOperator r n a b p) := by
  rw [traceOperator_apply, traceOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex b k) (variableIndex row j),
    SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex a k) (variableIndex row j)]

theorem polarization_pderiv_of_ne {r n : ℕ}
    (a b row : Fin (r + 1)) (j : Fin n)
    (hne : a ≠ row) (p : PolynomialSpace r n) :
    polarization r n a b
        (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
        (polarization r n a b p) := by
  rw [polarization_apply, polarization_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hindex : variableIndex a k ≠ variableIndex row j := by
    intro h
    have hpair : (a, k) = (row, j) := variableIndex_injective h
    exact hne (congrArg Prod.fst hpair)
  rw [MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_of_ne hindex]
  simp only [zero_mul, zero_add]
  rw [SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex b k) (variableIndex row j)]

theorem rowEuler_pderiv_of_ne {r n : ℕ}
    (a row : Fin (r + 1)) (j : Fin n)
    (hne : a ≠ row) (p : PolynomialSpace r n) :
    rowEuler r n a (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
        (rowEuler r n a p) := by
  simpa only [polarization_self] using
    polarization_pderiv_of_ne a a row j hne p

theorem rowEuler_pderiv_self {r n : ℕ}
    (row : Fin (r + 1)) (j : Fin n)
    (p : PolynomialSpace r n) :
    rowEuler r n row
        (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
          (rowEuler r n row p) -
        MvPolynomial.pderiv (variableIndex row j) p := by
  rw [rowEuler_apply, rowEuler_apply, map_sum]
  have hsplit :
      (∑ k : Fin n,
        MvPolynomial.pderiv (variableIndex row j)
          (MvPolynomial.X (variableIndex row k) *
            MvPolynomial.pderiv (variableIndex row k) p)) =
        (∑ k : Fin n,
          MvPolynomial.X (variableIndex row k) *
            MvPolynomial.pderiv (variableIndex row k)
              (MvPolynomial.pderiv (variableIndex row j) p)) +
          MvPolynomial.pderiv (variableIndex row j) p := by
    simp_rw [MvPolynomial.pderiv_mul]
    simp_rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex row j) (variableIndex row _)]
    rw [Finset.sum_add_distrib]
    have hdelta :
        (∑ k : Fin n,
          MvPolynomial.pderiv (variableIndex row j)
              (MvPolynomial.X (variableIndex row k)) *
            MvPolynomial.pderiv (variableIndex row k) p) =
          MvPolynomial.pderiv (variableIndex row j) p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hindex : variableIndex row k ≠ variableIndex row j := by
          intro h
          have hpair : (row, k) = (row, j) := variableIndex_injective h
          exact hkj (congrArg Prod.snd hpair)
        rw [MvPolynomial.pderiv_X_of_ne hindex, zero_mul]
      · simp
    rw [hdelta]
    abel
  rw [hsplit]
  abel

theorem rowDerivative_fischer_inner_sum {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) lam) :
    (∑ j : Fin n,
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex row j)
          (p : PolynomialSpace r n))
        (MvPolynomial.pderiv (variableIndex row j)
          (q : PolynomialSpace r n))) =
      (lam row : ℝ) * ⟪p, q⟫_ℝ := by
  have hp :=
    ((mem_harmonicYoungSubmodule lam
      (p : PolynomialSpace r n)).mp p.property).2.1 row
  calc
    _ = ∑ j : Fin n,
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (MvPolynomial.X (variableIndex row j) *
            MvPolynomial.pderiv (variableIndex row j)
              (p : PolynomialSpace r n))
          (q : PolynomialSpace r n) := by
      apply Finset.sum_congr rfl
      intro j _
      exact
        (SpherePacking.Fischer.polynomialInner_X_mul
          ((r + 1) * n) (variableIndex row j)
          (MvPolynomial.pderiv (variableIndex row j)
            (p : PolynomialSpace r n))
          (q : PolynomialSpace r n)).symm
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (rowEuler r n row (p : PolynomialSpace r n))
        (q : PolynomialSpace r n) := by
      rw [rowEuler_apply]
      simpa using
        (SpherePacking.Fischer.polynomialInner_sum_left
          ((r + 1) * n) Finset.univ
          (fun j : Fin n =>
            MvPolynomial.X (variableIndex row j) *
              MvPolynomial.pderiv (variableIndex row j)
                (p : PolynomialSpace r n))
          (q : PolynomialSpace r n)).symm
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((lam row : ℝ) • (p : PolynomialSpace r n))
        (q : PolynomialSpace r n) := by rw [hp]
    _ = (lam row : ℝ) * ⟪p, q⟫_ℝ := by
      rw [SpherePacking.Fischer.polynomialInner_smul_left,
        young_inner_eq_polynomialInner]

theorem youngClebschRaiseLower_trace {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) :
    LinearMap.trace ℝ (HarmonicYoungSpace (n := n) lam)
      ((youngClebschRaise (n := n) mu lam hdeg row).adjoint.comp
        (youngClebschRaise (n := n) mu lam hdeg row)) =
      LinearMap.trace ℝ (HarmonicYoungSpace (n := n) mu)
        ((youngClebschLower (n := n) lam mu hdeg row).adjoint.comp
          (youngClebschLower (n := n) lam mu hdeg row)) := by
  rw [youngClebschRaise_adjoint_comp_self,
    youngClebschLower_adjoint_comp_self, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (LinearMap.trace_comp_comm'
    (projectedCoordinateLower lam mu hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j))
    (projectedCoordinateRaise mu lam hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j))).symm

def normalizedYoungClebschRaise {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschRaise mu lam hdeg row p,
        youngClebschRaise mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    HarmonicYoungSpace (n := n) lam →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) :=
  SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
    (youngClebschRaise mu lam hdeg row) c hc hgram

def normalizedYoungClebschLower {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschLower mu lam hdeg row p,
        youngClebschLower mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    HarmonicYoungSpace (n := n) lam →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) :=
  SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
    (youngClebschLower mu lam hdeg row) c hc hgram

@[simp] theorem normalizedYoungClebschRaise_toLinearMap {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschRaise mu lam hdeg row p,
        youngClebschRaise mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap =
      (Real.sqrt c)⁻¹ • youngClebschRaise mu lam hdeg row := rfl

@[simp] theorem normalizedYoungClebschLower_toLinearMap {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschLower mu lam hdeg row p,
        youngClebschLower mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    (normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap =
      (Real.sqrt c)⁻¹ • youngClebschLower mu lam hdeg row := rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators

def youngGramRadialIdeal (r n : ℕ) : Ideal (PolynomialSpace r n) :=
  Ideal.span (Set.range fun ij : Fin (r + 1) × Fin (r + 1) =>
    rowPairingPolynomial (n := n) ij.1 ij.2)

theorem rowPairingPolynomial_mem_youngGramRadialIdeal {r n : ℕ}
    (i j : Fin (r + 1)) :
    rowPairingPolynomial (n := n) i j ∈ youngGramRadialIdeal r n :=
  Ideal.subset_span ⟨(i, j), rfl⟩

theorem polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
    {r n : ℕ} (p q : PolynomialSpace r n)
    (hp : ∀ i j : Fin (r + 1), traceOperator r n i j p = 0)
    (hq : q ∈ youngGramRadialIdeal r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n) q p = 0 := by
  classical
  change q ∈ Submodule.span (PolynomialSpace r n)
    (Set.range fun ij : Fin (r + 1) × Fin (r + 1) =>
      rowPairingPolynomial (n := n) ij.1 ij.2) at hq
  have hstrong : ∀ a : PolynomialSpace r n,
      SpherePacking.Fischer.polynomialInner ((r + 1) * n) (a * q) p = 0 := by
    induction hq using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hg
        intro a
        rw [mul_comm a, polynomialInner_rowPairing_trace i j a p, hp i j]
        simp [SpherePacking.Fischer.polynomialInner]
    | zero =>
        intro a
        simp [SpherePacking.Fischer.polynomialInner]
    | add x y hx hy ihx ihy =>
        intro a
        rw [mul_add, SpherePacking.Fischer.polynomialInner_add_left,
          ihx a, ihy a, add_zero]
    | smul a x hx ih =>
        intro b
        change SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (b * (a * x)) p = 0
        simpa [mul_assoc] using ih (b * a)
  simpa using hstrong 1

def youngGramRadialWeightSubmodule {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (youngMultihomogeneousSubmodule n lam) :=
  ((youngGramRadialIdeal r n).restrictScalars ℝ).comap
    (youngMultihomogeneousSubmodule n lam).subtype

abbrev YoungGramRadialWeightQuotient {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :=
  (youngMultihomogeneousSubmodule n lam) ⧸
    youngGramRadialWeightSubmodule n lam

def youngMultihomogeneousHomogeneousEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    youngMultihomogeneousSubmodule n lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous
        ((r + 1) * n) (∑ i, lam i) where
  toFun p := ⟨(p : PolynomialSpace r n),
    youngMultihomogeneous_isHomogeneous lam p⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

theorem youngMultihomogeneousHomogeneousEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective (youngMultihomogeneousHomogeneousEmbedding n lam) := by
  intro p q hpq
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i) =>
        (z : PolynomialSpace r n)) hpq

def youngMultihomogeneousCoefficientEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    youngMultihomogeneousSubmodule n lam →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (SpherePacking.Fischer.coefficientEmbedding
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngMultihomogeneousHomogeneousEmbedding n lam)

theorem youngMultihomogeneousCoefficientEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective
      (youngMultihomogeneousCoefficientEmbedding n lam) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngMultihomogeneousHomogeneousEmbedding_injective n lam)

@[implicit_reducible] def youngMultihomogeneousFischerCore
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (youngMultihomogeneousSubmodule n lam) :=
  SpherePacking.Fischer.embeddingInnerCore
    (youngMultihomogeneousCoefficientEmbedding n lam)
    (youngMultihomogeneousCoefficientEmbedding_injective n lam)

theorem youngMultihomogeneousFischerCore_inner
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : youngMultihomogeneousSubmodule n lam) :
    (youngMultihomogeneousFischerCore n lam).inner p q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p : PolynomialSpace r n) (q : PolynomialSpace r n) := by
  change
    SpherePacking.Fischer.homogeneousInner
      ((r + 1) * n) (∑ i, lam i)
        (youngMultihomogeneousHomogeneousEmbedding n lam p)
        (youngMultihomogeneousHomogeneousEmbedding n lam q) = _
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i)
    (youngMultihomogeneousHomogeneousEmbedding n lam p)
    (youngMultihomogeneousHomogeneousEmbedding n lam q)

theorem rowEuler_variableIndex_X {r n : ℕ}
    (a i : Fin (r + 1)) (k : Fin n) :
    rowEuler r n a (MvPolynomial.X (variableIndex i k)) =
      if a = i then MvPolynomial.X (variableIndex i k) else 0 := by
  by_cases hai : a = i
  · subst i
    simpa only [polarization_self, ↓reduceIte] using
      polarization_X_euler a a a k
  · simpa only [polarization_self, hai, ↓reduceIte] using
      polarization_X_euler a a i k

theorem rowEuler_rowPairingPolynomial {r n : ℕ}
    (a i j : Fin (r + 1)) :
    rowEuler r n a (rowPairingPolynomial (n := n) i j) =
      (if a = i then rowPairingPolynomial (n := n) i j else 0) +
        (if a = j then rowPairingPolynomial (n := n) i j else 0) := by
  classical
  rw [rowPairingPolynomial, map_sum]
  simp_rw [GelfandTsetlin.rowEuler_mul, rowEuler_variableIndex_X]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [hai, haj, Finset.sum_add_distrib]

theorem rowEuler_pderiv_variableIndex {r n : ℕ}
    (a i : Fin (r + 1)) (k : Fin n) (p : PolynomialSpace r n) :
    rowEuler r n a (MvPolynomial.pderiv (variableIndex i k) p) =
      MvPolynomial.pderiv (variableIndex i k) (rowEuler r n a p) -
        if a = i then MvPolynomial.pderiv (variableIndex i k) p else 0 := by
  classical
  by_cases hai : a = i
  · subst i
    simpa using rowEuler_pderiv_self a k p
  · simp [hai, rowEuler_pderiv_of_ne a i k hai p]

theorem rowEuler_traceOperator_commutator {r n : ℕ}
    (a i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n a (traceOperator r n i j p) =
      traceOperator r n i j (rowEuler r n a p) -
        (if a = i then traceOperator r n i j p else 0) -
        (if a = j then traceOperator r n i j p else 0) := by
  classical
  rw [traceOperator_apply, map_sum, traceOperator_apply]
  simp_rw [rowEuler_pderiv_variableIndex]
  by_cases hai : a = i
  · subst i
    by_cases haj : a = j
    · subst j
      simp [map_sub, Finset.sum_sub_distrib]
    · simp [haj, Finset.sum_sub_distrib]
  · by_cases haj : a = j
    · subst j
      simp [hai, map_sub, Finset.sum_sub_distrib]
    · simp [hai, haj]

theorem rowEuler_rowPairing_mul_trace {r n : ℕ}
    (a i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n a
        (rowPairingPolynomial (n := n) i j * traceOperator r n i j p) =
      rowPairingPolynomial (n := n) i j *
        traceOperator r n i j (rowEuler r n a p) := by
  classical
  rw [GelfandTsetlin.rowEuler_mul, rowEuler_rowPairingPolynomial,
    rowEuler_traceOperator_commutator]
  split_ifs <;> ring

theorem rowPairing_mul_trace_mem_youngMultihomogeneousSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (i j : Fin (r + 1)) :
    rowPairingPolynomial (n := n) i j *
        traceOperator r n i j (p : PolynomialSpace r n) ∈
      youngMultihomogeneousSubmodule n lam := by
  rw [mem_youngMultihomogeneousSubmodule_iff_rowEuler]
  intro a
  rw [rowEuler_rowPairing_mul_trace,
    youngMultihomogeneous_rowEuler lam p a, map_smul]
  simp

theorem mem_jointHarmonicWeight_iff_gramOrthogonal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam) :
    p ∈ jointHarmonicWeightSubmodule n lam ↔
      ∀ q : youngMultihomogeneousSubmodule n lam,
        q ∈ youngGramRadialWeightSubmodule n lam →
          (youngMultihomogeneousFischerCore n lam).inner q p = 0 := by
  constructor
  · intro hp q hq
    rw [youngMultihomogeneousFischerCore_inner]
    apply polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
    · exact (mem_traceFreeSubmodule _).mp hp
    · exact hq
  · intro hp
    rw [mem_jointHarmonicWeightSubmodule, mem_traceFreeSubmodule]
    intro i j
    apply (SpherePacking.Fischer.polynomialInner_self_eq_zero
      ((r + 1) * n) (traceOperator r n i j (p : PolynomialSpace r n))).mp
    rw [← polynomialInner_rowPairing_trace i j]
    let q : youngMultihomogeneousSubmodule n lam :=
      ⟨rowPairingPolynomial (n := n) i j *
          traceOperator r n i j (p : PolynomialSpace r n),
        rowPairing_mul_trace_mem_youngMultihomogeneousSubmodule
          lam p i j⟩
    have hq : q ∈ youngGramRadialWeightSubmodule n lam :=
      (youngGramRadialIdeal r n).mul_mem_right
        (traceOperator r n i j (p : PolynomialSpace r n))
        (rowPairingPolynomial_mem_youngGramRadialIdeal i j)
    simpa [youngMultihomogeneousFischerCore_inner, q] using hp q hq

theorem finrank_jointHarmonicWeight_add_finrank_youngGramRadialWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (JointHarmonicWeightSpace n lam) +
        Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  letI : InnerProductSpace.Core ℝ
      (youngMultihomogeneousSubmodule n lam) :=
    youngMultihomogeneousFischerCore n lam
  letI : NormedAddCommGroup (youngMultihomogeneousSubmodule n lam) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (youngMultihomogeneousSubmodule n lam) :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ
        (youngMultihomogeneousSubmodule n lam))
  have horth :
      (youngGramRadialWeightSubmodule n lam)ᗮ =
        jointHarmonicWeightSubmodule n lam := by
    ext p
    rw [Submodule.mem_orthogonal,
      mem_jointHarmonicWeight_iff_gramOrthogonal]
  have h :=
    (youngGramRadialWeightSubmodule n lam).finrank_add_finrank_orthogonal
  rw [horth, finrank_youngMultihomogeneousSubmodule] at h
  change Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) +
      Module.finrank ℝ (JointHarmonicWeightSpace n lam) =
        ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) at h
  simpa [Nat.add_comm] using h

theorem finrank_jointHarmonicWeight_eq_finrank_youngGramRadialWeightQuotient
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (JointHarmonicWeightSpace n lam) =
      Module.finrank ℝ (YoungGramRadialWeightQuotient n lam) := by
  have horth :=
    finrank_jointHarmonicWeight_add_finrank_youngGramRadialWeight
      (n := n) lam
  have hquot :=
    (youngGramRadialWeightSubmodule n lam).finrank_quotient_add_finrank
  rw [finrank_youngMultihomogeneousSubmodule] at hquot
  change Module.finrank ℝ (YoungGramRadialWeightQuotient n lam) +
      Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) =
        ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) at hquot
  omega

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungSameAxisTraceIdeal

open MetricCodes.Spherical.HigherHarmonicYoung

theorem homogeneousTraceFree_eq_iInf_ker {r n m : ℕ} :
    homogeneousTraceFreeSubmodule r n (m + 2) =
      ⨅ ij : Fin (r + 1) × Fin (r + 1),
        LinearMap.ker (homogeneousRowTrace (n := n) ij.1 ij.2 m) := by
  ext p
  simp only [mem_homogeneousTraceFreeSubmodule, Submodule.mem_iInf,
    LinearMap.mem_ker]
  constructor
  · intro h ij
    apply Subtype.ext
    exact h ij.1 ij.2
  · intro h i j
    exact congrArg (fun q : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) m => (q : PolynomialSpace r n)) (h (i, j))

theorem simultaneousHarmonicProjection_residual_mem_youngGramRadialIdeal
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
    ((p : PolynomialSpace r n) -
      ((simultaneousHarmonicProjection r n (m + 2) p).val :
        PolynomialSpace r n)) ∈ youngGramRadialIdeal r n := by
  let E := SpherePacking.Fischer.Homogeneous ((r + 1) * n) m
  let F := SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)
  letI : InnerProductSpace.Core ℝ E :=
    SpherePacking.Fischer.homogeneousInnerCore ((r + 1) * n) m
  letI : NormedAddCommGroup E :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ E)
  letI : InnerProductSpace.Core ℝ F :=
    SpherePacking.Fischer.homogeneousInnerCore ((r + 1) * n) (m + 2)
  letI : NormedAddCommGroup F :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ F :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ F)
  have hadjoint (i j : Fin (r + 1)) :
      (homogeneousRowTrace (n := n) i j m).adjoint =
        homogeneousRowPairingMultiplication (n := n) i j m := by
    symm
    apply (LinearMap.eq_adjoint_iff _ _).mpr
    intro a b
    change
      SpherePacking.Fischer.homogeneousInner ((r + 1) * n) (m + 2)
          (homogeneousRowPairingMultiplication i j m a) b =
        SpherePacking.Fischer.homogeneousInner ((r + 1) * n) m a
          (homogeneousRowTrace i j m b)
    rw [SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      homogeneousRowPairingMultiplication_apply,
      homogeneousRowTrace_apply]
    exact polynomialInner_rowPairing_trace i j
      (a : PolynomialSpace r n) (b : PolynomialSpace r n)
  let residual : F :=
    p - (simultaneousHarmonicProjection r n (m + 2) p).val
  have horth : residual ∈ (homogeneousTraceFreeSubmodule r n (m + 2))ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro q hq
    change
      @inner ℝ F _
        (p - (simultaneousHarmonicProjection r n (m + 2) p).val) q = 0
    rw [inner_sub_left]
    change
      SpherePacking.Fischer.homogeneousInner ((r + 1) * n) (m + 2) p q -
        SpherePacking.Fischer.homogeneousInner ((r + 1) * n) (m + 2)
          (simultaneousHarmonicProjection r n (m + 2) p).val q = 0
    rw [SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      simultaneousHarmonicProjection_polynomialInner p ⟨q, hq⟩]
    exact sub_self _
  rw [homogeneousTraceFree_eq_iInf_ker] at horth
  have hinf := Submodule.iInf_orthogonal
    (fun ij : Fin (r + 1) × Fin (r + 1) =>
      (LinearMap.ker (homogeneousRowTrace (n := n) ij.1 ij.2 m))ᗮ)
  simp_rw [Submodule.orthogonal_orthogonal] at hinf
  rw [hinf, Submodule.orthogonal_orthogonal] at horth
  simp_rw [LinearMap.orthogonal_ker, hadjoint] at horth
  have hle :
      (⨆ ij : Fin (r + 1) × Fin (r + 1),
        LinearMap.range
          (homogeneousRowPairingMultiplication (n := n) ij.1 ij.2 m)) ≤
      ((youngGramRadialIdeal r n).restrictScalars ℝ).comap
        (MvPolynomial.homogeneousSubmodule
          (Fin ((r + 1) * n)) ℝ (m + 2)).subtype := by
    apply iSup_le
    intro ij
    rintro _ ⟨q, rfl⟩
    exact (youngGramRadialIdeal r n).mul_mem_right
      (q : PolynomialSpace r n)
      (rowPairingPolynomial_mem_youngGramRadialIdeal ij.1 ij.2)
  exact hle horth

theorem simultaneousHarmonicProjection_eq_zero_iff_mem_youngGramRadialIdeal
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
    simultaneousHarmonicProjection r n (m + 2) p = 0 ↔
      (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n := by
  constructor
  · intro hp
    have hresidual :=
      simultaneousHarmonicProjection_residual_mem_youngGramRadialIdeal p
    have hzero :
        (((simultaneousHarmonicProjection r n (m + 2) p).val :
          PolynomialSpace r n)) = 0 :=
      congrArg (fun q : homogeneousTraceFreeSubmodule r n (m + 2) =>
        (q.val : PolynomialSpace r n)) hp
    simpa [hzero] using hresidual
  · intro hp
    apply Subtype.ext
    apply Subtype.ext
    apply (SpherePacking.Fischer.polynomialInner_self_eq_zero
      ((r + 1) * n)
      (((simultaneousHarmonicProjection r n (m + 2) p).val :
        PolynomialSpace r n))).mp
    calc
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n))
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n)) =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n)) :=
        simultaneousHarmonicProjection_polynomialInner p
          (simultaneousHarmonicProjection r n (m + 2) p)
      _ = 0 :=
        polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n)) (p : PolynomialSpace r n)
          (simultaneousHarmonicProjection_traceOperator p) hp

end HigherYoungSameAxisTraceIdeal

namespace HigherHarmonicYoung.ArbitraryRankHarmonicBranch

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungBranchingFibres
open MetricCodes.Spherical.HigherYoungSameAxisTraceIdeal
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem simultaneousHarmonicProjection_eq_zero_iff_gramIdeal
    {r n d : ℕ} (hd : 2 ≤ d)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) d) :
    simultaneousHarmonicProjection r n d p = 0 ↔
      (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  have hdm : d = m + 2 := by omega
  clear hm
  subst d
  exact simultaneousHarmonicProjection_eq_zero_iff_mem_youngGramRadialIdeal
    (r := r) (n := n) (m := m) p

def harmonicBranchOfHighestWeightSeed
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (seed : E →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n) lam) :
    E →ₗ[ℝ] HarmonicYoungSpace (n := n) lam :=
  (youngHarmonicLift lam).comp seed

end HigherHarmonicYoung.ArbitraryRankHarmonicBranch

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungProjectedRaiseInjectivity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem traceOperator_X_mul_coordinate {r n : ℕ}
    (a b row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    traceOperator r n a b
        (MvPolynomial.X (variableIndex row k) * p) =
      MvPolynomial.X (variableIndex row k) * traceOperator r n a b p +
        (if a = row then MvPolynomial.pderiv (variableIndex b k) p else 0) +
        (if b = row then MvPolynomial.pderiv (variableIndex a k) p else 0) := by
  classical
  simp only [traceOperator_apply, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X, Pi.single_apply,
    variableIndex_eq_iff_harmonicLift,
    map_add, Finset.sum_add_distrib]
  have hconstant (j : Fin n) :
      MvPolynomial.pderiv (variableIndex a j)
        (if row = b ∧ k = j then 1 else 0 : PolynomialSpace r n) = 0 := by
    split_ifs <;> simp
  simp only [hconstant, zero_mul, Finset.sum_const_zero, zero_add]
  have hbdelta :
      (∑ j : Fin n,
        (if row = b ∧ k = j then 1 else 0 : PolynomialSpace r n) *
          MvPolynomial.pderiv (variableIndex a j) p) =
        if b = row then MvPolynomial.pderiv (variableIndex a k) p else 0 := by
    by_cases hb : b = row
    · subst b
      simp
    · have hbr : row ≠ b := Ne.symm hb
      simp [hb, hbr]
  have hadelta :
      (∑ j : Fin n,
        (if row = a ∧ k = j then 1 else 0 : PolynomialSpace r n) *
          MvPolynomial.pderiv (variableIndex b j) p) =
        if a = row then MvPolynomial.pderiv (variableIndex b k) p else 0 := by
    by_cases ha : a = row
    · subst a
      simp
    · have har : row ≠ a := Ne.symm ha
      simp [ha, har]
  rw [hbdelta, hadelta, ← Finset.mul_sum]
  abel

end HigherYoungProjectedRaiseInjectivity

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem polarization_chain_commutator
    {r n : ℕ} (i j k : Fin (r + 1)) (hik : i ≠ k)
    (p : PolynomialSpace r n) :
    polarization r n i j (polarization r n j k p) =
      polarization r n i k p +
        polarization r n j k (polarization r n i j p) := by
  classical
  have hcross :
      (∑ a : Fin n,
        MvPolynomial.X (variableIndex i a) *
          polarization r n j k
            (MvPolynomial.pderiv (variableIndex j a) p)) =
        ∑ b : Fin n,
          MvPolynomial.X (variableIndex j b) *
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex k b) p) := by
    simp_rw [polarization_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex j a) (variableIndex k b) p]
    ring
  have hleft :
      polarization r n i j (polarization r n j k p) =
        polarization r n i k p +
          ∑ a : Fin n,
            MvPolynomial.X (variableIndex i a) *
              polarization r n j k
                (MvPolynomial.pderiv (variableIndex j a) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    simp [mul_add, Finset.sum_add_distrib, polarization_apply]
  have hright :
      polarization r n j k (polarization r n i j p) =
        ∑ b : Fin n,
          MvPolynomial.X (variableIndex j b) *
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex k b) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    have hki : k ≠ i := Ne.symm hik
    simp [hki]
  rw [hleft, hright, hcross]

theorem polarization_eq_zero_of_simpleRoots
    {r n : ℕ} (p : PolynomialSpace r n)
    (hsimple : ∀ a : Fin r,
      polarization r n a.castSucc a.succ p = 0)
    (i j : Fin (r + 1)) (hij : i < j) :
    polarization r n i j p = 0 := by
  induction hd : j.val - i.val using Nat.strong_induction_on
      generalizing i j with
  | ind d ih =>
    by_cases hstep : j.val = i.val + 1
    · let a : Fin r := ⟨i.val, by omega⟩
      have hfirst : a.castSucc = i := Fin.ext rfl
      have hsecond : a.succ = j := by
        apply Fin.ext
        simpa [a] using hstep.symm
      simpa [hfirst, hsecond] using hsimple a
    · let k : Fin (r + 1) := ⟨i.val + 1, by omega⟩
      have hik : i < k := by
        change i.val < k.val
        dsimp [k]
        omega
      have hkj : k < j := by
        change k.val < j.val
        dsimp [k]
        omega
      have hshort : j.val - k.val < d := by
        dsimp [k]
        omega
      have htail : polarization r n k j p = 0 :=
        ih (j.val - k.val) hshort k j hkj rfl
      let a : Fin r := ⟨i.val, by omega⟩
      have hfirst : a.castSucc = i := Fin.ext rfl
      have hsecond : a.succ = k := Fin.ext rfl
      have hhead : polarization r n i k p = 0 := by
        simpa [hfirst, hsecond] using hsimple a
      have hbracket := polarization_chain_commutator
        i k j (Fin.ne_of_lt hij) p
      rw [htail, map_zero, hhead, map_zero, add_zero] at hbracket
      exact hbracket.symm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankLowerRowBranching

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity

theorem polarization_polarization_commutator {r n : ℕ}
    (a b c d : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n a b (polarization r n c d p) =
      polarization r n c d (polarization r n a b p) +
        (if b = c then polarization r n a d p else 0) -
          (if d = a then polarization r n c b p else 0) := by
  classical
  have hcross :
      (∑ k : Fin n,
        MvPolynomial.X (variableIndex a k) *
          polarization r n c d
            (MvPolynomial.pderiv (variableIndex b k) p)) =
        ∑ l : Fin n,
          MvPolynomial.X (variableIndex c l) *
            polarization r n a b
              (MvPolynomial.pderiv (variableIndex d l) p) := by
    simp_rw [polarization_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex b k) (variableIndex d l) p]
    ring
  have hleft :
      polarization r n a b (polarization r n c d p) =
        (if b = c then polarization r n a d p else 0) +
          ∑ k : Fin n,
            MvPolynomial.X (variableIndex a k) *
              polarization r n c d
                (MvPolynomial.pderiv (variableIndex b k) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add]
    rw [Finset.sum_add_distrib]
    by_cases hbc : b = c
    · simp [hbc, polarization_apply]
    · simp [hbc]
  have hright :
      polarization r n c d (polarization r n a b p) =
        (if d = a then polarization r n c b p else 0) +
          ∑ l : Fin n,
            MvPolynomial.X (variableIndex c l) *
              polarization r n a b
                (MvPolynomial.pderiv (variableIndex d l) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add]
    rw [Finset.sum_add_distrib]
    by_cases hda : d = a
    · simp [hda, polarization_apply]
    · simp [hda]
  rw [hleft, hright, hcross]
  abel

end ArbitraryRankLowerRowBranching

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

theorem rowAxisPolynomial_smul {r n : ℕ}
    (i : Fin (r + 1)) (c : ℝ)
    (v : SpherePacking.Euclidean n) :
    rowAxisPolynomial i (c • v) = c • rowAxisPolynomial i v := by
  rw [rowAxisPolynomial_eq_sum, rowAxisPolynomial_eq_sum,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change
    MvPolynomial.C (c * v k) * MvPolynomial.X (variableIndex i k) =
      c • (MvPolynomial.C (v k) * MvPolynomial.X (variableIndex i k))
  rw [map_mul, MvPolynomial.C_mul']
  exact smul_mul_assoc c _ _

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace MultiplicityFreeClebsch

theorem youngClebschLower_adjoint_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschLower mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q) =
      projectedCoordinateRaise lam mu hdeg row v q := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : (∑ j : Fin n, v j • b j) = v := by
    simpa [b] using b.sum_repr v
  calc
    (youngClebschLower mu lam hdeg row).adjoint (v ⊗ₜ[ℝ] q) =
        (youngClebschLower mu lam hdeg row).adjoint
          ((∑ j : Fin n, v j • b j) ⊗ₜ[ℝ] q) := by rw [hv]
    _ = ∑ j : Fin n,
        v j • (youngClebschLower mu lam hdeg row).adjoint
          (b j ⊗ₜ[ℝ] q) := by
      rw [TensorProduct.sum_tmul, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← TensorProduct.smul_tmul', map_smul]
    _ = ∑ j : Fin n,
        v j • projectedCoordinateRaise lam mu hdeg row (b j) q := by
      apply Finset.sum_congr rfl
      intro j _
      rw [youngClebschLower_adjoint_basis_tmul]
    _ = projectedCoordinateRaiseAxis lam mu hdeg row q
          (∑ j : Fin n, v j • b j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    _ = projectedCoordinateRaise lam mu hdeg row v q := by rw [hv]; rfl

end MultiplicityFreeClebsch

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace FullRankClebschProbabilities

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherHarmonicYoung.MultiplicityFreeClebsch

theorem normalizedYoungClebschLower_adjoint_tmul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschLower mu lam hdeg row p,
        youngClebschLower mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ)
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (normalizedYoungClebschLower mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q) =
      (Real.sqrt c)⁻¹ •
        projectedCoordinateRaise lam mu hdeg row v q := by
  apply ext_inner_left ℝ
  intro w
  calc
    ⟪w, (normalizedYoungClebschLower mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ =
      ⟪normalizedYoungClebschLower mu lam hdeg row c hc hgram w,
        v ⊗ₜ[ℝ] q⟫_ℝ :=
      LinearMap.adjoint_inner_right
        (normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap
        w (v ⊗ₜ[ℝ] q)
    _ = (Real.sqrt c)⁻¹ *
      ⟪youngClebschLower mu lam hdeg row w, v ⊗ₜ[ℝ] q⟫_ℝ := by
      change
        ⟪((normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap)
          w, v ⊗ₜ[ℝ] q⟫_ℝ = _
      rw [normalizedYoungClebschLower_toLinearMap,
        LinearMap.smul_apply, real_inner_smul_left]
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, (youngClebschLower mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right]
      rfl
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, projectedCoordinateRaise lam mu hdeg row v q⟫_ℝ := by
      rw [youngClebschLower_adjoint_tmul]
    _ = ⟪w, (Real.sqrt c)⁻¹ •
        projectedCoordinateRaise lam mu hdeg row v q⟫_ℝ :=
      (real_inner_smul_right _ _ _).symm

theorem normalizedYoungClebschRaise_adjoint_tmul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschRaise mu lam hdeg row p,
        youngClebschRaise mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ)
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q) =
      (Real.sqrt c)⁻¹ •
        projectedCoordinateLower lam mu hdeg row v q := by
  apply ext_inner_left ℝ
  intro w
  calc
    ⟪w, (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ =
      ⟪normalizedYoungClebschRaise mu lam hdeg row c hc hgram w,
        v ⊗ₜ[ℝ] q⟫_ℝ :=
      LinearMap.adjoint_inner_right
        (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap
        w (v ⊗ₜ[ℝ] q)
    _ = (Real.sqrt c)⁻¹ *
      ⟪youngClebschRaise mu lam hdeg row w, v ⊗ₜ[ℝ] q⟫_ℝ := by
      change
        ⟪((normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap)
          w, v ⊗ₜ[ℝ] q⟫_ℝ = _
      rw [normalizedYoungClebschRaise_toLinearMap,
        LinearMap.smul_apply, real_inner_smul_left]
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, (youngClebschRaise mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right]
      rfl
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, projectedCoordinateLower lam mu hdeg row v q⟫_ℝ := by
      rw [youngClebschRaise_adjoint_tmul]
    _ = ⟪w, (Real.sqrt c)⁻¹ •
        projectedCoordinateLower lam mu hdeg row v q⟫_ℝ :=
      (real_inner_smul_right _ _ _).symm

end FullRankClebschProbabilities

end

end HigherHarmonicYoung

namespace HigherChannel

noncomputable section

open scoped BigOperators

def raiseWeight {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (ℓ : Fin (r + 1)) : Fin (r + 1) → ℕ :=
  Function.update lam ℓ (lam ℓ + 1)

@[simp] theorem ambientShift_raiseWeight_self {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) :
    ambientShift n (raiseWeight lam ℓ) ℓ = ambientShift n lam ℓ + 1 := by
  simp [ambientShift, raiseWeight]
  ring

@[simp] theorem ambientShift_raiseWeight_other {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ j : Fin (r + 1)) (hj : j ≠ ℓ) :
    ambientShift n (raiseWeight lam ℓ) j = ambientShift n lam j := by
  simp [ambientShift, raiseWeight, hj]

def weylEdgeRatio {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) : ℝ :=
  let L := ambientShift n lam ℓ
  let rho := wallShift n r
  ((L + 1) * (L + rho) / (L * (L + 1 - rho))) *
    ∏ q : Fin r,
      (((L + 1) ^ 2 - ambientShift n lam (ℓ.succAbove q) ^ 2) /
        (L ^ 2 - ambientShift n lam (ℓ.succAbove q) ^ 2))

theorem plusProbability_eq_weylEdgeRatio_mul_minus {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu)
    (hraise : FiniteInterlacing n (raiseWeight lam ℓ) mu) :
    plusProbability n lam mu ℓ =
      weylEdgeRatio n lam ℓ *
        minusProbability n (raiseWeight lam ℓ) mu ℓ := by
  have hL : ambientShift n lam ℓ ≠ 0 := (h.ambientShift_pos ℓ).ne'
  have hLp : ambientShift n lam ℓ + 1 ≠ 0 := by
    linarith [h.ambientShift_pos ℓ]
  have hwall : ambientShift n lam ℓ + 1 - wallShift n r ≠ 0 := by
    have hle := h.wallShift_le_ambientShift ℓ
    linarith
  have hbase :
      (∏ q : Fin r,
        (ambientShift n lam ℓ ^ 2 -
          ambientShift n lam (ℓ.succAbove q) ^ 2)) ≠ 0 := by
    intro hz
    apply h.activeDenominator_ne_zero ℓ
    simp [activeDenominator, hz]
  have htarget :
      (∏ q : Fin r,
        ((ambientShift n lam ℓ + 1) ^ 2 -
          ambientShift n lam (ℓ.succAbove q) ^ 2)) ≠ 0 := by
    intro hz
    apply hraise.activeDenominator_ne_zero ℓ
    unfold activeDenominator
    simp_rw [ambientShift_raiseWeight_self,
      ambientShift_raiseWeight_other lam ℓ _ (Fin.succAbove_ne ℓ _)]
    rw [hz]
    ring
  unfold plusProbability minusProbability weylEdgeRatio activeDenominator
  simp_rw [ambientShift_raiseWeight_self,
    ambientShift_raiseWeight_other lam ℓ _ (Fin.succAbove_ne ℓ _)]
  have hstabilizer :
      (∏ m : Fin r,
        ((ambientShift n lam ℓ + 1 - 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2)) =
      ∏ m : Fin r,
        ((ambientShift n lam ℓ + 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2) := by
    apply Finset.prod_congr rfl
    intro m _
    ring
  rw [hstabilizer, Finset.prod_div_distrib]
  field_simp [hL, hLp, hwall, hbase, htarget]

theorem FiniteInterlacing.antitone_ambient {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) : Antitone lam := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (h.2 i).2.trans (h.2 i).1

def pairEdgeRatio {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ j : Fin (r + 1)) : ℝ :=
  ((L ℓ + 1) ^ 2 - L j ^ 2) / (L ℓ ^ 2 - L j ^ 2)

theorem pairFactor_eq_shifted {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    HigherHierarchy.Weyl.pairFactor n lam i j =
      ((ambientShift n lam i - ambientShift n lam j) /
        ((j.val : ℝ) - (i.val : ℝ))) *
      ((ambientShift n lam i + ambientShift n lam j) /
        ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2)) := by
  unfold HigherHierarchy.Weyl.pairFactor ambientShift
  congr 1 <;> congr 1 <;> ring

theorem pairFactor_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ i j : Fin (r + 1)) (hij : i < j)
    (h : FiniteInterlacing n lam mu) :
    HigherHierarchy.Weyl.pairFactor n (raiseWeight lam ℓ) i j =
      HigherHierarchy.Weyl.pairFactor n lam i j *
        (if i = ℓ then pairEdgeRatio (ambientShift n lam) ℓ j
          else if j = ℓ then pairEdgeRatio (ambientShift n lam) ℓ i
          else 1) := by
  have hidx : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    linarith
  have hsum :=
    (HigherHierarchy.Weyl.sumDenominator_pos h.1 i j).ne'
  by_cases hi : i = ℓ
  · subst i
    have hj : j ≠ ℓ := ne_of_gt hij
    have hcoord :
        ambientShift n lam ℓ ^ 2 - ambientShift n lam j ^ 2 ≠ 0 := by
      have hlt := h.ambientShift_strictAnti hij
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos j]
    rw [pairFactor_eq_shifted, pairFactor_eq_shifted]
    simp [pairEdgeRatio, ambientShift_raiseWeight_self,
      ambientShift_raiseWeight_other lam ℓ j hj]
    field_simp [hidx, hsum, hcoord]
    ring
  · by_cases hj : j = ℓ
    · subst j
      have hcoord :
          ambientShift n lam ℓ ^ 2 - ambientShift n lam i ^ 2 ≠ 0 := by
        have hlt := h.ambientShift_strictAnti hij
        nlinarith [h.ambientShift_pos i, h.ambientShift_pos ℓ]
      rw [pairFactor_eq_shifted, pairFactor_eq_shifted]
      simp [pairEdgeRatio, ambientShift_raiseWeight_self,
        ambientShift_raiseWeight_other lam ℓ i hi, hi]
      field_simp [hidx, hsum, hcoord]
      ring
    · rw [pairFactor_eq_shifted, pairFactor_eq_shifted]
      simp [ambientShift_raiseWeight_other lam ℓ i hi,
        ambientShift_raiseWeight_other lam ℓ j hj, hi, hj]

theorem incidentPairProduct {r : ℕ}
    (ℓ : Fin (r + 1)) (w : Fin (r + 1) → ℝ) :
    (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
      if i < j then
        (if i = ℓ then w j else if j = ℓ then w i else 1)
      else 1) =
        ∏ j ∈ Finset.univ.erase ℓ, w j := by
  classical
  let p : (Fin (r + 1) × Fin (r + 1)) → Prop :=
    fun z => z.1 < z.2 ∧ (z.1 = ℓ ∨ z.2 = ℓ)
  let other : (Fin (r + 1) × Fin (r + 1)) → Fin (r + 1) :=
    fun z => if z.1 = ℓ then z.2 else z.1
  have hrewrite :
      (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        if i < j then
          (if i = ℓ then w j else if j = ℓ then w i else 1)
        else 1) =
      ∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter p,
        w (other z) := by
    rw [Finset.prod_filter]
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    dsimp [p, other]
    by_cases hij : i < j <;> by_cases hi : i = ℓ <;>
      by_cases hj : j = ℓ <;> simp [hij, hi, hj]
  rw [hrewrite]
  symm
  refine Finset.prod_bij
    (fun j _ => if j < ℓ then (j, ℓ) else (ℓ, j))
    (fun j hj => ?_) (fun i hi j hj hij => ?_)
    (fun z hz => ?_) (fun j hj => ?_)
  · have hne : j ≠ ℓ := (Finset.mem_erase.mp hj).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [p]
    split_ifs with hlt
    · exact ⟨hlt, Or.inr rfl⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne), Or.inl rfl⟩
  · have hi' : i ≠ ℓ := (Finset.mem_erase.mp hi).1
    have hj' : j ≠ ℓ := (Finset.mem_erase.mp hj).1
    split_ifs at hij with hil hjl
    · exact congrArg Prod.fst hij
    · exact False.elim (hi' (congrArg Prod.fst hij))
    · exact False.elim (hj' (congrArg Prod.fst hij).symm)
    · exact congrArg Prod.snd hij
  · rcases z with ⟨a, b⟩
    obtain ⟨hab, hside⟩ := (Finset.mem_filter.mp hz).2
    rcases hside with ha | hb
    · change a = ℓ at ha
      change a < b at hab
      subst a
      refine ⟨b, ?_, ?_⟩
      · simp [ne_of_gt hab]
      · have hnot : ¬b < ℓ := not_lt_of_ge hab.le
        simp [hnot]
    · change b = ℓ at hb
      change a < b at hab
      subst b
      refine ⟨a, ?_, ?_⟩
      · simp [ne_of_lt hab]
      · simp [hab]
  · dsimp [other]
    by_cases hlt : j < ℓ
    · simp [hlt, ne_of_lt hlt]
    · simp [hlt]

def rowEdgeRatio {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) : ℝ :=
  let L := ambientShift n lam ℓ
  let rho := wallShift n r
  ((L + 1) * (L + rho)) / (L * (L + 1 - rho))

theorem tailLength_cast_eq_shifted {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) :
    (lam ℓ : ℝ) +
        (HigherHierarchy.Weyl.tailLength n r ℓ : ℝ) + 1 =
      ambientShift n lam ℓ + wallShift n r := by
  have hℓ : ℓ.val ≤ r := by omega
  have h₁ : ℓ.val ≤ n := by omega
  have h₂ : r ≤ n - ℓ.val := by omega
  have h₃ : 3 ≤ n - ℓ.val - r := by omega
  unfold HigherHierarchy.Weyl.tailLength ambientShift wallShift
  rw [Nat.cast_sub h₃, Nat.cast_sub h₂, Nat.cast_sub h₁]
  push_cast
  ring

theorem rowTail_cast_eq_shifted {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) :
    (lam ℓ : ℝ) + (HigherHierarchy.Weyl.rowTail ℓ : ℝ) + 1 =
      ambientShift n lam ℓ + 1 - wallShift n r := by
  have hℓ : ℓ.val ≤ r := by omega
  unfold HigherHierarchy.Weyl.rowTail ambientShift wallShift
  rw [Nat.cast_sub hℓ]
  ring

theorem rowFactor_raiseWeight_self {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) ℓ =
      HigherHierarchy.Weyl.rowFactor n lam ℓ * rowEdgeRatio n lam ℓ := by
  have hrow :=
    HigherHierarchy.Weyl.rowFactor_update_succ_self h.1 lam ℓ
  change HigherHierarchy.Weyl.rowFactor n
    (Function.update lam ℓ (lam ℓ + 1)) ℓ = _
  rw [hrow]
  rw [tailLength_cast_eq_shifted h.1 lam ℓ,
    rowTail_cast_eq_shifted (n := n) lam ℓ]
  have hL : ambientShift n lam ℓ ≠ 0 :=
    (h.ambientShift_pos ℓ).ne'
  have hlin :
      2 * (lam ℓ : ℝ) + (n : ℝ) -
        2 * ((ℓ.val + 1 : ℕ) : ℝ) ≠ 0 := by
    push_cast
    intro hz
    apply hL
    unfold ambientShift
    linarith
  have hlinearRatio :
      (2 * (lam ℓ : ℝ) + (n : ℝ) -
        2 * ((ℓ.val + 1 : ℕ) : ℝ) + 2) /
        (2 * (lam ℓ : ℝ) + (n : ℝ) -
          2 * ((ℓ.val + 1 : ℕ) : ℝ)) =
        (ambientShift n lam ℓ + 1) / ambientShift n lam ℓ := by
    apply (div_eq_div_iff hlin hL).2
    unfold ambientShift
    push_cast
    ring
  rw [hlinearRatio]
  unfold rowEdgeRatio
  rw [mul_assoc, ← mul_div_mul_comm]

theorem rowFactor_raiseWeight_other {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ i : Fin (r + 1)) (hi : i ≠ ℓ) :
    HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) i =
      HigherHierarchy.Weyl.rowFactor n lam i := by
  exact HigherHierarchy.Weyl.rowFactor_update_succ_ne n lam ℓ i hi

theorem rowFactorProduct_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    (∏ i : Fin (r + 1),
      HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) i) =
      (∏ i : Fin (r + 1), HigherHierarchy.Weyl.rowFactor n lam i) *
        rowEdgeRatio n lam ℓ := by
  classical
  calc
    (∏ i : Fin (r + 1),
      HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) i) =
      ∏ i : Fin (r + 1),
        (HigherHierarchy.Weyl.rowFactor n lam i *
          if i = ℓ then rowEdgeRatio n lam ℓ else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = ℓ
        · subst i
          simp [rowFactor_raiseWeight_self h ℓ]
        · simp [rowFactor_raiseWeight_other lam ℓ i hi, hi]
    _ = (∏ i : Fin (r + 1), HigherHierarchy.Weyl.rowFactor n lam i) *
          ∏ i : Fin (r + 1), if i = ℓ then rowEdgeRatio n lam ℓ else 1 := by
        rw [Finset.prod_mul_distrib]
    _ = (∏ i : Fin (r + 1), HigherHierarchy.Weyl.rowFactor n lam i) *
          rowEdgeRatio n lam ℓ := by simp

theorem pairEdgeRatio_prod_erase_eq {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ j ∈ Finset.univ.erase ℓ, pairEdgeRatio L ℓ j) =
      ∏ q : Fin r, pairEdgeRatio L ℓ (ℓ.succAbove q) := by
  classical
  symm
  refine Finset.prod_bij (fun j _ => ℓ.succAbove j)
    (fun j _ => ?_) (fun i _ j _ hij => ?_) (fun j hj => ?_)
    (fun _ _ => rfl)
  · simp [Fin.succAbove_ne]
  · exact Fin.succAbove_right_injective hij
  · obtain ⟨hj', _⟩ := Finset.mem_erase.mp hj
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨i, Finset.mem_univ i, hi⟩

theorem pairFactorProduct_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu) :
    (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
      if i < j then
        HigherHierarchy.Weyl.pairFactor n (raiseWeight lam ℓ) i j
      else 1) =
      (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
      ∏ q : Fin r,
        pairEdgeRatio (ambientShift n lam) ℓ (ℓ.succAbove q) := by
  classical
  calc
    (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
      if i < j then
        HigherHierarchy.Weyl.pairFactor n (raiseWeight lam ℓ) i j
      else 1) =
      ∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        ((if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
          (if i < j then
            (if i = ℓ then pairEdgeRatio (ambientShift n lam) ℓ j
              else if j = ℓ then pairEdgeRatio (ambientShift n lam) ℓ i
              else 1)
          else 1)) := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        by_cases hij : i < j
        · simp only [if_pos hij]
          exact pairFactor_raiseWeight ℓ i j hij h
        · simp [hij]
    _ = (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
          if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
        (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
          if i < j then
            (if i = ℓ then pairEdgeRatio (ambientShift n lam) ℓ j
              else if j = ℓ then pairEdgeRatio (ambientShift n lam) ℓ i
              else 1)
          else 1) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
          if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
        ∏ j ∈ Finset.univ.erase ℓ,
          pairEdgeRatio (ambientShift n lam) ℓ j := by
        rw [incidentPairProduct]
    _ = _ := by rw [pairEdgeRatio_prod_erase_eq]

theorem weylDimension_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu) :
    HigherHierarchy.Weyl.dimension n (raiseWeight lam ℓ) =
      HigherHierarchy.Weyl.dimension n lam * weylEdgeRatio n lam ℓ := by
  unfold HigherHierarchy.Weyl.dimension
  rw [rowFactorProduct_raiseWeight h ℓ,
    pairFactorProduct_raiseWeight ℓ h]
  unfold weylEdgeRatio rowEdgeRatio pairEdgeRatio
  ring

theorem actual_weyl_detailed_balance {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu)
    (hraise : FiniteInterlacing n (raiseWeight lam ℓ) mu) :
    HigherHierarchy.Weyl.dimension n lam * plusProbability n lam mu ℓ =
      HigherHierarchy.Weyl.dimension n (raiseWeight lam ℓ) *
        minusProbability n (raiseWeight lam ℓ) mu ℓ := by
  rw [plusProbability_eq_weylEdgeRatio_mul_minus ℓ h hraise,
    weylDimension_raiseWeight ℓ h]
  ring

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology
open MetricCodes.Spherical.HigherHierarchy

def flooredCoordinates {I : Type*} (a : I → ℝ) (n : ℕ) : I → ℕ :=
  fun i => ⌊a i * (n : ℝ)⌋₊

theorem tendsto_flooredCoordinates_ratio {I : Type*}
    (a : I → ℝ) (i : I) (ha : 0 ≤ a i) :
    Tendsto
      (fun n : ℕ => (flooredCoordinates a n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)) := by
  simpa [flooredCoordinates, Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_wallShift_div (r : ℕ) :
    Tendsto (fun n : ℕ => wallShift n r / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hdimension := SpherePacking.tendsto_natCast_div_self
  have hrow := tendsto_const_div_atTop_nhds_zero_nat ((r : ℝ) + 1)
  convert (hdimension.div_const (2 : ℝ)).sub hrow using 1
  · ext n
    simp only [wallShift, div_eq_mul_inv]
    ring
  · ring_nf

#print axioms tendsto_wallShift_div

end

end HigherChannel

end Spherical
end MetricCodes

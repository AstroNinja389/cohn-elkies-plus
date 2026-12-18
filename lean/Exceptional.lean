import Amplification

/-!
# Exceptional internal pairs of signed tuples

The positions of the two entries of each ordered pair are separate slots.
We first prove that any two distinct slots have joint law p ⊗ p and then
bound the discarded mass by a union bound over ordered pairs of slots.
-/

open Finset
noncomputable section
namespace GaussianAmplification

variable {α : Type*} {m : ℕ}

/-- The positive slot has sign true and the negative slot has sign false. -/
abbrev Slot (m : ℕ) := Fin m × Bool

/-- Value of the sample at one signed position. -/
def sample (X : Tuple m α) (i : Slot m) : α :=
  if i.2 then (X i.1).1 else (X i.1).2

/-- Keep precisely the tuples with no exceptional pair of distinct positions.
Repeated values at different positions are still tested. -/
def goodTuple (bad : α → α → Prop) (X : Tuple m α) : Prop :=
  ∀ i j : Slot m, i ≠ j → ¬bad (sample X i) (sample X j)

instance (bad : α → α → Prop) [DecidableRel bad] :
    DecidablePred (goodTuple (m := m) bad) := by
  intro X
  unfold goodTuple
  infer_instance

private def slotsEquiv : Tuple m α ≃ (Slot m → α) where
  toFun := sample
  invFun f i := (f (i, true), f (i, false))
  left_inv X := by funext i; simp [sample]
  right_inv f := by
    funext i
    rcases i with ⟨i, b⟩
    cases b <;> simp [sample]

variable [Fintype α]

/-- Probability that two independent draws form an exceptional ordered pair. -/
def exceptionalProb (p : Law α) (bad : α → α → Prop) [DecidableRel bad] : ℝ :=
  ∑ x, ∑ y, if bad x y then p.w x * p.w y else 0

private lemma pair_weight (p : Law α) (X : Tuple m α) :
    (p.pairs m).w X = ∏ i : Slot m, p.w (sample X i) := by
  rw [Fintype.prod_prod_type]
  simp [Law.pairs, sample]

/-- Independence of two slots, in the product test function formulation. -/
theorem pair_marginal (p : Law α) {i j : Slot m} (hij : i ≠ j) (f g : α → ℝ) :
    (∑ X : Tuple m α, (p.pairs m).w X * f (sample X i) * g (sample X j)) =
      (∑ x, p.w x * f x) * (∑ y, p.w y * g y) := by
  let F (k : Slot m) (x : α) :=
    p.w x * (if i = k then f x else 1) * (if j = k then g x else 1)
  calc
    _ = ∑ Y : Slot m → α, ∏ k, F k (Y k) := by
      refine Fintype.sum_equiv slotsEquiv _ _ fun X => ?_
      simp only [slotsEquiv, Equiv.coe_fn_mk, F, prod_mul_distrib,
        Fintype.prod_ite_eq, pair_weight]
    _ = ∏ k, ∑ x, F k x := (Fintype.prod_sum F).symm
    _ = ∏ k : Slot m, ((if i = k then ∑ x, p.w x * f x else 1) *
        (if j = k then ∑ y, p.w y * g y else 1)) := by
      refine prod_congr rfl fun k _ => ?_
      by_cases hi : i = k
      · subst k
        simp [F, hij.symm]
      by_cases hj : j = k
      · simp [F, hi, hj]
      simp [F, hi, hj, p.total]
    _ = _ := by rw [prod_mul_distrib, Fintype.prod_ite_eq, Fintype.prod_ite_eq]

#print axioms pair_marginal

/-- Each ordered pair of distinct slots has exactly the single-pair error. -/
theorem slot_exceptional_prob (p : Law α) (bad : α → α → Prop) [DecidableRel bad]
    {i j : Slot m} (hij : i ≠ j) :
    (∑ X : Tuple m α, if bad (sample X i) (sample X j) then (p.pairs m).w X else 0) =
      exceptionalProb p bad := by
  classical
  let δ (x y : α) : ℝ := if x = y then 1 else 0
  let B (x y : α) : ℝ := if bad x y then 1 else 0
  calc
    _ = ∑ x, ∑ X : Tuple m α,
        (p.pairs m).w X * δ x (sample X i) * B x (sample X j) := by
      rw [sum_comm]
      refine sum_congr rfl fun X _ => ?_
      rw [sum_eq_single (sample X i)]
      · simp [δ, B, mul_ite]
      · intro y _ hy
        simp [δ, hy]
      · simp
    _ = ∑ x, (∑ y, p.w y * δ x y) * (∑ y, p.w y * B x y) :=
      sum_congr rfl fun x _ => pair_marginal p hij (δ x) (B x)
    _ = _ := by simp [exceptionalProb, δ, B, mul_ite, mul_sum]

#print axioms slot_exceptional_prob

/-- The loss on one side of the restricted amplification estimate. No symmetry
or diagonal assumption is required of the exceptional relation. -/
theorem lost_goodTuple_le (p : Law α) (bad : α → α → Prop) [DecidableRel bad] (m : ℕ) :
    lost (p.pairs m) (goodTuple bad) ≤ (2 * (m : ℝ))^2 * exceptionalProb p bad := by
  let W (X : Tuple m α) (z : Slot m × Slot m) :=
    if z.1 ≠ z.2 ∧ bad (sample X z.1) (sample X z.2) then (p.pairs m).w X else 0
  have hW (X : Tuple m α) (z : Slot m × Slot m) : 0 ≤ W X z :=
    ite_nonneg ((p.pairs m).nonneg X) le_rfl
  have hB : 0 ≤ exceptionalProb p bad :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      ite_nonneg (mul_nonneg (p.nonneg x) (p.nonneg y)) le_rfl
  calc
    _ ≤ ∑ X, ∑ z, W X z := by
      unfold lost
      refine sum_le_sum fun X _ => ?_
      by_cases h : goodTuple bad X
      · rw [ite_eq_left h]
        exact sum_nonneg fun z _ => hW X z
      rw [ite_eq_right h]
      unfold goodTuple at h
      push Not at h
      obtain ⟨i, j, hij, hbad⟩ := h
      have hw : W X (i, j) = (p.pairs m).w X := ite_eq_left ⟨hij, hbad⟩
      exact hw.ge.trans (single_le_sum (f := W X) (fun z _ => hW X z) (mem_univ (i,j)))
    _ = ∑ z, ∑ X, W X z := sum_comm
    _ ≤ ∑ _z : Slot m × Slot m, exceptionalProb p bad := by
      refine sum_le_sum fun ⟨i, j⟩ _ => ?_
      by_cases hij : i = j
      · simpa [W, hij] using hB
      simpa only [W, hij, ne_eq, not_false_eq_true, true_and] using
        (slot_exceptional_prob p bad hij).le
    _ = _ := by
      simp only [sum_const, card_univ, Slot, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

#print axioms lost_goodTuple_le

end GaussianAmplification

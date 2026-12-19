/-
Adapted for Lean 4.37 from OpenAI, MetricCodes.lean.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean
SPDX-License-Identifier: Apache-2.0
Original line ranges 59114–62330.
-/
import OpenMetric07

set_option maxHeartbeats 800000


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace MetricCodes

namespace Spherical

namespace HigherHarmonicYoung

noncomputable section

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonPathCommutator

open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

def upperPolarizationPathCommutator {r n : ℕ}
    (a b : Fin (r + 1)) :
    List (Fin (r + 1)) →
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
  | [] => 0
  | [_] => 0
  | i :: j :: tail =>
      (polarization r n j i).comp
          (upperPolarizationPathCommutator a b (j :: tail)) +
        (if b = j then
          (polarization r n a i).comp
            (lowerPolarizationPath (j :: tail))
        else 0) -
        (if i = a then
          (polarization r n j b).comp
            (lowerPolarizationPath (j :: tail))
        else 0)

@[simp] theorem upperPolarizationPathCommutator_nil
    {r n : ℕ} (a b : Fin (r + 1)) :
    upperPolarizationPathCommutator (n := n) a b [] = 0 := rfl

@[simp] theorem upperPolarizationPathCommutator_singleton
    {r n : ℕ} (a b i : Fin (r + 1)) :
    upperPolarizationPathCommutator (n := n) a b [i] = 0 := rfl

theorem polarization_lowerPolarizationPath_commutator
    {r n : ℕ} (a b : Fin (r + 1))
    (path : List (Fin (r + 1))) (p : PolynomialSpace r n) :
    polarization r n a b (lowerPolarizationPath path p) =
      lowerPolarizationPath path (polarization r n a b p) +
        upperPolarizationPathCommutator a b path p := by
  induction path generalizing p with
  | nil => simp [lowerPolarizationPath]
  | cons i rest ih =>
      cases rest with
      | nil => simp [lowerPolarizationPath]
      | cons j tail =>
          change
            polarization r n a b
                (polarization r n j i
                  (lowerPolarizationPath (j :: tail) p)) =
              polarization r n j i
                  (lowerPolarizationPath (j :: tail)
                    (polarization r n a b p)) +
                ((polarization r n j i).comp
                    (upperPolarizationPathCommutator a b (j :: tail)) +
                  (if b = j then
                    (polarization r n a i).comp
                      (lowerPolarizationPath (j :: tail))
                  else 0) -
                  (if i = a then
                    (polarization r n j b).comp
                      (lowerPolarizationPath (j :: tail))
                  else 0)) p
          rw [polarization_polarization_commutator,
            ih (p := p)]
          simp only [map_add, LinearMap.sub_apply,
            LinearMap.add_apply, LinearMap.comp_apply]
          split_ifs <;> simp <;> abel

theorem lowerPolarizationPath_append_cons_apply
    {r n : ℕ} (front : List (Fin (r + 1)))
    (middle : Fin (r + 1)) (suffix : List (Fin (r + 1)))
    (p : PolynomialSpace r n) :
    lowerPolarizationPath (front ++ middle :: suffix) p =
      lowerPolarizationPath (front ++ [middle])
        (lowerPolarizationPath (middle :: suffix) p) := by
  induction front generalizing p with
  | nil => simp [lowerPolarizationPath]
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          change
            polarization r n j i
                (lowerPolarizationPath
                  ((j :: tail) ++ middle :: suffix) p) =
              polarization r n j i
                (lowerPolarizationPath
                  ((j :: tail) ++ [middle])
                  (lowerPolarizationPath (middle :: suffix) p))
          rw [ih]

theorem upperPolarizationPathCommutator_eq_zero_of_le
    {r n : ℕ} (a b : Fin (r + 1)) (hab : a < b)
    (path : List (Fin (r + 1)))
    (hpath : path.Pairwise (· < ·))
    (hle : ∀ i ∈ path, i ≤ a) :
    upperPolarizationPathCommutator (n := n) a b path = 0 := by
  induction path with
  | nil => rfl
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          have hij : i < j :=
            (List.pairwise_cons.mp hpath).1 j (by simp)
          have hrest : (j :: tail).Pairwise (· < ·) :=
            (List.pairwise_cons.mp hpath).2
          have hrestle : ∀ q ∈ (j :: tail), q ≤ a := by
            intro q hq
            exact hle q (by simp [hq])
          have hjle : j ≤ a := hrestle j (by simp)
          have hbj : b ≠ j := ne_of_gt (lt_of_le_of_lt hjle hab)
          have hia : i ≠ a := ne_of_lt (lt_of_lt_of_le hij hjle)
          change
            (polarization r n j i).comp
                (upperPolarizationPathCommutator a b (j :: tail)) +
              (if b = j then
                (polarization r n a i).comp
                  (lowerPolarizationPath (j :: tail))
              else 0) -
              (if i = a then
                (polarization r n j b).comp
                  (lowerPolarizationPath (j :: tail))
              else 0) = 0
          rw [ih hrest hrestle, if_neg hbj, if_neg hia]
          simp

theorem upperPolarizationPathCommutator_eq_zero_of_ge
    {r n : ℕ} (a b : Fin (r + 1)) (hab : a < b)
    (path : List (Fin (r + 1)))
    (hpath : path.Pairwise (· < ·))
    (hge : ∀ i ∈ path, b ≤ i) :
    upperPolarizationPathCommutator (n := n) a b path = 0 := by
  induction path with
  | nil => rfl
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          have hij : i < j :=
            (List.pairwise_cons.mp hpath).1 j (by simp)
          have hrest : (j :: tail).Pairwise (· < ·) :=
            (List.pairwise_cons.mp hpath).2
          have hrestge : ∀ q ∈ (j :: tail), b ≤ q := by
            intro q hq
            exact hge q (by simp [hq])
          have hbi : b ≤ i := hge i (by simp)
          have hbj : b ≠ j := ne_of_lt (lt_of_le_of_lt hbi hij)
          have hia : i ≠ a := ne_of_gt (lt_of_lt_of_le hab hbi)
          change
            (polarization r n j i).comp
                (upperPolarizationPathCommutator a b (j :: tail)) +
              (if b = j then
                (polarization r n a i).comp
                  (lowerPolarizationPath (j :: tail))
              else 0) -
              (if i = a then
                (polarization r n j b).comp
                  (lowerPolarizationPath (j :: tail))
              else 0) = 0
          rw [ih hrest hrestge, if_neg hbj, if_neg hia]
          simp

theorem polarization_lowerPolarizationPath_commute_prefix
    {r n : ℕ} (a b : Fin (r + 1)) (hab : a < b)
    (path : List (Fin (r + 1)))
    (hpath : path.Pairwise (· < ·))
    (hle : ∀ i ∈ path, i ≤ a)
    (p : PolynomialSpace r n) :
    polarization r n a b (lowerPolarizationPath path p) =
      lowerPolarizationPath path (polarization r n a b p) := by
  rw [polarization_lowerPolarizationPath_commutator,
    upperPolarizationPathCommutator_eq_zero_of_le
      a b hab path hpath hle]
  simp

theorem polarization_lowerPolarizationPath_commute_suffix
    {r n : ℕ} (a b : Fin (r + 1)) (hab : a < b)
    (path : List (Fin (r + 1)))
    (hpath : path.Pairwise (· < ·))
    (hge : ∀ i ∈ path, b ≤ i)
    (p : PolynomialSpace r n) :
    polarization r n a b (lowerPolarizationPath path p) =
      lowerPolarizationPath path (polarization r n a b p) := by
  rw [polarization_lowerPolarizationPath_commutator,
    upperPolarizationPathCommutator_eq_zero_of_ge
      a b hab path hpath hge]
  simp

end ArbitraryRowMickelssonPathCommutator

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonPathRecurrence

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

theorem polarizationPathCoefficient_insert
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a : Fin (r + 1)) (S : Finset (Fin (r + 1)))
    (ha : a < row) (haS : a ∉ S) :
    polarizationPathCoefficient lam row S =
      -shiftedRowGap lam row a *
        polarizationPathCoefficient lam row (insert a S) := by
  classical
  have hamem : a ∈ precedingRows row \ S := by
    simp [ha, haS]
  have hprod := Finset.mul_prod_erase
    (precedingRows row \ S) (shiftedRowGap lam row) hamem
  have hdiff : precedingRows row \ insert a S =
      (precedingRows row \ S).erase a :=
    Finset.sdiff_insert (precedingRows row) S a
  unfold polarizationPathCoefficient
  rw [Finset.card_insert_of_notMem haS, hdiff]
  rw [pow_succ]
  rw [← hprod]
  ring

theorem shiftedRowGap_sub_adjacent
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1))
    (hab : a.val + 1 = b.val) (hbrow : b < row)
    (hweight : lam b ≤ lam a) (hlow : lam row ≤ lam b) :
    shiftedRowGap lam row a - shiftedRowGap lam row b =
      ((lam a - lam b : ℕ) : ℝ) + 1 := by
  have harow : a.val < row.val := by omega
  have hrowa : lam row ≤ lam a := hlow.trans hweight
  unfold shiftedRowGap
  rw [Nat.cast_sub hrowa, Nat.cast_sub hlow,
    Nat.cast_sub hweight]
  have hshiftb : 1 ≤ row.val - b.val := by omega
  have hshifta : 1 ≤ row.val - a.val := by omega
  rw [Nat.cast_sub hshifta, Nat.cast_sub hshiftb,
    Nat.cast_sub (by omega : a.val ≤ row.val),
    Nat.cast_sub (by omega : b.val ≤ row.val)]
  norm_num
  have habreal : (a.val : ℝ) + 1 = (b.val : ℝ) := by
    exact_mod_cast hab
  linarith

end ArbitraryRowMickelssonPathRecurrence

namespace ArbitraryRowFourStateSubsetSorting

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

theorem sort_union_of_forall_lt
    {α : Type*} [LinearOrder α]
    (L U : Finset α)
    (hsep : ∀ i ∈ L, ∀ j ∈ U, i < j) :
    (L ∪ U).sort (· ≤ ·) = L.sort (· ≤ ·) ++ U.sort (· ≤ ·) := by
  apply (Finset.sortedLT_sort (L ∪ U)).pairwise.eq_of_mem_iff
  · apply List.pairwise_append.mpr
    refine ⟨(Finset.sortedLT_sort L).pairwise,
      (Finset.sortedLT_sort U).pairwise, ?_⟩
    intro i hi j hj
    exact hsep i ((Finset.mem_sort (· ≤ ·)).mp hi)
      j ((Finset.mem_sort (· ≤ ·)).mp hj)
  · intro i
    simp

theorem adjacent_subset_filter_union
    {r : ℕ} (a b : Fin (r + 1))
    (hab : a.val + 1 = b.val)
    (T : Finset (Fin (r + 1)))
    (haT : a ∉ T) (hbT : b ∉ T) :
    T = T.filter (fun i => i < a) ∪ T.filter (fun i => b < i) := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hi
    have hia : i.val ≠ a.val := by
      intro heq
      apply haT
      have heqi : i = a := Fin.ext heq
      simpa [← heqi] using hi
    have hib : i.val ≠ b.val := by
      intro heq
      apply hbT
      have heqi : i = b := Fin.ext heq
      simpa [← heqi] using hi
    by_cases hlt : i < a
    · exact Or.inl ⟨hi, hlt⟩
    · right
      refine ⟨hi, ?_⟩
      change b.val < i.val
      have hnot : ¬ i.val < a.val := hlt
      omega
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩)
    · exact hi
    · exact hi

theorem sorted_subset_neither
    {r : ℕ} (a b : Fin (r + 1))
    (hab : a.val + 1 = b.val)
    (T : Finset (Fin (r + 1)))
    (haT : a ∉ T) (hbT : b ∉ T) :
    T.sort (· ≤ ·) =
      (T.filter (fun i => i < a)).sort (· ≤ ·) ++
        (T.filter (fun i => b < i)).sort (· ≤ ·) := by
  conv_lhs => rw [adjacent_subset_filter_union a b hab T haT hbT]
  apply sort_union_of_forall_lt
  intro i hi j hj
  have hia : i < a := (Finset.mem_filter.mp hi).2
  have hbj : b < j := (Finset.mem_filter.mp hj).2
  change i.val < j.val
  have hia' : i.val < a.val := hia
  have hbj' : b.val < j.val := hbj
  omega

theorem sorted_subset_first
    {r : ℕ} (a b : Fin (r + 1))
    (hab : a.val + 1 = b.val)
    (T : Finset (Fin (r + 1)))
    (haT : a ∉ T) (hbT : b ∉ T) :
    (insert a T).sort (· ≤ ·) =
      (T.filter (fun i => i < a)).sort (· ≤ ·) ++
        a :: (T.filter (fun i => b < i)).sort (· ≤ ·) := by
  let L := T.filter (fun i => i < a)
  let U := T.filter (fun i => b < i)
  have hT : T = L ∪ U :=
    adjacent_subset_filter_union a b hab T haT hbT
  have hins : insert a T = L ∪ insert a U := by
    ext i
    rw [hT]
    simp [or_left_comm, or_assoc]
  have hsep : ∀ i ∈ L, ∀ j ∈ insert a U, i < j := by
    intro i hi j hj
    have hia : i < a := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_insert.mp hj with hja | hj
    · subst j
      exact hia
    · have hbj : b < j := (Finset.mem_filter.mp hj).2
      change i.val < j.val
      have hia' : i.val < a.val := hia
      have hbj' : b.val < j.val := hbj
      omega
  have hsort : (insert a U).sort (· ≤ ·) =
      a :: U.sort (· ≤ ·) := by
    apply Finset.sort_insert (· ≤ ·)
    · intro j hj
      have hbj : b < j := (Finset.mem_filter.mp hj).2
      change a.val ≤ j.val
      have hbj' : b.val < j.val := hbj
      omega
    · intro h
      have hba : b < a := (Finset.mem_filter.mp h).2
      have hba' : b.val < a.val := hba
      omega
  rw [hins, sort_union_of_forall_lt L (insert a U) hsep, hsort]

theorem sorted_subset_second
    {r : ℕ} (a b : Fin (r + 1))
    (hab : a.val + 1 = b.val)
    (T : Finset (Fin (r + 1)))
    (haT : a ∉ T) (hbT : b ∉ T) :
    (insert b T).sort (· ≤ ·) =
      (T.filter (fun i => i < a)).sort (· ≤ ·) ++
        b :: (T.filter (fun i => b < i)).sort (· ≤ ·) := by
  let L := T.filter (fun i => i < a)
  let U := T.filter (fun i => b < i)
  have hT : T = L ∪ U :=
    adjacent_subset_filter_union a b hab T haT hbT
  have hins : insert b T = L ∪ insert b U := by
    ext i
    rw [hT]
    simp [or_left_comm, or_assoc]
  have hsep : ∀ i ∈ L, ∀ j ∈ insert b U, i < j := by
    intro i hi j hj
    have hia : i < a := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_insert.mp hj with hjb | hj
    · subst j
      change i.val < b.val
      have hia' : i.val < a.val := hia
      omega
    · have hbj : b < j := (Finset.mem_filter.mp hj).2
      change i.val < j.val
      have hia' : i.val < a.val := hia
      have hbj' : b.val < j.val := hbj
      omega
  have hsort : (insert b U).sort (· ≤ ·) =
      b :: U.sort (· ≤ ·) := by
    apply Finset.sort_insert (· ≤ ·)
    · intro j hj
      exact le_of_lt ((Finset.mem_filter.mp hj).2)
    · intro h
      exact (lt_irrefl b) ((Finset.mem_filter.mp h).2)
  rw [hins, sort_union_of_forall_lt L (insert b U) hsep, hsort]

theorem sorted_subset_both
    {r : ℕ} (a b : Fin (r + 1))
    (hab : a.val + 1 = b.val)
    (T : Finset (Fin (r + 1)))
    (haT : a ∉ T) (hbT : b ∉ T) :
    (insert a (insert b T)).sort (· ≤ ·) =
      (T.filter (fun i => i < a)).sort (· ≤ ·) ++
        a :: b :: (T.filter (fun i => b < i)).sort (· ≤ ·) := by
  let L := T.filter (fun i => i < a)
  let U := T.filter (fun i => b < i)
  have hT : T = L ∪ U :=
    adjacent_subset_filter_union a b hab T haT hbT
  have hins : insert a (insert b T) = L ∪ insert a (insert b U) := by
    ext i
    rw [hT]
    simp [or_left_comm, or_assoc]
  have hsep : ∀ i ∈ L, ∀ j ∈ insert a (insert b U), i < j := by
    intro i hi j hj
    have hia : i < a := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_insert.mp hj with hja | hj
    · subst j
      exact hia
    · rcases Finset.mem_insert.mp hj with hjb | hj
      · subst j
        change i.val < b.val
        have hia' : i.val < a.val := hia
        omega
      · have hbj : b < j := (Finset.mem_filter.mp hj).2
        change i.val < j.val
        have hia' : i.val < a.val := hia
        have hbj' : b.val < j.val := hbj
        omega
  have hsortb : (insert b U).sort (· ≤ ·) =
      b :: U.sort (· ≤ ·) := by
    apply Finset.sort_insert (· ≤ ·)
    · intro j hj
      exact le_of_lt ((Finset.mem_filter.mp hj).2)
    · intro h
      exact (lt_irrefl b) ((Finset.mem_filter.mp h).2)
  have hsorta : (insert a (insert b U)).sort (· ≤ ·) =
      a :: (insert b U).sort (· ≤ ·) := by
    apply Finset.sort_insert (· ≤ ·)
    · intro j hj
      rcases Finset.mem_insert.mp hj with hjb | hj
      · subst j
        change a.val ≤ b.val
        omega
      · have hbj : b < j := (Finset.mem_filter.mp hj).2
        change a.val ≤ j.val
        have hbj' : b.val < j.val := hbj
        omega
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · have h' : a.val = b.val := congrArg Fin.val h
        omega
      · have hba : b < a := (Finset.mem_filter.mp h).2
        have hba' : b.val < a.val := hba
        omega
  rw [hins, sort_union_of_forall_lt L (insert a (insert b U)) hsep,
    hsorta, hsortb]

end ArbitraryRowFourStateSubsetSorting

end

end HigherHarmonicYoung

end Spherical

end MetricCodes

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

open scoped BigOperators InnerProductSpace

namespace MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathToggle

open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonSimpleRoot

def simpleRootToggleBridge {r n : ℕ}
    (front : List (Fin (r + 1))) (i a b j : Fin (r + 1))
    (tail : List (Fin (r + 1))) (p : PolynomialSpace r n) :
    PolynomialSpace r n :=
  lowerPolarizationPath (front ++ [i])
    (polarization r n a i
      (polarization r n j b
        (lowerPolarizationPath (j :: tail) p)))

theorem simpleRoot_suffix_highest
    {r n : ℕ} (a b j : Fin (r + 1))
    (hab : a < b)
    (tail : List (Fin (r + 1)))
    (hordered : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
      (lowerPolarizationPath (j :: tail) p) = 0 := by
  rw [polarization_lowerPolarizationPath_commute_suffix
    a b hab (j :: tail) hordered hafter p, hp, map_zero]

theorem lowerPolarizationPath_toggle_neither_factor
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (p : PolynomialSpace r n) :
    lowerPolarizationPath (front ++ i :: j :: tail) p =
      lowerPolarizationPath (front ++ [i])
        (polarization r n j i
          (lowerPolarizationPath (j :: tail) p)) := by
  rw [lowerPolarizationPath_append_cons_apply front i (j :: tail) p]
  rfl

theorem lowerPolarizationPath_toggle_first_factor
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i a j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (p : PolynomialSpace r n) :
    lowerPolarizationPath (front ++ i :: a :: j :: tail) p =
      lowerPolarizationPath (front ++ [i])
        (polarization r n a i
          (polarization r n j a
            (lowerPolarizationPath (j :: tail) p))) := by
  rw [lowerPolarizationPath_append_cons_apply front i (a :: j :: tail) p]
  rfl

theorem lowerPolarizationPath_toggle_second_factor
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i b j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (p : PolynomialSpace r n) :
    lowerPolarizationPath (front ++ i :: b :: j :: tail) p =
      lowerPolarizationPath (front ++ [i])
        (polarization r n b i
          (polarization r n j b
            (lowerPolarizationPath (j :: tail) p))) := by
  rw [lowerPolarizationPath_append_cons_apply front i (b :: j :: tail) p]
  rfl

theorem lowerPolarizationPath_toggle_both_factor
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i a b j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (p : PolynomialSpace r n) :
    lowerPolarizationPath (front ++ i :: a :: b :: j :: tail) p =
      lowerPolarizationPath (front ++ [i])
        (polarization r n a i
          (polarization r n b a
            (polarization r n j b
              (lowerPolarizationPath (j :: tail) p)))) := by
  rw [lowerPolarizationPath_append_cons_apply front i (a :: b :: j :: tail) p]
  rfl

theorem simpleRoot_polarization_path_neither
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i a b j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
      (lowerPolarizationPath (front ++ i :: j :: tail) p) = 0 := by
  rw [lowerPolarizationPath_toggle_neither_factor,
    polarization_lowerPolarizationPath_commute_prefix
      a b hab (front ++ [i]) hfront hbefore]
  rw [simpleRoot_path_neither i a b j hia hab hbj
    (lowerPolarizationPath (j :: tail) p)
    (simpleRoot_suffix_highest a b j hab tail htail hafter p hp),
    map_zero]

theorem simpleRoot_polarization_path_first
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i a b j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
      (lowerPolarizationPath (front ++ i :: a :: j :: tail) p) =
      -simpleRootToggleBridge front i a b j tail p := by
  rw [lowerPolarizationPath_toggle_first_factor,
    polarization_lowerPolarizationPath_commute_prefix
      a b hab (front ++ [i]) hfront hbefore]
  rw [simpleRoot_path_first_only i a b j hia hab hbj
    (lowerPolarizationPath (j :: tail) p)
    (simpleRoot_suffix_highest a b j hab tail htail hafter p hp),
    map_neg]
  rfl

theorem simpleRoot_polarization_path_second
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i a b j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
      (lowerPolarizationPath (front ++ i :: b :: j :: tail) p) =
      simpleRootToggleBridge front i a b j tail p := by
  rw [lowerPolarizationPath_toggle_second_factor,
    polarization_lowerPolarizationPath_commute_prefix
      a b hab (front ++ [i]) hfront hbefore]
  rw [simpleRoot_path_second_only i a b j hia hab hbj
    (lowerPolarizationPath (j :: tail) p)
    (simpleRoot_suffix_highest a b j hab tail htail hafter p hp)]
  rfl

theorem simpleRoot_polarization_path_both
    {r n : ℕ} (front : List (Fin (r + 1)))
    (i a b j : Fin (r + 1)) (tail : List (Fin (r + 1)))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n) (A B : ℝ)
    (hp : polarization r n a b p = 0)
    (ha : rowEuler r n a
      (lowerPolarizationPath (j :: tail) p) =
        A • lowerPolarizationPath (j :: tail) p)
    (hb : rowEuler r n b
      (lowerPolarizationPath (j :: tail) p) =
        B • lowerPolarizationPath (j :: tail) p) :
    polarization r n a b
      (lowerPolarizationPath (front ++ i :: a :: b :: j :: tail) p) =
      (A - B + 1) • simpleRootToggleBridge front i a b j tail p := by
  rw [lowerPolarizationPath_toggle_both_factor,
    polarization_lowerPolarizationPath_commute_prefix
      a b hab (front ++ [i]) hfront hbefore]
  rw [simpleRoot_path_both i a b j hia hab hbj
    (lowerPolarizationPath (j :: tail) p) A B
    (simpleRoot_suffix_highest a b j hab tail htail hafter p hp)
    ha hb, map_smul]
  rfl

end MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathToggle

end

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MetricCodes

namespace Spherical

namespace HigherHarmonicYoung

noncomputable section

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonPathToggleCoordinate

open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonSimpleRoot
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathToggle

def coordinateToggleBridge {r n : ℕ}
    (start : Fin (r + 1)) (k : Fin n)
    (front : List (Fin (r + 1))) (i a b j : Fin (r + 1))
    (tail : List (Fin (r + 1))) (p : PolynomialSpace r n) :
    PolynomialSpace r n :=
  MvPolynomial.X (variableIndex start k) *
    simpleRootToggleBridge front i a b j tail p

theorem simpleRoot_coordinate_mul_of_earlier
    {r n : ℕ} (a b start : Fin (r + 1)) (k : Fin n)
    (hstart : start < a) (hab : a < b)
    (q : PolynomialSpace r n) :
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) * q) =
      MvPolynomial.X (variableIndex start k) *
        polarization r n a b q := by
  have hne : b ≠ start := ne_of_gt (hstart.trans hab)
  rw [polarization_mul_euler, polarization_X_euler,
    if_neg hne, zero_mul, zero_add]

theorem simpleRoot_coordinate_path_neither
    {r n : ℕ} (front : List (Fin (r + 1)))
    (start i a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hstart : start < a) (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: j :: tail) p) = 0 := by
  rw [simpleRoot_coordinate_mul_of_earlier a b start k hstart hab,
    simpleRoot_polarization_path_neither front i a b j tail
      hia hab hbj hfront hbefore htail hafter p hp, mul_zero]

theorem simpleRoot_coordinate_path_first
    {r n : ℕ} (front : List (Fin (r + 1)))
    (start i a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hstart : start < a) (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: a :: j :: tail) p) =
      -coordinateToggleBridge start k front i a b j tail p := by
  rw [simpleRoot_coordinate_mul_of_earlier a b start k hstart hab,
    simpleRoot_polarization_path_first front i a b j tail
      hia hab hbj hfront hbefore htail hafter p hp, mul_neg]
  rfl

theorem simpleRoot_coordinate_path_second
    {r n : ℕ} (front : List (Fin (r + 1)))
    (start i a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hstart : start < a) (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: b :: j :: tail) p) =
      coordinateToggleBridge start k front i a b j tail p := by
  rw [simpleRoot_coordinate_mul_of_earlier a b start k hstart hab,
    simpleRoot_polarization_path_second front i a b j tail
      hia hab hbj hfront hbefore htail hafter p hp]
  rfl

theorem simpleRoot_coordinate_path_both
    {r n : ℕ} (front : List (Fin (r + 1)))
    (start i a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hstart : start < a) (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n) (A B : ℝ)
    (hp : polarization r n a b p = 0)
    (ha : rowEuler r n a
      (lowerPolarizationPath (j :: tail) p) =
        A • lowerPolarizationPath (j :: tail) p)
    (hb : rowEuler r n b
      (lowerPolarizationPath (j :: tail) p) =
        B • lowerPolarizationPath (j :: tail) p) :
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: a :: b :: j :: tail) p) =
      (A - B + 1) •
        coordinateToggleBridge start k front i a b j tail p := by
  rw [simpleRoot_coordinate_mul_of_earlier a b start k hstart hab,
    simpleRoot_polarization_path_both front i a b j tail
      hia hab hbj hfront hbefore htail hafter p A B hp ha hb]
  simp [coordinateToggleBridge, MvPolynomial.smul_eq_C_mul]
  ring

theorem simpleRoot_coordinate_path_four_states
    {r n : ℕ} (front : List (Fin (r + 1)))
    (start i a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hstart : start < a) (hia : i < a) (hab : a < b) (hbj : b < j)
    (hfront : (front ++ [i]).Pairwise (· < ·))
    (hbefore : ∀ z ∈ (front ++ [i]), z ≤ a)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n) (A B : ℝ)
    (hp : polarization r n a b p = 0)
    (ha : rowEuler r n a
      (lowerPolarizationPath (j :: tail) p) =
        A • lowerPolarizationPath (j :: tail) p)
    (hb : rowEuler r n b
      (lowerPolarizationPath (j :: tail) p) =
        B • lowerPolarizationPath (j :: tail) p) :
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: j :: tail) p) = 0 ∧
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: a :: j :: tail) p) =
      -coordinateToggleBridge start k front i a b j tail p ∧
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: b :: j :: tail) p) =
      coordinateToggleBridge start k front i a b j tail p ∧
    polarization r n a b
        (MvPolynomial.X (variableIndex start k) *
          lowerPolarizationPath (front ++ i :: a :: b :: j :: tail) p) =
      (A - B + 1) •
        coordinateToggleBridge start k front i a b j tail p := by
  exact ⟨
    simpleRoot_coordinate_path_neither front start i a b j k tail
      hstart hia hab hbj hfront hbefore htail hafter p hp,
    simpleRoot_coordinate_path_first front start i a b j k tail
      hstart hia hab hbj hfront hbefore htail hafter p hp,
    simpleRoot_coordinate_path_second front start i a b j k tail
      hstart hia hab hbj hfront hbefore htail hafter p hp,
    simpleRoot_coordinate_path_both front start i a b j k tail
      hstart hia hab hbj hfront hbefore htail hafter p A B hp ha hb⟩

def coordinateToggleBridgeNoFront {r n : ℕ}
    (a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1))) (p : PolynomialSpace r n) :
    PolynomialSpace r n :=
  MvPolynomial.X (variableIndex a k) *
    polarization r n j b (lowerPolarizationPath (j :: tail) p)

theorem simpleRoot_coordinate_path_neither_noFront
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hab : a < b) (hbj : b < j)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex j k) *
          lowerPolarizationPath (j :: tail) p) = 0 := by
  rw [polarization_mul_euler, polarization_X_euler,
    if_neg (ne_of_lt hbj),
    simpleRoot_suffix_highest a b j hab tail htail hafter p hp]
  simp

theorem simpleRoot_coordinate_path_first_noFront
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hab : a < b) (hbj : b < j)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          lowerPolarizationPath (a :: j :: tail) p) =
      -coordinateToggleBridgeNoFront a b j k tail p := by
  exact simpleRoot_coordinate_first_only a b j k hab hbj
    (lowerPolarizationPath (j :: tail) p)
    (simpleRoot_suffix_highest a b j hab tail htail hafter p hp)

theorem simpleRoot_coordinate_path_second_noFront
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hab : a < b) (hbj : b < j)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n)
    (hp : polarization r n a b p = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex b k) *
          lowerPolarizationPath (b :: j :: tail) p) =
      coordinateToggleBridgeNoFront a b j k tail p := by
  exact simpleRoot_coordinate_second_only a b j k hab hbj
    (lowerPolarizationPath (j :: tail) p)
    (simpleRoot_suffix_highest a b j hab tail htail hafter p hp)

theorem simpleRoot_coordinate_path_both_noFront
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hab : a < b) (hbj : b < j)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n) (A B : ℝ)
    (hp : polarization r n a b p = 0)
    (ha : rowEuler r n a
      (lowerPolarizationPath (j :: tail) p) =
        A • lowerPolarizationPath (j :: tail) p)
    (hb : rowEuler r n b
      (lowerPolarizationPath (j :: tail) p) =
        B • lowerPolarizationPath (j :: tail) p) :
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          lowerPolarizationPath (a :: b :: j :: tail) p) =
      (A - B + 1) • coordinateToggleBridgeNoFront a b j k tail p := by
  exact simpleRoot_coordinate_both a b j k hab hbj
    (lowerPolarizationPath (j :: tail) p) A B
    (simpleRoot_suffix_highest a b j hab tail htail hafter p hp) ha hb

theorem simpleRoot_coordinate_path_four_states_noFront
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (tail : List (Fin (r + 1)))
    (hab : a < b) (hbj : b < j)
    (htail : (j :: tail).Pairwise (· < ·))
    (hafter : ∀ z ∈ (j :: tail), b ≤ z)
    (p : PolynomialSpace r n) (A B : ℝ)
    (hp : polarization r n a b p = 0)
    (ha : rowEuler r n a
      (lowerPolarizationPath (j :: tail) p) =
        A • lowerPolarizationPath (j :: tail) p)
    (hb : rowEuler r n b
      (lowerPolarizationPath (j :: tail) p) =
        B • lowerPolarizationPath (j :: tail) p) :
    polarization r n a b
        (MvPolynomial.X (variableIndex j k) *
          lowerPolarizationPath (j :: tail) p) = 0 ∧
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          lowerPolarizationPath (a :: j :: tail) p) =
      -coordinateToggleBridgeNoFront a b j k tail p ∧
    polarization r n a b
        (MvPolynomial.X (variableIndex b k) *
          lowerPolarizationPath (b :: j :: tail) p) =
      coordinateToggleBridgeNoFront a b j k tail p ∧
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          lowerPolarizationPath (a :: b :: j :: tail) p) =
      (A - B + 1) • coordinateToggleBridgeNoFront a b j k tail p := by
  exact ⟨
    simpleRoot_coordinate_path_neither_noFront a b j k tail
      hab hbj htail hafter p hp,
    simpleRoot_coordinate_path_first_noFront a b j k tail
      hab hbj htail hafter p hp,
    simpleRoot_coordinate_path_second_noFront a b j k tail
      hab hbj htail hafter p hp,
    simpleRoot_coordinate_path_both_noFront a b j k tail
      hab hbj htail hafter p A B hp ha hb⟩

end ArbitraryRowMickelssonPathToggleCoordinate

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonFourStatePathExtraction

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathCommutator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonSimpleRoot
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowFourStateSubsetSorting
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathToggleCoordinate

theorem rowEuler_lowerPolarizationPath_suffix_of_ne
    {r n : ℕ} (a target : Fin (r + 1))
    (rows : List (Fin (r + 1))) (p : PolynomialSpace r n)
    (c : ℝ)
    (hp : rowEuler r n a p = c • p)
    (hatarget : a ≠ target)
    (hastart : a ≠ rows.headD target) :
    rowEuler r n a (lowerPolarizationPath (rows ++ [target]) p) =
      c • lowerPolarizationPath (rows ++ [target]) p := by
  rw [rowEuler_lowerPolarizationPath_append_singleton
    a target rows p c hp]
  have hastart' : a ≠ rows.head?.getD target := by
    simpa [List.headD_eq_head?_getD] using hastart
  simp [hatarget, hastart']

def actualMickelssonPathTerm {r n : ℕ}
    (row : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (p : PolynomialSpace r n) : PolynomialSpace r n :=
  MvPolynomial.X (variableIndex (polarizationPathStart row S) k) *
    lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p

theorem polarizationPathStart_eq_sort_headD
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1))) :
    polarizationPathStart row S = (S.sort (· ≤ ·)).headD row :=
  (sort_headD_eq_polarizationPathStart row S).symm

theorem arbitraryRowMickelssonPathTerm_four_states
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (habadj : a.val + 1 = b.val) (hbrow : b < row)
    (hdom : lam b ≤ lam a)
    (hweight : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (hhighest : polarization r n a b p = 0)
    (T : Finset (Fin (r + 1)))
    (hT : T ∈ (((precedingRows row).erase a).erase b).powerset) :
    ∃ z : PolynomialSpace r n,
      polarization r n a b
          (actualMickelssonPathTerm row k T p) = 0 ∧
      polarization r n a b
          (actualMickelssonPathTerm row k (insert a T) p) = -z ∧
      polarization r n a b
          (actualMickelssonPathTerm row k (insert b T) p) = z ∧
      polarization r n a b
          (actualMickelssonPathTerm row k
            (insert a (insert b T)) p) =
        (((lam a - lam b : ℕ) : ℝ) + 1) • z := by
  classical
  have hab : a < b := by
    change a.val < b.val
    omega
  have harow : a < row := hab.trans hbrow
  have hsub0 : T ⊆ ((precedingRows row).erase a).erase b :=
    Finset.mem_powerset.mp hT
  have hsub : T ⊆ precedingRows row := by
    intro i hi
    exact (Finset.mem_erase.mp
      (Finset.mem_erase.mp (hsub0 hi)).2).2
  have haT : a ∉ T := by
    intro ha
    have h := hsub0 ha
    simp at h
  have hbT : b ∉ T := by
    intro hb
    have h := hsub0 hb
    simp at h
  let L : Finset (Fin (r + 1)) := T.filter (fun i => i < a)
  let U : Finset (Fin (r + 1)) := T.filter (fun i => b < i)
  have hsort0 : T.sort (· ≤ ·) = L.sort (· ≤ ·) ++ U.sort (· ≤ ·) :=
    sorted_subset_neither a b habadj T haT hbT
  have hsorta : (insert a T).sort (· ≤ ·) =
      L.sort (· ≤ ·) ++ a :: U.sort (· ≤ ·) :=
    sorted_subset_first a b habadj T haT hbT
  have hsortb : (insert b T).sort (· ≤ ·) =
      L.sort (· ≤ ·) ++ b :: U.sort (· ≤ ·) :=
    sorted_subset_second a b habadj T haT hbT
  have hsortab : (insert a (insert b T)).sort (· ≤ ·) =
      L.sort (· ≤ ·) ++ a :: b :: U.sort (· ≤ ·) :=
    sorted_subset_both a b habadj T haT hbT
  have hlo : (L.sort (· ≤ ·)).Pairwise (· < ·) :=
    (Finset.sortedLT_sort L).pairwise
  have hlo_bound : ∀ i ∈ L.sort (· ≤ ·), i < a := by
    intro i hi
    have hiL : i ∈ L := (Finset.mem_sort (· ≤ ·)).mp hi
    exact (Finset.mem_filter.mp hiL).2
  have hup : ((U.sort (· ≤ ·)) ++ [row]).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨(Finset.sortedLT_sort U).pairwise, by simp, ?_⟩
    intro i hi j hj
    have hjrow : j = row := by simpa using hj
    subst j
    have hiU : i ∈ U := (Finset.mem_sort (· ≤ ·)).mp hi
    exact (mem_precedingRows i row).mp
      (hsub (Finset.mem_filter.mp hiU).1)
  have hup_bound : ∀ i ∈ U.sort (· ≤ ·) ++ [row], b < i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · have hiU : i ∈ U := (Finset.mem_sort (· ≤ ·)).mp hi
      exact (Finset.mem_filter.mp hiU).2
    · have hirow : i = row := by simpa using hi
      simpa [hirow] using hbrow
  obtain ⟨j, tail, hsplit⟩ :
      ∃ j : Fin (r + 1), ∃ tail : List (Fin (r + 1)),
        U.sort (· ≤ ·) ++ [row] = j :: tail := by
    cases hUsort : U.sort (· ≤ ·) with
    | nil => exact ⟨row, [], by simp [hUsort]⟩
    | cons j tail => exact ⟨j, tail ++ [row], by simp [hUsort]⟩
  have hbj : b < j := by
    apply hup_bound j
    rw [hsplit]
    simp
  have htail : (j :: tail).Pairwise (· < ·) := by
    rw [← hsplit]
    exact hup
  have hafter : ∀ z ∈ (j :: tail), b ≤ z := by
    intro z hz
    apply le_of_lt
    apply hup_bound z
    simpa [hsplit] using hz
  have hhead : (U.sort (· ≤ ·)).headD row = j := by
    have hhead' := congrArg
      (fun l : List (Fin (r + 1)) => l.headD row) hsplit
    cases hUsort : U.sort (· ≤ ·) with
    | nil => simpa [hUsort] using hhead'
    | cons i rest => simpa [hUsort] using hhead'
  have hqa : rowEuler r n a
      (lowerPolarizationPath (j :: tail) p) =
        (lam a : ℝ) • lowerPolarizationPath (j :: tail) p := by
    rw [← hsplit]
    apply rowEuler_lowerPolarizationPath_suffix_of_ne
      a row (U.sort (· ≤ ·)) p (lam a) (hweight a)
    · exact ne_of_lt harow
    · rw [hhead]
      exact ne_of_lt (hab.trans hbj)
  have hqb : rowEuler r n b
      (lowerPolarizationPath (j :: tail) p) =
        (lam b : ℝ) • lowerPolarizationPath (j :: tail) p := by
    rw [← hsplit]
    apply rowEuler_lowerPolarizationPath_suffix_of_ne
      b row (U.sort (· ≤ ·)) p (lam b) (hweight b)
    · exact ne_of_lt hbrow
    · rw [hhead]
      exact ne_of_lt hbj
  have hcast :
      ((lam a : ℝ) - (lam b : ℝ) + 1) =
        (((lam a - lam b : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub hdom]
  by_cases hLempty : L.sort (· ≤ ·) = []
  · have hstart0 : polarizationPathStart row T = j := by
      rw [polarizationPathStart_eq_sort_headD, hsort0,
        hLempty, List.nil_append]
      exact hhead
    have hstarta : polarizationPathStart row (insert a T) = a := by
      rw [polarizationPathStart_eq_sort_headD, hsorta, hLempty]
      simp
    have hstartb : polarizationPathStart row (insert b T) = b := by
      rw [polarizationPathStart_eq_sort_headD, hsortb, hLempty]
      simp
    have hstartab :
        polarizationPathStart row (insert a (insert b T)) = a := by
      rw [polarizationPathStart_eq_sort_headD, hsortab, hLempty]
      simp
    refine ⟨coordinateToggleBridgeNoFront a b j k tail p, ?_⟩
    have hstates := simpleRoot_coordinate_path_four_states_noFront
      a b j k tail hab hbj htail hafter p (lam a) (lam b)
      hhighest hqa hqb
    have hp0 :
        T.sort (· ≤ ·) ++ [row] = j :: tail := by
      rw [hsort0, hLempty, List.nil_append]
      exact hsplit
    have hpa :
        (insert a T).sort (· ≤ ·) ++ [row] = a :: j :: tail := by
      rw [hsorta, hLempty, List.nil_append]
      simpa using congrArg (fun q : List (Fin (r + 1)) => a :: q) hsplit
    have hpb :
        (insert b T).sort (· ≤ ·) ++ [row] = b :: j :: tail := by
      rw [hsortb, hLempty, List.nil_append]
      simpa using congrArg (fun q : List (Fin (r + 1)) => b :: q) hsplit
    have hpab :
        (insert a (insert b T)).sort (· ≤ ·) ++ [row] =
          a :: b :: j :: tail := by
      rw [hsortab, hLempty, List.nil_append]
      simpa using congrArg
        (fun q : List (Fin (r + 1)) => a :: b :: q) hsplit
    simpa only [actualMickelssonPathTerm,
      hstart0, hstarta, hstartb, hstartab,
      hp0, hpa, hpb, hpab, hcast] using hstates
  · let front := (L.sort (· ≤ ·)).dropLast
    let i := (L.sort (· ≤ ·)).getLast hLempty
    have hfrontsplit : front ++ [i] = L.sort (· ≤ ·) :=
      List.dropLast_concat_getLast hLempty
    have hiL : i ∈ L.sort (· ≤ ·) := by
      rw [← hfrontsplit]
      simp
    have hia : i < a := hlo_bound i hiL
    have hfrontpair : (front ++ [i]).Pairwise (· < ·) := by
      rw [hfrontsplit]
      exact hlo
    have hbefore : ∀ z ∈ (front ++ [i]), z ≤ a := by
      intro z hz
      apply le_of_lt
      apply hlo_bound z
      rwa [← hfrontsplit]
    let start := (L.sort (· ≤ ·)).headD row
    have hstartmem : start ∈ L.sort (· ≤ ·) := by
      cases hlist : L.sort (· ≤ ·) with
      | nil => exact False.elim (hLempty hlist)
      | cons z zs => simp [start, hlist]
    have hstart : start < a := hlo_bound start hstartmem
    have hstart0 : polarizationPathStart row T = start := by
      rw [polarizationPathStart_eq_sort_headD, hsort0]
      cases hlist : L.sort (· ≤ ·) with
      | nil => exact False.elim (hLempty hlist)
      | cons z zs => simp [hlist, start]
    have hstarta : polarizationPathStart row (insert a T) = start := by
      rw [polarizationPathStart_eq_sort_headD, hsorta]
      cases hlist : L.sort (· ≤ ·) with
      | nil => exact False.elim (hLempty hlist)
      | cons z zs => simp [hlist, start]
    have hstartb : polarizationPathStart row (insert b T) = start := by
      rw [polarizationPathStart_eq_sort_headD, hsortb]
      cases hlist : L.sort (· ≤ ·) with
      | nil => exact False.elim (hLempty hlist)
      | cons z zs => simp [hlist, start]
    have hstartab :
        polarizationPathStart row (insert a (insert b T)) = start := by
      rw [polarizationPathStart_eq_sort_headD, hsortab]
      cases hlist : L.sort (· ≤ ·) with
      | nil => exact False.elim (hLempty hlist)
      | cons z zs => simp [hlist, start]
    refine ⟨coordinateToggleBridge start k front i a b j tail p, ?_⟩
    have hstates := simpleRoot_coordinate_path_four_states
      front start i a b j k tail hstart hia hab hbj
      hfrontpair hbefore htail hafter p (lam a) (lam b)
      hhighest hqa hqb
    have hp0 :
        T.sort (· ≤ ·) ++ [row] = front ++ i :: j :: tail := by
      rw [hsort0, ← hfrontsplit]
      simpa [List.append_assoc] using congrArg
        (fun q : List (Fin (r + 1)) => front ++ i :: q) hsplit
    have hpa :
        (insert a T).sort (· ≤ ·) ++ [row] =
          front ++ i :: a :: j :: tail := by
      rw [hsorta, ← hfrontsplit]
      simpa [List.append_assoc] using congrArg
        (fun q : List (Fin (r + 1)) => front ++ i :: a :: q) hsplit
    have hpb :
        (insert b T).sort (· ≤ ·) ++ [row] =
          front ++ i :: b :: j :: tail := by
      rw [hsortb, ← hfrontsplit]
      simpa [List.append_assoc] using congrArg
        (fun q : List (Fin (r + 1)) => front ++ i :: b :: q) hsplit
    have hpab :
        (insert a (insert b T)).sort (· ≤ ·) ++ [row] =
          front ++ i :: a :: b :: j :: tail := by
      rw [hsortab, ← hfrontsplit]
      simpa [List.append_assoc] using congrArg
        (fun q : List (Fin (r + 1)) => front ++ i :: a :: b :: q) hsplit
    simpa only [actualMickelssonPathTerm,
      hstart0, hstarta, hstartb, hstartab,
      hp0, hpa, hpb, hpab, hcast] using hstates

end ArbitraryRowMickelssonFourStatePathExtraction

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonLastRoot

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathRecurrence

theorem precedingRows_succ {r : ℕ} (a : Fin r) :
    precedingRows a.succ = insert a.castSucc (precedingRows a.castSucc) := by
  ext i
  simp only [mem_precedingRows, Finset.mem_insert]
  constructor
  · intro hi
    by_cases h : i = a.castSucc
    · exact Or.inl h
    · right
      change i.val < a.val
      have hiv : i.val < a.val + 1 := hi
      have hne : i.val ≠ a.val := fun heq =>
        h (Fin.ext heq)
      omega
  · rintro (rfl | hi)
    · change a.val < a.val + 1
      omega
    · change i.val < a.val + 1
      have hiv : i.val < a.val := hi
      omega

@[simp] theorem shiftedRowGap_succ_castSucc {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (a : Fin r) :
    shiftedRowGap lam a.succ a.castSucc =
      ((lam a.castSucc - lam a.succ : ℕ) : ℝ) := by
  unfold shiftedRowGap
  have h : a.succ.val - a.castSucc.val - 1 = 0 := by
    change (a.val + 1) - a.val - 1 = 0
    omega
  simp [h]

theorem sort_insert_last_of_preceding {r : ℕ}
    (a : Fin r) (S : Finset (Fin (r + 1)))
    (hS : S ⊆ precedingRows a.castSucc) :
    (insert a.castSucc S).sort (· ≤ ·) =
      S.sort (· ≤ ·) ++ [a.castSucc] := by
  classical
  have hnot : a.castSucc ∉ S := by
    intro ha
    exact (not_lt_of_ge (le_refl a.castSucc))
      ((mem_precedingRows a.castSucc a.castSucc).mp (hS ha))
  let l : List (Fin (r + 1)) := S.sort (· ≤ ·) ++ [a.castSucc]
  have hnodup : l.Nodup := by
    exact (List.nodup_append.mpr
      ⟨Finset.sort_nodup S (· ≤ ·), by simp,
        by
          intro i hi j hj heq
          have hi' : i ∈ S := (Finset.mem_sort (· ≤ ·)).mp hi
          have hj' : j = a.castSucc := by simpa using hj
          exact hnot ((heq.trans hj') ▸ hi')⟩)
  have hpair : l.Pairwise (· ≤ ·) := by
    dsimp [l]
    apply List.pairwise_append.mpr
    refine ⟨Finset.pairwise_sort S (· ≤ ·), by simp, ?_⟩
    intro i hi j hj
    have hj' : j = a.castSucc := by simpa using hj
    subst j
    exact le_of_lt ((mem_precedingRows i a.castSucc).mp
      (hS ((Finset.mem_sort (· ≤ ·)).mp hi)))
  have hfin : l.toFinset = insert a.castSucc S := by
    ext i
    simp [l, or_comm]
  have hsort := (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr hpair
  simpa [hfin, l] using hsort

theorem polarizationPathStart_insert_last {r : ℕ}
    (a : Fin r) (S : Finset (Fin (r + 1)))
    (hS : S.Nonempty)
    (hsub : S ⊆ precedingRows a.castSucc) :
    polarizationPathStart a.succ (insert a.castSucc S) =
      polarizationPathStart a.succ S := by
  unfold polarizationPathStart
  rw [dif_pos (S.insert_nonempty a.castSucc), dif_pos hS,
    Finset.min'_insert a.castSucc S hS]
  apply min_eq_right
  exact le_of_lt ((mem_precedingRows (S.min' hS) a.castSucc).mp
    (hsub (Finset.min'_mem S hS)))

theorem polarization_lastRoot_lowerPath_without
    {r n : ℕ} (a : Fin r)
    (L : List (Fin (r + 1)))
    (hL : ∀ i ∈ L, i < a.castSucc) (hne : L ≠ [])
    (p : PolynomialSpace r n)
    (hp : polarization r n a.castSucc a.succ p = 0) :
    polarization r n a.castSucc a.succ
      (lowerPolarizationPath (L ++ [a.succ]) p) =
      lowerPolarizationPath (L ++ [a.castSucc]) p := by
  induction L generalizing p with
  | nil => exact (hne rfl).elim
  | cons i tail ih =>
      have hi : i < a.castSucc := hL i (by simp)
      cases tail with
      | nil =>
          change
            polarization r n a.castSucc a.succ
              (polarization r n a.succ i p) =
              polarization r n a.castSucc i p
          rw [polarization_polarization_commutator
            a.castSucc a.succ a.succ i, hp, map_zero]
          have hia : i ≠ a.castSucc := ne_of_lt hi
          simp [hia]
      | cons j rest =>
          have hj : j < a.castSucc := hL j (by simp)
          have hsj : a.succ ≠ j := by
            exact ne_of_gt (lt_trans hj (by
              change a.val < a.val + 1
              omega))
          have hia : i ≠ a.castSucc := ne_of_lt hi
          change
            polarization r n a.castSucc a.succ
              (polarization r n j i
                (lowerPolarizationPath ((j :: rest) ++ [a.succ]) p)) =
              polarization r n j i
                (lowerPolarizationPath ((j :: rest) ++ [a.castSucc]) p)
          rw [polarization_polarization_commutator
            a.castSucc a.succ j i]
          simp only [if_neg hsj, if_neg hia, add_zero, sub_zero]
          rw [ih (by
            intro z hz
            exact hL z (by simp [hz])) (by simp) p hp]

theorem polarization_lastRoot_lowerPath_with
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a : Fin r)
    (L : List (Fin (r + 1)))
    (hL : ∀ i ∈ L, i < a.castSucc)
    (hdom : lam a.succ ≤ lam a.castSucc)
    (p : PolynomialSpace r n)
    (hweight : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (hp : polarization r n a.castSucc a.succ p = 0) :
    polarization r n a.castSucc a.succ
      (lowerPolarizationPath (L ++ [a.castSucc, a.succ]) p) =
      ((lam a.castSucc - lam a.succ : ℕ) : ℝ) •
        lowerPolarizationPath (L ++ [a.castSucc]) p := by
  induction L generalizing p with
  | nil =>
      change
        polarization r n a.castSucc a.succ
          (polarization r n a.succ a.castSucc p) =
          ((lam a.castSucc - lam a.succ : ℕ) : ℝ) • p
      rw [polarization_polarization_commutator
        a.castSucc a.succ a.succ a.castSucc, hp, map_zero]
      simp only [ite_true, zero_add, polarization_self]
      rw [hweight a.castSucc, hweight a.succ]
      simp [MvPolynomial.smul_eq_C_mul, Nat.cast_sub hdom]
      ring
  | cons i tail ih =>
      have hi : i < a.castSucc := hL i (by simp)
      have hia : i ≠ a.castSucc := ne_of_lt hi
      cases tail with
      | nil =>
          change
            polarization r n a.castSucc a.succ
              (polarization r n a.castSucc i
                (polarization r n a.succ a.castSucc p)) =
              ((lam a.castSucc - lam a.succ : ℕ) : ℝ) •
                polarization r n a.castSucc i p
          rw [polarization_polarization_commutator
            a.castSucc a.succ a.castSucc i]
          have hs : a.succ ≠ a.castSucc := by
            exact ne_of_gt (by
              change a.val < a.val + 1
              omega)
          simp only [if_neg hs, if_neg hia, add_zero, sub_zero]
          rw [polarization_polarization_commutator
            a.castSucc a.succ a.succ a.castSucc, hp, map_zero]
          simp only [ite_true, zero_add, polarization_self]
          rw [hweight a.castSucc, hweight a.succ,
            map_sub, map_smul, map_smul]
          simp [MvPolynomial.smul_eq_C_mul, Nat.cast_sub hdom]
          ring
      | cons j rest =>
          have hj : j < a.castSucc := hL j (by simp)
          have hsj : a.succ ≠ j := by
            exact ne_of_gt (lt_trans hj (by
              change a.val < a.val + 1
              omega))
          change
            polarization r n a.castSucc a.succ
              (polarization r n j i
                (lowerPolarizationPath
                  ((j :: rest) ++ [a.castSucc, a.succ]) p)) =
              ((lam a.castSucc - lam a.succ : ℕ) : ℝ) •
                polarization r n j i
                  (lowerPolarizationPath
                    ((j :: rest) ++ [a.castSucc]) p)
          rw [polarization_polarization_commutator
            a.castSucc a.succ j i]
          simp only [if_neg hsj, if_neg hia, add_zero, sub_zero]
          rw [ih (by
            intro z hz
            exact hL z (by simp [hz])) p hweight hp,
            map_smul]

theorem polarization_lastRoot_pathTerm_without
    {r n : ℕ} (a : Fin r) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows a.castSucc)
    (p : PolynomialSpace r n)
    (hp : polarization r n a.castSucc a.succ p = 0) :
    polarization r n a.castSucc a.succ
      (MvPolynomial.X (variableIndex (polarizationPathStart a.succ S) k) *
        lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [a.succ]) p) =
      MvPolynomial.X
          (variableIndex
            (polarizationPathStart a.succ (insert a.castSucc S)) k) *
        lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [a.castSucc]) p := by
  classical
  by_cases hS : S.Nonempty
  · have hsortne : S.sort (· ≤ ·) ≠ [] := by
      have hlength : 0 < (S.sort (· ≤ ·)).length := by
        simpa using (Finset.card_pos.mpr hS)
      intro h
      simpa [h] using hlength
    have hstart : polarizationPathStart a.succ S < a.castSucc := by
      unfold polarizationPathStart
      rw [dif_pos hS]
      exact (mem_precedingRows (S.min' hS) a.castSucc).mp
        (hsub (Finset.min'_mem S hS))
    have hne : a.succ ≠ polarizationPathStart a.succ S := by
      exact ne_of_gt (lt_trans hstart (by
        change a.val < a.val + 1
        omega))
    rw [polarization_mul_euler, polarization_X_euler, if_neg hne,
      zero_mul, zero_add,
      polarization_lastRoot_lowerPath_without a (S.sort (· ≤ ·))
        (by
          intro i hi
          exact (mem_precedingRows i a.castSucc).mp
            (hsub ((Finset.mem_sort (· ≤ ·)).mp hi)))
        hsortne p hp,
      polarizationPathStart_insert_last a S hS hsub]
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp only [Finset.sort_empty, List.nil_append,
      lowerPolarizationPath, LinearMap.id_apply,
      polarizationPathStart_empty, Finset.insert_empty]
    rw [show polarizationPathStart a.succ {a.castSucc} = a.castSucc by
      simp [polarizationPathStart]]
    change
      polarization r n a.castSucc a.succ
        (MvPolynomial.X (variableIndex a.succ k) * p) =
        MvPolynomial.X (variableIndex a.castSucc k) * p
    rw [polarization_mul_euler, polarization_X_euler, hp]
    simp

theorem polarization_lastRoot_pathTerm_with
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin r) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows a.castSucc)
    (hdom : lam a.succ ≤ lam a.castSucc)
    (p : PolynomialSpace r n)
    (hweight : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (hp : polarization r n a.castSucc a.succ p = 0) :
    polarization r n a.castSucc a.succ
      (MvPolynomial.X
          (variableIndex
            (polarizationPathStart a.succ (insert a.castSucc S)) k) *
        lowerPolarizationPath
          (((insert a.castSucc S).sort (· ≤ ·)) ++ [a.succ]) p) =
      ((lam a.castSucc - lam a.succ : ℕ) : ℝ) •
        (MvPolynomial.X
          (variableIndex
            (polarizationPathStart a.succ (insert a.castSucc S)) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [a.castSucc]) p) := by
  classical
  have hstart :
      polarizationPathStart a.succ (insert a.castSucc S) ≤ a.castSucc := by
    unfold polarizationPathStart
    rw [dif_pos (Finset.insert_nonempty a.castSucc S)]
    exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hne :
      a.succ ≠ polarizationPathStart a.succ (insert a.castSucc S) := by
    exact ne_of_gt (lt_of_le_of_lt hstart (by
      change a.val < a.val + 1
      omega))
  rw [polarization_mul_euler, polarization_X_euler, if_neg hne,
    zero_mul, zero_add, sort_insert_last_of_preceding a S hsub]
  rw [List.append_assoc]
  change
    MvPolynomial.X
        (variableIndex
          (polarizationPathStart a.succ (insert a.castSucc S)) k) *
      polarization r n a.castSucc a.succ
        (lowerPolarizationPath
          ((S.sort (· ≤ ·)) ++ [a.castSucc, a.succ]) p) = _
  rw [polarization_lastRoot_lowerPath_with lam a (S.sort (· ≤ ·))
      (by
        intro i hi
        exact (mem_precedingRows i a.castSucc).mp
          (hsub ((Finset.mem_sort (· ≤ ·)).mp hi)))
      hdom p hweight hp]
  simp [MvPolynomial.smul_eq_C_mul]
  ring

theorem polarization_lastRoot_paired_terms
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin r) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows a.castSucc)
    (hdom : lam a.succ ≤ lam a.castSucc)
    (p : PolynomialSpace r n)
    (hweight : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (hp : polarization r n a.castSucc a.succ p = 0) :
    polarization r n a.castSucc a.succ
        (polarizationPathCoefficient lam a.succ S •
          (MvPolynomial.X
            (variableIndex (polarizationPathStart a.succ S) k) *
            lowerPolarizationPath
              ((S.sort (· ≤ ·)) ++ [a.succ]) p)) +
      polarization r n a.castSucc a.succ
        (polarizationPathCoefficient lam a.succ (insert a.castSucc S) •
          (MvPolynomial.X
            (variableIndex
              (polarizationPathStart a.succ (insert a.castSucc S)) k) *
            lowerPolarizationPath
              (((insert a.castSucc S).sort (· ≤ ·)) ++ [a.succ]) p)) = 0 := by
  have haS : a.castSucc ∉ S := by
    intro ha
    exact (not_lt_of_ge (le_refl a.castSucc))
      ((mem_precedingRows a.castSucc a.castSucc).mp (hsub ha))
  rw [map_smul, map_smul,
    polarization_lastRoot_pathTerm_without a k S hsub p hp,
    polarization_lastRoot_pathTerm_with lam a k S hsub hdom p hweight hp,
    polarizationPathCoefficient_insert lam a.succ a.castSucc S
      (by
        change a.val < a.val + 1
        omega) haS,
    shiftedRowGap_succ_castSucc lam a,
    smul_smul]
  simp [MvPolynomial.smul_eq_C_mul]
  ring

theorem arbitraryRowAxialRaise_polarization_lastRoot
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a : Fin r) (k : Fin n)
    (hdom : lam a.succ ≤ lam a.castSucc)
    (p : PolynomialSpace r n)
    (hweight : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (hhighest : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0) :
    polarization r n a.castSucc a.succ
      (arbitraryRowAxialRaise lam a.succ k p) = 0 := by
  classical
  have ha : a.castSucc ∉ precedingRows a.castSucc := by simp
  have hp : polarization r n a.castSucc a.succ p = 0 :=
    hhighest a.castSucc a.succ (by
      change a.val < a.val + 1
      omega)
  rw [arbitraryRowAxialRaise_apply, precedingRows_succ,
    Finset.sum_powerset_insert ha, map_add, map_sum, map_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  exact polarization_lastRoot_paired_terms lam a k S
    (Finset.mem_powerset.mp hS) hdom p hweight hp

end ArbitraryRowMickelssonLastRoot

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowSimpleRootPathCancellation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonFourStatePathExtraction
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonHighest
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonLastRoot
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonPathRecurrence

theorem sum_powerset_pair {α M : Type*} [DecidableEq α]
    [AddCommMonoid M] (s : Finset α) (a b : α)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (f : Finset α → M) :
    (∑ t ∈ s.powerset, f t) =
      ∑ t ∈ ((s.erase a).erase b).powerset,
        (f t + f (insert b t) + f (insert a t) +
          f (insert a (insert b t))) := by
  classical
  let u : Finset α := (s.erase a).erase b
  have hau : a ∉ u := by
    simp [u]
  have hbu : b ∉ u := by
    simp [u]
  have hdecomp : s = insert a (insert b u) := by
    ext x
    simp [u]
    grind
  conv_lhs => rw [hdecomp]
  change (∑ t ∈ (insert a (insert b u)).powerset, f t) =
    ∑ t ∈ u.powerset,
      (f t + f (insert b t) + f (insert a t) +
        f (insert a (insert b t)))
  rw [Finset.sum_powerset_insert (by simp [hau, hab])]
  rw [Finset.sum_powerset_insert hbu]
  rw [Finset.sum_powerset_insert hbu]
  simp_rw [Finset.sum_add_distrib]
  ac_rfl

theorem sum_powerset_eq_zero_of_pair_states
    {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (a b : α)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (f : Finset α → M)
    (hstates : ∀ t ∈ ((s.erase a).erase b).powerset,
      f t + f (insert b t) + f (insert a t) +
        f (insert a (insert b t)) = 0) :
    (∑ t ∈ s.powerset, f t) = 0 := by
  rw [sum_powerset_pair s a b ha hb hab f]
  exact Finset.sum_eq_zero hstates

def arbitraryRowMickelssonPathTerm {r n : ℕ}
    (row : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1))) (p : PolynomialSpace r n) :
    PolynomialSpace r n :=
  MvPolynomial.X (variableIndex (polarizationPathStart row S) k) *
    lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p

theorem arbitraryRowAxialRaise_eq_sum_pathTerm
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise lam row k p =
      ∑ S ∈ (precedingRows row).powerset,
        polarizationPathCoefficient lam row S •
          arbitraryRowMickelssonPathTerm row k S p := by
  rw [arbitraryRowAxialRaise_apply]
  rfl

theorem arbitraryRowAxialRaise_polarization_initial_simpleRoot_of_states
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (habadj : a.val + 1 = b.val) (hbrow : b < row)
    (hweight : lam b ≤ lam a) (hlow : lam row ≤ lam b)
    (hstates : ∀ T ∈ (((precedingRows row).erase a).erase b).powerset,
      ∃ z : PolynomialSpace r n,
        polarization r n a b
            (arbitraryRowMickelssonPathTerm row k T p) = 0 ∧
        polarization r n a b
            (arbitraryRowMickelssonPathTerm row k (insert a T) p) = -z ∧
        polarization r n a b
            (arbitraryRowMickelssonPathTerm row k (insert b T) p) = z ∧
        polarization r n a b
            (arbitraryRowMickelssonPathTerm row k
              (insert a (insert b T)) p) =
          (((lam a - lam b : ℕ) : ℝ) + 1) • z) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) = 0 := by
  classical
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have harow : a < row := by
    change a.val < row.val
    have hbrow' : b.val < row.val := hbrow
    omega
  have ha : a ∈ precedingRows row :=
    (mem_precedingRows a row).mpr harow
  have hb : b ∈ precedingRows row :=
    (mem_precedingRows b row).mpr hbrow
  rw [arbitraryRowAxialRaise_eq_sum_pathTerm, map_sum]
  simp_rw [map_smul]
  apply sum_powerset_eq_zero_of_pair_states
    (precedingRows row) a b ha hb hab
  intro T hT
  have hsub : T ⊆ ((precedingRows row).erase a).erase b :=
    Finset.mem_powerset.mp hT
  have haT : a ∉ T := by
    intro h
    have h' := hsub h
    simp at h'
  have hbT : b ∉ T := by
    intro h
    have h' := hsub h
    simp at h'
  obtain ⟨z, hzero, hfirst, hsecond, hboth⟩ := hstates T hT
  rw [hzero, hfirst, hsecond, hboth, smul_zero, zero_add]
  have hfirstcoef :
      polarizationPathCoefficient lam row (insert a T) =
        -shiftedRowGap lam row b *
          polarizationPathCoefficient lam row (insert a (insert b T)) := by
    rw [polarizationPathCoefficient_insert lam row b (insert a T)
      hbrow (by simp [Ne.symm hab, hbT])]
    rw [Finset.insert_comm b a]
  have hsecondcoef :
      polarizationPathCoefficient lam row (insert b T) =
        -shiftedRowGap lam row a *
          polarizationPathCoefficient lam row (insert a (insert b T)) :=
    polarizationPathCoefficient_insert lam row a (insert b T)
      harow (by simp [hab, haT])
  rw [hfirstcoef, hsecondcoef,
    ← shiftedRowGap_sub_adjacent lam row a b habadj hbrow hweight hlow]
  simp only [mul_smul, neg_smul]
  module

theorem arbitraryRowAxialRaise_polarization_of_initial_pathStates
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (hweight : ∀ a : Fin (r + 1),
      rowEuler r n a p = (lam a : ℝ) • p)
    (hhighest : ∀ a b : Fin (r + 1), a < b →
      polarization r n a b p = 0)
    (hstates : ∀ (a : Fin r) (_ : a.succ < row)
      (T : Finset (Fin (r + 1)))
      (_ : T ∈ (((precedingRows row).erase a.castSucc).erase a.succ).powerset),
      ∃ z : PolynomialSpace r n,
        polarization r n a.castSucc a.succ
            (arbitraryRowMickelssonPathTerm row k T p) = 0 ∧
        polarization r n a.castSucc a.succ
            (arbitraryRowMickelssonPathTerm row k (insert a.castSucc T) p) = -z ∧
        polarization r n a.castSucc a.succ
            (arbitraryRowMickelssonPathTerm row k (insert a.succ T) p) = z ∧
        polarization r n a.castSucc a.succ
            (arbitraryRowMickelssonPathTerm row k
              (insert a.castSucc (insert a.succ T)) p) =
          (((lam a.castSucc - lam a.succ : ℕ) : ℝ) + 1) • z)
    (a b : Fin (r + 1)) (hab : a < b) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) = 0 := by
  apply arbitraryRowAxialRaise_polarization_of_initial_simpleRoots
    lam row k p hhighest
  · intro c hc
    by_cases hbelow : c.succ < row
    · apply arbitraryRowAxialRaise_polarization_initial_simpleRoot_of_states
        lam row c.castSucc c.succ k p rfl hbelow
        (hdom (show c.castSucc ≤ c.succ by
          change c.val ≤ c.val + 1
          omega))
        (hdom (le_of_lt hbelow))
      exact hstates c hbelow
    · have heq : c.succ = row := by
        apply Fin.ext
        have hcast : c.val < row.val := by
          exact hc
        have hnot : ¬ c.val + 1 < row.val := by
          exact hbelow
        change c.val + 1 = row.val
        omega
      subst row
      exact arbitraryRowAxialRaise_polarization_lastRoot
        lam c k
        (hdom (show c.castSucc ≤ c.succ by
          change c.val ≤ c.val + 1
          omega))
        p hweight hhighest
  · exact hab

theorem arbitraryRowAxialRaise_polarization
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (hweight : ∀ c : Fin (r + 1),
      rowEuler r n c p = (lam c : ℝ) • p)
    (hhighest : ∀ c d : Fin (r + 1), c < d →
      polarization r n c d p = 0)
    (a b : Fin (r + 1)) (hab : a < b) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) = 0 := by
  apply arbitraryRowAxialRaise_polarization_of_initial_pathStates
    lam hdom row k p hweight hhighest
  · intro c hc T hT
    simpa [actualMickelssonPathTerm, arbitraryRowMickelssonPathTerm] using
      arbitraryRowMickelssonPathTerm_four_states lam row c.castSucc c.succ
        k p rfl hc
        (hdom (show c.castSucc ≤ c.succ by
          change c.val ≤ c.val + 1
          omega))
        hweight
        (hhighest c.castSucc c.succ (by
          change c.val < c.val + 1
          omega))
        T hT
  · exact hab

end ArbitraryRowSimpleRootPathCancellation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankInterlacingHighestWeightSeed

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisSchedule
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSimpleRootPathCancellation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

def DominantAxialSchedule {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (rows : List (Fin (r + 1))) : Prop :=
  ∀ pref suff : List (Fin (r + 1)),
    rows = pref ++ suff → Antitone (arbitraryRowPathWeight lam pref)

theorem dominantAxialSchedule_tail
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (rows : List (Fin (r + 1)))
    (hlegal : DominantAxialSchedule lam (row :: rows)) :
    DominantAxialSchedule (raiseWeight lam row) rows := by
  intro pref suff heq
  have h := hlegal (row :: pref) suff (by
    simp only [List.cons_append]
    rw [← heq])
  simpa [arbitraryRowPathWeight] using h

theorem dominantAxialSchedule_initial
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (rows : List (Fin (r + 1)))
    (hlegal : DominantAxialSchedule lam rows) : Antitone lam := by
  simpa [arbitraryRowPathWeight] using hlegal [] rows rfl

theorem iteratedArbitraryRowAxialRaise_polarization_of_dominantSchedule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (k : Fin n) (rows : List (Fin (r + 1)))
    (hlegal : DominantAxialSchedule lam rows)
    (p : PolynomialSpace r n)
    (hweight : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (hhighest : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0)
    (a b : Fin (r + 1)) (hab : a < b) :
    polarization r n a b
      (iteratedArbitraryRowAxialRaise lam k rows p) = 0 := by
  induction rows generalizing lam p with
  | nil =>
      simpa [iteratedArbitraryRowAxialRaise] using hhighest a b hab
  | cons row rows ih =>
      have hdom : Antitone lam :=
        dominantAxialSchedule_initial lam (row :: rows) hlegal
      have htail : DominantAxialSchedule (raiseWeight lam row) rows :=
        dominantAxialSchedule_tail lam row rows hlegal
      have hnextWeight : ∀ i : Fin (r + 1),
          rowEuler r n i (arbitraryRowAxialRaise lam row k p) =
            (raiseWeight lam row i : ℝ) •
              arbitraryRowAxialRaise lam row k p :=
        arbitraryRowAxialRaise_rowEuler lam row k p hweight
      have hnextHighest : ∀ i j : Fin (r + 1), i < j →
          polarization r n i j
            (arbitraryRowAxialRaise lam row k p) = 0 :=
        arbitraryRowAxialRaise_polarization lam hdom row k p
          hweight hhighest
      change polarization r n a b
        (iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
          (arbitraryRowAxialRaise lam row k p)) = 0
      exact ih (raiseWeight lam row) htail
        (arbitraryRowAxialRaise lam row k p)
        hnextWeight hnextHighest

theorem reverseInterlacingRowSchedule_dominantAxialSchedule
    {r : ℕ} {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) :
    DominantAxialSchedule (appendZeroWeight mu)
      (reverseInterlacingRowSchedule lam mu) := by
  intro pref suff heq
  have hcounts : ∀ row : Fin (r + 2),
      pref.count row ≤ interlacingGap lam mu row := by
    intro row
    have hfull := reverseInterlacingRowSchedule_count lam mu row
    rw [heq, List.count_append] at hfull
    omega
  rw [arbitraryRowPathWeight_eq_foldl]
  exact (foldl_interlaces_of_count_le_gap h pref hcounts).antitone_ambient

theorem reverseInterlacingPolynomialSeed_polarization
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu)
    (a b : Fin (r + 2)) (hab : a < b) :
    polarization (r + 1) (n + 1) a b
      (reverseInterlacingPolynomialSeed lam mu p) = 0 := by
  let q : HarmonicYoungSpace (n := n + 1)
      (appendZeroWeight mu) := terminalZeroSelectedBranchIsometry mu p
  have hq := (mem_harmonicYoungSubmodule (appendZeroWeight mu)
    (q : PolynomialSpace (r + 1) (n + 1))).mp q.property
  change polarization (r + 1) (n + 1) a b
    (iteratedArbitraryRowAxialRaise (appendZeroWeight mu) (Fin.last n)
      (reverseInterlacingRowSchedule lam mu)
      (q : PolynomialSpace (r + 1) (n + 1))) = 0
  exact iteratedArbitraryRowAxialRaise_polarization_of_dominantSchedule
    (appendZeroWeight mu) (Fin.last n)
    (reverseInterlacingRowSchedule lam mu)
    (reverseInterlacingRowSchedule_dominantAxialSchedule h)
    (q : PolynomialSpace (r + 1) (n + 1)) hq.2.1 hq.2.2.2 a b hab

end ArbitraryRankInterlacingHighestWeightSeed

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRowAxialFiltrationIdeal

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

def lowerAxisIdeal {r n : ℕ} (k : Fin n) (row : Fin (r + 1)) :
    Ideal (PolynomialSpace r n) :=
  Ideal.span {p : PolynomialSpace r n |
    ∃ i : Fin (r + 1), i < row ∧
      p = MvPolynomial.X (variableIndex i k)}

def lowerAxisGramIdeal {r n : ℕ} (k : Fin n) (row : Fin (r + 1)) :
    Ideal (PolynomialSpace r n) :=
  youngGramRadialIdeal r n ⊔ lowerAxisIdeal k row

theorem axisPolynomial_mem_lowerAxisIdeal {r n : ℕ}
    (k : Fin n) (row i : Fin (r + 1)) (hi : i < row) :
    MvPolynomial.X (variableIndex i k) ∈ lowerAxisIdeal k row := by
  apply Ideal.subset_span
  exact ⟨i, hi, rfl⟩

theorem gram_le_lowerAxisGramIdeal {r n : ℕ}
    (k : Fin n) (row : Fin (r + 1)) :
    youngGramRadialIdeal r n ≤ lowerAxisGramIdeal k row :=
  le_sup_left

end HigherYoungArbitraryRowAxialFiltrationIdeal

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowAxialLeadingOrder

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherYoungArbitraryRowAxialFiltrationIdeal

theorem nonemptyMickelssonPathTerm_mem_lowerAxisIdeal
    {r n : ℕ} (row : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (hS : S.Nonempty) (hsub : S ⊆ precedingRows row)
    (p : PolynomialSpace r n) :
    MvPolynomial.X (variableIndex (polarizationPathStart row S) k) *
        lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p ∈
      lowerAxisIdeal k row := by
  have hstart : polarizationPathStart row S < row :=
    polarizationPathStart_lt_of_nonempty row S hS hsub
  exact (lowerAxisIdeal k row).mul_mem_right
    (lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p)
    (axisPolynomial_mem_lowerAxisIdeal k row
      (polarizationPathStart row S) hstart)

theorem nonemptyMickelssonWeightedPathTerm_mem_lowerAxisIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (hS : S.Nonempty) (hsub : S ⊆ precedingRows row)
    (p : PolynomialSpace r n) :
    polarizationPathCoefficient lam row S •
        (MvPolynomial.X (variableIndex (polarizationPathStart row S) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p) ∈
      lowerAxisIdeal k row := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact (lowerAxisIdeal k row).mul_mem_left _
    (nonemptyMickelssonPathTerm_mem_lowerAxisIdeal row k S hS hsub p)

theorem emptyMickelssonPathTerm_eq_leading
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    polarizationPathCoefficient lam row ∅ •
        (MvPolynomial.X (variableIndex (polarizationPathStart row ∅) k) *
          lowerPolarizationPath
            (((∅ : Finset (Fin (r + 1))).sort (· ≤ ·)) ++ [row]) p) =
      MvPolynomial.C (arbitraryRowLeadingScalar lam row) *
        (MvPolynomial.X (variableIndex row k) * p) := by
  simp [polarizationPathCoefficient, polarizationPathStart,
    lowerPolarizationPath, arbitraryRowLeadingScalar,
    MvPolynomial.smul_eq_C_mul]

theorem arbitraryRowAxialRaise_sub_leading_mul_mem_lowerAxisIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise lam row k p -
        MvPolynomial.C (arbitraryRowLeadingScalar lam row) *
          (MvPolynomial.X (variableIndex row k) * p) ∈
      lowerAxisIdeal k row := by
  classical
  rw [arbitraryRowAxialRaise_apply]
  have hempty : (∅ : Finset (Fin (r + 1))) ∈
      (precedingRows row).powerset := by simp
  rw [← Finset.add_sum_erase _ _ hempty,
    emptyMickelssonPathTerm_eq_leading lam row k p]
  have hrest :
      (∑ S ∈ ((precedingRows row).powerset).erase ∅,
        polarizationPathCoefficient lam row S •
          (MvPolynomial.X (variableIndex (polarizationPathStart row S) k) *
            lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p)) ∈
        lowerAxisIdeal k row := by
    apply Ideal.sum_mem
    intro S hS
    have hnon : S.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hzero
      subst S
      simpa using hS
    have hsub : S ⊆ precedingRows row :=
      Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    exact nonemptyMickelssonWeightedPathTerm_mem_lowerAxisIdeal
      lam row k S hnon hsub p
  convert hrest using 1 <;> ring

theorem arbitraryRowAxialRaise_sub_leading_mul_mem_lowerAxisGramIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise lam row k p -
        MvPolynomial.C (arbitraryRowLeadingScalar lam row) *
          (MvPolynomial.X (variableIndex row k) * p) ∈
      lowerAxisGramIdeal k row := by
  exact Ideal.mem_sup_right
    (arbitraryRowAxialRaise_sub_leading_mul_mem_lowerAxisIdeal
      lam row k p)

end ArbitraryRowAxialLeadingOrder

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankGelfandTsetlinTriangularNormalForm

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialLeadingOrder
open MetricCodes.Spherical.HigherYoungArbitraryRowAxialFiltrationIdeal

def positiveLeadingAxialSchedule {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : List (Fin (r + 1)) → Prop
  | [] => True
  | row :: rows =>
      0 < arbitraryRowLeadingScalar lam row ∧
        positiveLeadingAxialSchedule (raiseWeight lam row) rows

theorem lowerAxisIdeal_mono
    {r n : ℕ} (k : Fin n)
    {i j : Fin (r + 1)} (hij : i ≤ j) :
    lowerAxisIdeal k i ≤ lowerAxisIdeal k j := by
  apply Ideal.span_le.mpr
  rintro q ⟨a, ha, rfl⟩
  exact axisPolynomial_mem_lowerAxisIdeal k j a (lt_of_lt_of_le ha hij)

theorem lowerAxisGramIdeal_mono
    {r n : ℕ} (k : Fin n)
    {i j : Fin (r + 1)} (hij : i ≤ j) :
    lowerAxisGramIdeal k i ≤ lowerAxisGramIdeal k j := by
  unfold lowerAxisGramIdeal
  exact sup_le_sup (le_refl _) (lowerAxisIdeal_mono k hij)

theorem C_mul_mem_ideal_iff
    {r n : ℕ} (I : Ideal (PolynomialSpace r n))
    {c : ℝ} (hc : c ≠ 0) (p : PolynomialSpace r n) :
    MvPolynomial.C c * p ∈ I ↔ p ∈ I := by
  constructor
  · intro hp
    have hinv := I.mul_mem_left (MvPolynomial.C c⁻¹) hp
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one,
      one_mul] at hinv
    exact hinv
  · exact I.mul_mem_left _

theorem arbitraryRowAxialRaise_not_mem_lowerAxisGramIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (hpositive : 0 < arbitraryRowLeadingScalar lam row)
    (hregular : ∀ q : PolynomialSpace r n,
      MvPolynomial.X (variableIndex row k) * q ∈
          lowerAxisGramIdeal k row ↔
        q ∈ lowerAxisGramIdeal k row)
    (p : PolynomialSpace r n)
    (hp : p ∉ lowerAxisGramIdeal k row) :
    arbitraryRowAxialRaise lam row k p ∉ lowerAxisGramIdeal k row := by
  intro hraise
  have hdifference :=
    arbitraryRowAxialRaise_sub_leading_mul_mem_lowerAxisGramIdeal
      lam row k p
  have hleading :
      MvPolynomial.C (arbitraryRowLeadingScalar lam row) *
          (MvPolynomial.X (variableIndex row k) * p) ∈
        lowerAxisGramIdeal k row := by
    have hsubtract :=
      (lowerAxisGramIdeal k row).sub_mem hraise hdifference
    convert hsubtract using 1 <;> ring
  have haxis : MvPolynomial.X (variableIndex row k) * p ∈
      lowerAxisGramIdeal k row :=
    (C_mul_mem_ideal_iff (lowerAxisGramIdeal k row)
      hpositive.ne' _).mp hleading
  exact hp ((hregular p).mp haxis)

theorem iteratedArbitraryRowAxialRaise_not_mem_youngGramRadialIdeal_of_descending
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (k : Fin n) (rows : List (Fin (r + 1)))
    (bound : Fin (r + 1))
    (hdescending : rows.Pairwise (· ≥ ·))
    (hbounded : ∀ row ∈ rows, row ≤ bound)
    (hpositive : positiveLeadingAxialSchedule lam rows)
    (hregular : ∀ (row : Fin (r + 1)) (q : PolynomialSpace r n),
      MvPolynomial.X (variableIndex row k) * q ∈
          lowerAxisGramIdeal k row ↔
        q ∈ lowerAxisGramIdeal k row)
    (p : PolynomialSpace r n)
    (hp : p ∉ lowerAxisGramIdeal k bound) :
    iteratedArbitraryRowAxialRaise lam k rows p ∉
      youngGramRadialIdeal r n := by
  induction rows generalizing lam bound p with
  | nil =>
      change p ∉ youngGramRadialIdeal r n
      intro hgram
      exact hp (gram_le_lowerAxisGramIdeal k bound hgram)
  | cons row tail ih =>
      have hrowbound : row ≤ bound := hbounded row (by simp)
      have hpstage : p ∉ lowerAxisGramIdeal k row := by
        intro hstage
        exact hp (lowerAxisGramIdeal_mono k hrowbound hstage)
      have hpair := List.pairwise_cons.mp hdescending
      have hstep :
          arbitraryRowAxialRaise lam row k p ∉
            lowerAxisGramIdeal k row :=
        arbitraryRowAxialRaise_not_mem_lowerAxisGramIdeal
          lam row k hpositive.1 (hregular row) p hpstage
      change iteratedArbitraryRowAxialRaise (raiseWeight lam row)
          k tail (arbitraryRowAxialRaise lam row k p) ∉
        youngGramRadialIdeal r n
      apply ih (lam := raiseWeight lam row) (bound := row)
        (p := arbitraryRowAxialRaise lam row k p)
      · exact hpair.2
      · intro j hj
        exact hpair.1 j hj
      · exact hpositive.2
      · exact hstep

end ArbitraryRankGelfandTsetlinTriangularNormalForm

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators MonomialOrder

namespace ArbitraryRowMickelssonGramQuotient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungCoprimeLeadingBuchberger
open MetricCodes.Spherical.HigherYoungCoprimeLeadingRegularSequence

theorem rowAxis_not_mem_gramPair_weighted_leading_support_allRank
    {r n : ℕ} (hn : 2 * r < n)
    (row : Fin (r + 1)) (z : UpperGramPair r) :
    variableIndex row (Fin.last n) ∉
      ((weightedMonomialOrder (gramVariableNatWeight r (n + 1))).degree
        (gramPairPolynomial (n + 1) z)).support := by
  have hstable : 2 * r < n + 1 := by omega
  rw [gramPairPolynomial_weighted_degree hstable z,
    gramPivotExponent_support]
  simp only [gramPivotVariables, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h)
  · have hcoord :=
      ((variableIndex_eq_iff_harmonicLift
        row z.val.1 (Fin.last n) (gramPivot hstable z)).mp h).2
    have hval := congrArg Fin.val hcoord
    have hfirst := z.val.1.isLt
    have hsecond := z.val.2.isLt
    simp only [Fin.val_last, gramPivot_val] at hval
    omega
  · have hcoord :=
      ((variableIndex_eq_iff_harmonicLift
        row z.val.2 (Fin.last n) (gramPivot hstable z)).mp h).2
    have hval := congrArg Fin.val hcoord
    have hfirst := z.val.1.isLt
    have hsecond := z.val.2.isLt
    simp only [Fin.val_last, gramPivot_val] at hval
    omega

theorem rowAxis_not_mem_gramQuadraticList_weighted_leading_support_allRank
    {r n : ℕ} (hn : 2 * r < n) (row : Fin (r + 1))
    (g : PolynomialSpace r (n + 1))
    (hg : g ∈ gramQuadraticList r (n + 1)) :
    variableIndex row (Fin.last n) ∉
      ((weightedMonomialOrder (gramVariableNatWeight r (n + 1))).degree
        g).support := by
  unfold gramQuadraticList at hg
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hg
  exact rowAxis_not_mem_gramPair_weighted_leading_support_allRank hn row z

end ArbitraryRowMickelssonGramQuotient

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators MonomialOrder

namespace HigherYoungArbitraryRankAxialAssociatedGraded

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramQuotient
open MetricCodes.Spherical.HigherYoungArbitraryRowAxialFiltrationIdeal
open MetricCodes.Spherical.HigherYoungCoprimeLeadingBuchberger
open MetricCodes.Spherical.HigherYoungCoprimeLeadingRegularSequence

def lowerAxisPolynomialList
    {r n : ℕ} (k : Fin n) (row : Fin (r + 1)) :
    List (PolynomialSpace r n) :=
  ((Finset.univ.filter (fun i : Fin (r + 1) => i < row)).toList).map
    (fun i => MvPolynomial.X (variableIndex i k))

theorem mem_lowerAxisPolynomialList_iff
    {r n : ℕ} (k : Fin n) (row : Fin (r + 1))
    (p : PolynomialSpace r n) :
    p ∈ lowerAxisPolynomialList k row ↔
      ∃ i : Fin (r + 1), i < row ∧
        p = MvPolynomial.X (variableIndex i k) := by
  classical
  simp [lowerAxisPolynomialList, eq_comm]

theorem lowerAxisPolynomialList_ideal
    {r n : ℕ} (k : Fin n) (row : Fin (r + 1)) :
    Ideal.ofList (lowerAxisPolynomialList k row) =
      lowerAxisIdeal k row := by
  change
    Ideal.span {p : PolynomialSpace r n |
      p ∈ lowerAxisPolynomialList k row} =
      Ideal.span {p : PolynomialSpace r n |
        ∃ i : Fin (r + 1), i < row ∧
          p = MvPolynomial.X (variableIndex i k)}
  congr 1
  ext p
  exact mem_lowerAxisPolynomialList_iff k row p

def lowerAxisGramPolynomialList
    {r n : ℕ} (k : Fin n) (row : Fin (r + 1)) :
    List (PolynomialSpace r n) :=
  gramQuadraticList r n ++ lowerAxisPolynomialList k row

theorem lowerAxisGramPolynomialList_ideal
    {r n : ℕ} (k : Fin n) (row : Fin (r + 1)) :
    Ideal.ofList (lowerAxisGramPolynomialList k row) =
      lowerAxisGramIdeal k row := by
  rw [lowerAxisGramPolynomialList, Ideal.ofList_append,
    gramQuadraticList_ideal_eq_youngGramRadialIdeal,
    lowerAxisPolynomialList_ideal]
  rfl

theorem lowerAxisGramPolynomialList_weighted_monic
    {r n : ℕ} (hn : 2 * r < n)
    (k : Fin n) (row : Fin (r + 1))
    (p : PolynomialSpace r n)
    (hp : p ∈ lowerAxisGramPolynomialList k row) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).Monic p := by
  rcases List.mem_append.mp hp with hp | hp
  · exact gramQuadraticList_weighted_monic hn p hp
  · obtain ⟨i, _, rfl⟩ :=
      (mem_lowerAxisPolynomialList_iff k row p).mp hp
    exact MonomialOrder.monic_X

theorem lowerAxisPolynomialList_weighted_degree_pairwise_disjoint
    {r n : ℕ} (k : Fin n) (row : Fin (r + 1)) :
    (lowerAxisPolynomialList k row).Pairwise
      (fun p q => Disjoint
        ((weightedMonomialOrder (gramVariableNatWeight r n)).degree p).support
        ((weightedMonomialOrder (gramVariableNatWeight r n)).degree q).support) := by
  classical
  rw [lowerAxisPolynomialList, List.pairwise_map]
  apply (Finset.nodup_toList
    (Finset.univ.filter (fun i : Fin (r + 1) => i < row))).imp
  intro i j hij
  rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
  simp only [Finsupp.support_single _ one_ne_zero,
    Finset.disjoint_singleton]
  intro h
  exact hij ((variableIndex_eq_iff_harmonicLift i j k k).mp h).1

theorem gramPairPolynomial_lowerAxis_weighted_degree_disjoint
    {r n : ℕ} (hn : 2 * r < n)
    (row axisRow : Fin (r + 1))
    (z : UpperGramPair r) :
    Disjoint
      ((weightedMonomialOrder
        (gramVariableNatWeight r (n + 1))).degree
          (gramPairPolynomial (n + 1) z)).support
      ((weightedMonomialOrder
        (gramVariableNatWeight r (n + 1))).degree
          (MvPolynomial.X
            (variableIndex axisRow (Fin.last n)) :
              PolynomialSpace r (n + 1))).support := by
  rw [MonomialOrder.degree_X]
  simp only [Finsupp.support_single _ one_ne_zero,
    Finset.disjoint_singleton_right]
  exact rowAxis_not_mem_gramPair_weighted_leading_support_allRank
    hn axisRow z

theorem lowerAxisGramPolynomialList_weighted_degree_pairwise_disjoint
    {r n : ℕ} (hn : 2 * r < n)
    (row : Fin (r + 1)) :
    (lowerAxisGramPolynomialList (Fin.last n) row).Pairwise
      (fun p q => Disjoint
        ((weightedMonomialOrder
          (gramVariableNatWeight r (n + 1))).degree p).support
        ((weightedMonomialOrder
          (gramVariableNatWeight r (n + 1))).degree q).support) := by
  rw [lowerAxisGramPolynomialList, List.pairwise_append]
  refine ⟨gramQuadraticList_weighted_degree_pairwise_disjoint
    (by omega),
    lowerAxisPolynomialList_weighted_degree_pairwise_disjoint
      (Fin.last n) row, ?_⟩
  intro g hg a ha
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, _, rfl⟩ :=
    (mem_lowerAxisPolynomialList_iff (Fin.last n) row a).mp ha
  exact gramPairPolynomial_lowerAxis_weighted_degree_disjoint
    hn row i z

theorem selectedAxis_not_mem_lowerAxisGramPolynomialList_leading_support
    {r n : ℕ} (hn : 2 * r < n) (row : Fin (r + 1))
    (p : PolynomialSpace r (n + 1))
    (hp : p ∈ lowerAxisGramPolynomialList (Fin.last n) row) :
    variableIndex row (Fin.last n) ∉
      ((weightedMonomialOrder
        (gramVariableNatWeight r (n + 1))).degree p).support := by
  rcases List.mem_append.mp hp with hp | hp
  · exact rowAxis_not_mem_gramQuadraticList_weighted_leading_support_allRank
      hn row p hp
  · obtain ⟨i, hi, rfl⟩ :=
      (mem_lowerAxisPolynomialList_iff (Fin.last n) row p).mp hp
    rw [MonomialOrder.degree_X]
    simp only [Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton]
    intro h
    have heq :=
      ((variableIndex_eq_iff_harmonicLift row i
        (Fin.last n) (Fin.last n)).mp h).1
    exact (ne_of_lt hi) heq.symm

theorem lowerAxisGramIdeal_axis_mul_mem_iff
    {r n : ℕ} (hn : 2 * r < n)
    (row : Fin (r + 1)) (p : PolynomialSpace r (n + 1)) :
    MvPolynomial.X (variableIndex row (Fin.last n)) * p ∈
        lowerAxisGramIdeal (Fin.last n) row ↔
      p ∈ lowerAxisGramIdeal (Fin.last n) row := by
  constructor
  · intro hp
    rw [← lowerAxisGramPolynomialList_ideal] at hp ⊢
    exact mem_of_X_mul_mem_of_avoids_leading_support
      (weightedMonomialOrder (gramVariableNatWeight r (n + 1)))
      (lowerAxisGramPolynomialList (Fin.last n) row)
      (lowerAxisGramPolynomialList_weighted_monic (by omega)
        (Fin.last n) row)
      (pairwise_coprime_monic_leadingDivisibility
        (weightedMonomialOrder (gramVariableNatWeight r (n + 1)))
        (lowerAxisGramPolynomialList (Fin.last n) row)
        (lowerAxisGramPolynomialList_weighted_monic (by omega)
          (Fin.last n) row)
        (lowerAxisGramPolynomialList_weighted_degree_pairwise_disjoint
          hn row))
      (variableIndex row (Fin.last n))
      (selectedAxis_not_mem_lowerAxisGramPolynomialList_leading_support
        hn row) p hp
  · exact (lowerAxisGramIdeal (Fin.last n) row).mul_mem_left _

end HigherYoungArbitraryRankAxialAssociatedGraded

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace HigherYoungIteratedAxialProjectionSemigroup

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungMixedGapBranching
open MetricCodes.Spherical.HigherYoungSameAxisTraceIdeal

theorem simultaneousHarmonicProjection_residual_mem_gram_of_two_le
    {r n m : ℕ} (hm : 2 ≤ m)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    ((p : PolynomialSpace r n) -
      ((simultaneousHarmonicProjection r n m p).val :
        PolynomialSpace r n)) ∈ youngGramRadialIdeal r n := by
  cases m with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ k =>
          exact
            simultaneousHarmonicProjection_residual_mem_youngGramRadialIdeal
              (r := r) (n := n) (m := k) p

theorem harmonicYoung_eq_zero_of_mem_youngGramRadialIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam)
    (hp : (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n) :
    p = 0 := by
  apply Subtype.ext
  apply (SpherePacking.Fischer.polynomialInner_self_eq_zero
    ((r + 1) * n) (p : PolynomialSpace r n)).mp
  exact polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
    (p : PolynomialSpace r n) (p : PolynomialSpace r n)
    ((mem_harmonicYoungSubmodule lam (p : PolynomialSpace r n)).mp
      p.property).2.2.1 hp

end HigherYoungIteratedAxialProjectionSemigroup

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankAxialTransverseRetraction

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherYoungArbitraryRowAxialFiltrationIdeal
open MetricCodes.Spherical.HigherYoungIteratedAxialProjectionSemigroup
open MetricCodes.Spherical.ThreeRowYoungBranching

def axialTransverseCoordinate {r n : ℕ} :
    Fin ((r + 2) * (n + 1)) → PolynomialSpace r n :=
  fun a =>
    let z := (finProdFinEquiv
      (m := r + 2) (n := n + 1)).symm a
    Fin.lastCases (0 : PolynomialSpace r n)
      (fun i : Fin (r + 1) =>
        Fin.lastCases (0 : PolynomialSpace r n)
          (fun j : Fin n => MvPolynomial.X (variableIndex i j)) z.2)
      z.1

def axialTransverseRetraction {r n : ℕ} :
    PolynomialSpace (r + 1) (n + 1) →ₐ[ℝ]
      PolynomialSpace r n :=
  MvPolynomial.aeval axialTransverseCoordinate

@[simp] theorem axialTransverseRetraction_X_castSucc
    {r n : ℕ} (i : Fin (r + 1)) (j : Fin n) :
    axialTransverseRetraction
        (MvPolynomial.X
          (variableIndex (r := r + 1) i.castSucc j.castSucc)) =
      (MvPolynomial.X (variableIndex (r := r) i j) : PolynomialSpace r n) := by
  simp [axialTransverseRetraction, axialTransverseCoordinate, variableIndex]

@[simp] theorem axialTransverseRetraction_X_lastCoordinate
    {r n : ℕ} (i : Fin (r + 2)) :
    axialTransverseRetraction
        (MvPolynomial.X
          (variableIndex (r := r + 1) i (Fin.last n))) =
      (0 : PolynomialSpace r n) := by
  induction i using Fin.lastCases with
  | last =>
      simp [axialTransverseRetraction, axialTransverseCoordinate,
        variableIndex]
  | cast i =>
      simp [axialTransverseRetraction, axialTransverseCoordinate,
        variableIndex]

@[simp] theorem axialTransverseRetraction_X_lastRow
    {r n : ℕ} (j : Fin (n + 1)) :
    axialTransverseRetraction
        (MvPolynomial.X
          (variableIndex (r := r + 1) (Fin.last (r + 1)) j)) =
      (0 : PolynomialSpace r n) := by
  simp [axialTransverseRetraction, axialTransverseCoordinate, variableIndex]

@[simp] theorem axialTransverseRetraction_transversePolynomial
    {r n : ℕ} (p : PolynomialSpace r n) :
    axialTransverseRetraction
      (transversePolynomial (r := r) n p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
      let z := (finProdFinEquiv (m := r + 1) (n := n)).symm a
      have ha : variableIndex z.1 z.2 = a :=
        (finProdFinEquiv (m := r + 1) (n := n)).apply_symm_apply a
      rw [map_mul, map_mul, hp]
      rw [← ha, transversePolynomial_X,
        axialTransverseRetraction_X_castSucc]

@[simp] theorem axialTransverseRetraction_terminalZeroSelectedBranch
    {r n : ℕ} (mu : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) mu) :
    axialTransverseRetraction
      ((terminalZeroSelectedBranchIsometry mu p :
        HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu)) :
          PolynomialSpace (r + 1) (n + 1)) =
      (p : PolynomialSpace r n) := by
  change axialTransverseRetraction
    (transversePolynomial n (p : PolynomialSpace r n)) = _
  exact axialTransverseRetraction_transversePolynomial
    (p : PolynomialSpace r n)

end ArbitraryRankAxialTransverseRetraction

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace ArbitraryRankAxialRetractionGramImage

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAxialTransverseRetraction

theorem axialTransverseRetraction_rowPairingPolynomial_castSucc
    {r n : ℕ} (i j : Fin (r + 1)) :
    axialTransverseRetraction
      (rowPairingPolynomial (r := r + 1) (n := n + 1)
        i.castSucc j.castSucc) =
      rowPairingPolynomial (r := r) (n := n) i j := by
  rw [rowPairingPolynomial, map_sum, Fin.sum_univ_castSucc]
  simp only [map_mul, axialTransverseRetraction_X_castSucc,
    axialTransverseRetraction_X_lastCoordinate, zero_mul, add_zero]
  rfl

theorem axialTransverseRetraction_rowPairingPolynomial_last_left
    {r n : ℕ} (j : Fin (r + 2)) :
    axialTransverseRetraction
      (rowPairingPolynomial (r := r + 1) (n := n + 1)
        (Fin.last (r + 1)) j) = (0 : PolynomialSpace r n) := by
  rw [rowPairingPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_mul, axialTransverseRetraction_X_lastRow, zero_mul]

theorem axialTransverseRetraction_rowPairingPolynomial_last_right
    {r n : ℕ} (i : Fin (r + 2)) :
    axialTransverseRetraction
      (rowPairingPolynomial (r := r + 1) (n := n + 1)
        i (Fin.last (r + 1))) = (0 : PolynomialSpace r n) := by
  rw [rowPairingPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_mul, axialTransverseRetraction_X_lastRow, mul_zero]

theorem axialTransverseRetraction_rowPairingPolynomial_mem
    {r n : ℕ} (i j : Fin (r + 2)) :
    axialTransverseRetraction
      (rowPairingPolynomial (r := r + 1) (n := n + 1) i j) ∈
        youngGramRadialIdeal r n := by
  induction i using Fin.lastCases with
  | last =>
      rw [axialTransverseRetraction_rowPairingPolynomial_last_left]
      exact (youngGramRadialIdeal r n).zero_mem
  | cast i =>
      induction j using Fin.lastCases with
      | last =>
          rw [axialTransverseRetraction_rowPairingPolynomial_last_right]
          exact (youngGramRadialIdeal r n).zero_mem
      | cast j =>
          rw [axialTransverseRetraction_rowPairingPolynomial_castSucc]
          exact rowPairingPolynomial_mem_youngGramRadialIdeal i j

theorem map_axialTransverseRetraction_youngGramRadialIdeal_le
    {r n : ℕ} :
    Ideal.map axialTransverseRetraction
      (youngGramRadialIdeal (r + 1) (n + 1)) ≤
        youngGramRadialIdeal r n := by
  rw [Ideal.map_le_iff_le_comap, youngGramRadialIdeal,
    Ideal.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact axialTransverseRetraction_rowPairingPolynomial_mem i j

end ArbitraryRankAxialRetractionGramImage

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankAxialRetractionLowerIdeal

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAxialTransverseRetraction
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAxialRetractionGramImage
open MetricCodes.Spherical.HigherYoungArbitraryRowAxialFiltrationIdeal

theorem map_axialTransverseRetraction_lowerAxisIdeal_eq_bot
    {r n : ℕ} (row : Fin (r + 2)) :
    Ideal.map (axialTransverseRetraction (r := r) (n := n))
        (lowerAxisIdeal (Fin.last n) row) = ⊥ := by
  apply le_antisymm _ bot_le
  rw [Ideal.map_le_iff_le_comap, lowerAxisIdeal, Ideal.span_le]
  rintro p ⟨i, _, rfl⟩
  change axialTransverseRetraction
    (MvPolynomial.X
      (variableIndex (r := r + 1) i (Fin.last n))) = 0
  exact axialTransverseRetraction_X_lastCoordinate i

theorem map_axialTransverseRetraction_lowerAxisGramIdeal_le
    {r n : ℕ} (row : Fin (r + 2)) :
    Ideal.map (axialTransverseRetraction (r := r) (n := n))
        (lowerAxisGramIdeal (Fin.last n) row) ≤
      youngGramRadialIdeal r n := by
  rw [lowerAxisGramIdeal, Ideal.map_sup,
    map_axialTransverseRetraction_lowerAxisIdeal_eq_bot row,
    sup_bot_eq]
  exact map_axialTransverseRetraction_youngGramRadialIdeal_le

theorem axialTransverseRetraction_mem_lowerAxisGramIdeal
    {r n : ℕ} (row : Fin (r + 2))
    {p : PolynomialSpace (r + 1) (n + 1)}
    (hp : p ∈ lowerAxisGramIdeal (Fin.last n) row) :
    axialTransverseRetraction p ∈ youngGramRadialIdeal r n := by
  exact map_axialTransverseRetraction_lowerAxisGramIdeal_le row
    (Ideal.mem_map_of_mem axialTransverseRetraction hp)

end ArbitraryRankAxialRetractionLowerIdeal

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankAxialTransverseSeedNonvanishing

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAxialTransverseRetraction
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAxialRetractionLowerIdeal
open MetricCodes.Spherical.HigherYoungArbitraryRowAxialFiltrationIdeal
open MetricCodes.Spherical.HigherYoungIteratedAxialProjectionSemigroup
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem terminalZeroSelectedBranch_not_mem_lowerAxisGramIdeal
    {r n : ℕ} (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2))
    (p : HarmonicYoungSpace (n := n) mu) (hp : p ≠ 0) :
    ((terminalZeroSelectedBranchIsometry mu p :
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu)) :
        PolynomialSpace (r + 1) (n + 1)) ∉
      lowerAxisGramIdeal (Fin.last n) row := by
  intro hmem
  have hsource :
      (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n := by
    have hret := axialTransverseRetraction_mem_lowerAxisGramIdeal
      row hmem
    rwa [axialTransverseRetraction_terminalZeroSelectedBranch] at hret
  exact hp (harmonicYoung_eq_zero_of_mem_youngGramRadialIdeal
    mu p hsource)

end ArbitraryRankAxialTransverseSeedNonvanishing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankInterlacingTriangularCoefficient

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinTriangularNormalForm
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAxialTransverseSeedNonvanishing
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherYoungArbitraryRankAxialAssociatedGraded
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem interlacingRowSchedule_pairwise_le
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) :
    (interlacingRowSchedule lam mu).Pairwise (· ≤ ·) := by
  unfold interlacingRowSchedule
  apply List.pairwise_flatMap.mpr
  constructor
  · intro row _
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · apply (List.sortedLT_finRange (r + 2)).pairwise.imp
    intro i j hij x hx y hy
    have hx' : x = i := (List.mem_replicate.mp hx).2
    have hy' : y = j := (List.mem_replicate.mp hy).2
    simpa [hx', hy'] using le_of_lt hij

theorem reverseInterlacingRowSchedule_pairwise_ge
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) :
    (reverseInterlacingRowSchedule lam mu).Pairwise (· ≥ ·) := by
  unfold reverseInterlacingRowSchedule
  apply List.pairwise_reverse.mpr
  exact interlacingRowSchedule_pairwise_le lam mu

theorem reverseInterlacingRowSchedule_prefix_count_le
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (pref suffix : List (Fin (r + 2)))
    (hdecomp : pref ++ suffix = reverseInterlacingRowSchedule lam mu)
    (row : Fin (r + 2)) :
    pref.count row ≤ interlacingGap lam mu row := by
  have hcount := congrArg (List.count row) hdecomp
  rw [List.count_append,
    reverseInterlacingRowSchedule_count] at hcount
  omega

theorem reverseInterlacingRowSchedule_prefix_leadingScalar_pos
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (h : Interlaces lam mu)
    (pref suffix : List (Fin (r + 2)))
    (row : Fin (r + 2))
    (hdecomp : pref ++ row :: suffix =
      reverseInterlacingRowSchedule lam mu) :
    0 < arbitraryRowLeadingScalar
      (arbitraryRowPathWeight (appendZeroWeight mu) pref) row := by
  rw [arbitraryRowPathWeight_eq_foldl]
  apply foldl_arbitraryRowLeadingScalar_pos_of_count_lt_gap h pref
  · intro i
    exact reverseInterlacingRowSchedule_prefix_count_le
      lam mu pref (row :: suffix) hdecomp i
  · have hcount := congrArg (List.count row) hdecomp
    rw [List.count_append, List.count_cons_self,
      reverseInterlacingRowSchedule_count] at hcount
    omega

theorem reverseInterlacingRowSchedule_positiveLeading
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ} (h : Interlaces lam mu) :
    positiveLeadingAxialSchedule (appendZeroWeight mu)
      (reverseInterlacingRowSchedule lam mu) := by
  have haux : ∀ (pref suffix : List (Fin (r + 2))),
      pref ++ suffix = reverseInterlacingRowSchedule lam mu →
        positiveLeadingAxialSchedule
          (arbitraryRowPathWeight (appendZeroWeight mu) pref) suffix := by
    intro pref suffix
    induction suffix generalizing pref with
    | nil =>
        intro _
        trivial
    | cons row tail ih =>
        intro hdecomp
        constructor
        · exact reverseInterlacingRowSchedule_prefix_leadingScalar_pos
            h pref tail row hdecomp
        · have hupdate :
              arbitraryRowPathWeight (appendZeroWeight mu)
                  (pref ++ [row]) =
                raiseWeight
                  (arbitraryRowPathWeight (appendZeroWeight mu) pref) row := by
              rw [arbitraryRowPathWeight_eq_foldl,
                arbitraryRowPathWeight_eq_foldl, List.foldl_append]
              simp
          rw [← hupdate]
          apply ih (pref ++ [row])
          simpa [List.append_assoc] using hdecomp
  simpa [arbitraryRowPathWeight] using
    haux [] (reverseInterlacingRowSchedule lam mu) rfl

theorem reverseInterlacingPolynomialSeed_not_mem_youngGramRadialIdeal
    {r n : ℕ} (hn : 2 * (r + 1) < n)
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu) (hp : p ≠ 0) :
    reverseInterlacingPolynomialSeed lam mu p ∉
      youngGramRadialIdeal (r + 1) (n + 1) := by
  change
    iteratedArbitraryRowAxialRaise
      (appendZeroWeight mu) (Fin.last n)
      (reverseInterlacingRowSchedule lam mu)
      ((terminalZeroSelectedBranchIsometry mu p :
        HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu)) :
          PolynomialSpace (r + 1) (n + 1)) ∉
      youngGramRadialIdeal (r + 1) (n + 1)
  apply iteratedArbitraryRowAxialRaise_not_mem_youngGramRadialIdeal_of_descending
    (appendZeroWeight mu) (Fin.last n)
    (reverseInterlacingRowSchedule lam mu) (Fin.last (r + 1))
  · exact reverseInterlacingRowSchedule_pairwise_ge lam mu
  · intro row _
    exact Fin.le_last row
  · exact reverseInterlacingRowSchedule_positiveLeading h
  · intro row q
    exact lowerAxisGramIdeal_axis_mul_mem_iff hn row q
  · exact terminalZeroSelectedBranch_not_mem_lowerAxisGramIdeal
      mu (Fin.last (r + 1)) p hp

end ArbitraryRankInterlacingTriangularCoefficient

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankHarmonicBranch

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungBranchingFibres

theorem young_pderiv_eq_zero_of_isHomogeneous_zero
    {r n : ℕ} (x : Fin ((r + 1) * n))
    (p : PolynomialSpace r n)
    (hp : p.IsHomogeneous 0) :
    MvPolynomial.pderiv x p = 0 := by
  have hdegree : p.totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous
      (Fin ((r + 1) * n))).mpr hp
  have hconstant : p = MvPolynomial.C (AddMonoidAlgebra.coeff p 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree
  rw [hconstant, MvPolynomial.pderiv_C]

theorem traceOperator_eq_zero_of_isHomogeneous_degree_lt_two
    {r n d : ℕ} (hd : d < 2)
    (p : PolynomialSpace r n) (hp : p.IsHomogeneous d)
    (i j : Fin (r + 1)) :
    traceOperator r n i j p = 0 := by
  rw [traceOperator_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hfirst :
      (MvPolynomial.pderiv (variableIndex j k) p).IsHomogeneous 0 := by
    simpa only [show d - 1 = 0 by omega] using hp.pderiv
  exact young_pderiv_eq_zero_of_isHomogeneous_zero
    (variableIndex i k) _ hfirst

theorem homogeneous_mem_youngGramRadialIdeal_eq_zero_of_degree_lt_two
    {r n d : ℕ} (hd : d < 2)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) d)
    (hp : (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n) :
    p = 0 := by
  apply Subtype.ext
  apply (SpherePacking.Fischer.polynomialInner_self_eq_zero
    ((r + 1) * n) (p : PolynomialSpace r n)).mp
  exact polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
    (p : PolynomialSpace r n) (p : PolynomialSpace r n)
    (fun i j =>
      traceOperator_eq_zero_of_isHomogeneous_degree_lt_two
        hd (p : PolynomialSpace r n) p.property i j)
    hp

theorem simultaneousHarmonicProjection_eq_zero_iff_gramIdeal_all_degree
    {r n d : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) d) :
    simultaneousHarmonicProjection r n d p = 0 ↔
      (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n := by
  by_cases hd : 2 ≤ d
  · exact simultaneousHarmonicProjection_eq_zero_iff_gramIdeal hd p
  · have hsmall : d < 2 := by omega
    have htrace : p ∈ homogeneousTraceFreeSubmodule r n d := by
      rw [mem_homogeneousTraceFreeSubmodule]
      exact fun i j =>
        traceOperator_eq_zero_of_isHomogeneous_degree_lt_two
          hsmall (p : PolynomialSpace r n) p.property i j
    let q : homogeneousTraceFreeSubmodule r n d := ⟨p, htrace⟩
    have hfix : simultaneousHarmonicProjection r n d p = q :=
      simultaneousHarmonicProjection_traceFree q
    constructor
    · intro hzero
      have hq : q = 0 := hfix.symm.trans hzero
      have hpzero : p = 0 := by
        calc
          p = q.val := rfl
          _ = (0 : homogeneousTraceFreeSubmodule r n d).val :=
            congrArg Subtype.val hq
          _ = 0 := rfl
      simp [hpzero]
    · intro hgram
      have hpzero :=
        homogeneous_mem_youngGramRadialIdeal_eq_zero_of_degree_lt_two
          hsmall p hgram
      simp [hpzero]

theorem youngHarmonicLift_eq_zero_iff_gramIdeal_all_degree
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : homogeneousYoungHighestWeightSubmodule (n := n) lam) :
    youngHarmonicLift lam p = 0 ↔
      ((p.val : SpherePacking.Fischer.Homogeneous
        ((r + 1) * n) (∑ i, lam i)) : PolynomialSpace r n) ∈
        youngGramRadialIdeal r n := by
  rw [← simultaneousHarmonicProjection_eq_zero_iff_gramIdeal_all_degree
    p.val]
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg
      (fun q : HarmonicYoungSpace (n := n) lam =>
        (q : PolynomialSpace r n)) h
  · intro h
    apply Subtype.ext
    exact congrArg
      (fun q : homogeneousTraceFreeSubmodule r n (∑ i, lam i) =>
        (q.val : PolynomialSpace r n)) h

theorem harmonicBranchOfHighestWeightSeed_injective_iff_gramIdeal_all_degree
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (seed : E →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n) lam) :
    Function.Injective (harmonicBranchOfHighestWeightSeed lam seed) ↔
      ∀ p : E,
        ((((seed p).val : SpherePacking.Fischer.Homogeneous
          ((r + 1) * n) (∑ i, lam i)) : PolynomialSpace r n) ∈
          youngGramRadialIdeal r n) → p = 0 := by
  constructor
  · intro hinjective p hp
    apply hinjective
    rw [map_zero]
    exact (youngHarmonicLift_eq_zero_iff_gramIdeal_all_degree
      lam (seed p)).mpr hp
  · intro hkernel p q hpq
    have hzero :
        harmonicBranchOfHighestWeightSeed lam seed (p - q) = 0 := by
      rw [map_sub, hpq, sub_self]
    have hradial :
        ((((seed (p - q)).val : SpherePacking.Fischer.Homogeneous
          ((r + 1) * n) (∑ i, lam i)) : PolynomialSpace r n) ∈
          youngGramRadialIdeal r n) :=
      (youngHarmonicLift_eq_zero_iff_gramIdeal_all_degree
        lam (seed (p - q))).mp hzero
    exact sub_eq_zero.mp (hkernel (p - q) hradial)

end ArbitraryRankHarmonicBranch

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankGelfandTsetlinHarmonicIsometry

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingHighestWeightSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingTriangularCoefficient
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherRepresentationGraph

def reverseInterlacingHighestWeightSeed
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n + 1) lam where
  toFun p := by
    refine ⟨⟨reverseInterlacingPolynomialSeed lam mu p,
      reverseInterlacingPolynomialSeed_isHomogeneous lam mu h p⟩, ?_⟩
    apply (mem_homogeneousYoungHighestWeightSubmodule lam _).mpr
    exact ⟨reverseInterlacingPolynomialSeed_rowEuler lam mu h p,
      reverseInterlacingPolynomialSeed_polarization lam mu h p⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (reverseInterlacingPolynomialSeed lam mu) p q
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (reverseInterlacingPolynomialSeed lam mu) c p

def reverseInterlacingHarmonicBranch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam :=
  harmonicBranchOfHighestWeightSeed lam
    (reverseInterlacingHighestWeightSeed lam mu h)

theorem reverseInterlacingHarmonicBranch_injective_iff_gramIdeal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    Function.Injective (reverseInterlacingHarmonicBranch (n := n) lam mu h) ↔
      ∀ p : HarmonicYoungSpace (n := n) mu,
        reverseInterlacingPolynomialSeed lam mu p ∈
          youngGramRadialIdeal (r + 1) (n + 1) → p = 0 := by
  exact harmonicBranchOfHighestWeightSeed_injective_iff_gramIdeal_all_degree
    lam (reverseInterlacingHighestWeightSeed lam mu h)

theorem reverseInterlacingHarmonicBranch_injective_of_not_mem
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hnonzero : ∀ (p : HarmonicYoungSpace (n := n) mu),
      p ≠ 0 → reverseInterlacingPolynomialSeed lam mu p ∉
        youngGramRadialIdeal (r + 1) (n + 1)) :
    Function.Injective (reverseInterlacingHarmonicBranch (n := n) lam mu h) := by
  apply (reverseInterlacingHarmonicBranch_injective_iff_gramIdeal
    lam mu h).mpr
  intro p hp
  by_contra hne
  exact hnonzero p hne hp

theorem reverseInterlacingHarmonicBranch_injective
    {r n : ℕ} (hn : 2 * (r + 1) < n)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    Function.Injective (reverseInterlacingHarmonicBranch (n := n) lam mu h) := by
  apply reverseInterlacingHarmonicBranch_injective_of_not_mem lam mu h
  intro p hp
  exact reverseInterlacingPolynomialSeed_not_mem_youngGramRadialIdeal
    hn h p hp

end ArbitraryRankGelfandTsetlinHarmonicIsometry

end

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 80000

open scoped BigOperators InnerProductSpace

namespace AllRankGelfandTsetlinFibreNormalization

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherRepresentationGraph
open SpherePacking.HarmonicCoordinateOperators

def normalizedGelfandTsetlinFibre
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) mu,
      ⟪reverseInterlacingHarmonicBranch lam mu h p,
        reverseInterlacingHarmonicBranch lam mu h q⟫_ℝ =
        c * ⟪p, q⟫_ℝ) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam :=
  normalizedChannelIsometry
    (reverseInterlacingHarmonicBranch lam mu h) c hc hgram

@[simp] theorem normalizedGelfandTsetlinFibre_apply
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) mu,
      ⟪reverseInterlacingHarmonicBranch lam mu h p,
        reverseInterlacingHarmonicBranch lam mu h q⟫_ℝ =
        c * ⟪p, q⟫_ℝ)
    (p : HarmonicYoungSpace (n := n) mu) :
    normalizedGelfandTsetlinFibre lam mu h c hc hgram p =
      (Real.sqrt c)⁻¹ • reverseInterlacingHarmonicBranch lam mu h p := rfl

theorem normalizedGelfandTsetlinFibre_phase_pos
    {c : ℝ} (hc : 0 < c) :
    0 < (Real.sqrt c)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hc)

theorem normalizedGelfandTsetlinFibre_channel_apply
    {r n : ℕ} (source target : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hsource : Interlaces source mu) (htarget : Interlaces target mu)
    (sourceGram targetGram : ℝ)
    (hsourceGram : 0 < sourceGram) (htargetGram : 0 < targetGram)
    (hsourceInner : ∀ p q : HarmonicYoungSpace (n := n) mu,
      ⟪reverseInterlacingHarmonicBranch source mu hsource p,
        reverseInterlacingHarmonicBranch source mu hsource q⟫_ℝ =
        sourceGram * ⟪p, q⟫_ℝ)
    (htargetInner : ∀ p q : HarmonicYoungSpace (n := n) mu,
      ⟪reverseInterlacingHarmonicBranch target mu htarget p,
        reverseInterlacingHarmonicBranch target mu htarget q⟫_ℝ =
        targetGram * ⟪p, q⟫_ℝ)
    (channel : HarmonicYoungSpace (n := n + 1) source →ₗ[ℝ]
      HarmonicYoungSpace (n := n + 1) target)
    (coefficient : ℝ)
    (haxis : ∀ p : HarmonicYoungSpace (n := n) mu,
      channel (reverseInterlacingHarmonicBranch source mu hsource p) =
        coefficient • reverseInterlacingHarmonicBranch target mu htarget p)
    (p : HarmonicYoungSpace (n := n) mu) :
    channel (normalizedGelfandTsetlinFibre
      source mu hsource sourceGram hsourceGram hsourceInner p) =
      (coefficient * Real.sqrt targetGram / Real.sqrt sourceGram) •
        normalizedGelfandTsetlinFibre
          target mu htarget targetGram htargetGram htargetInner p := by
  rw [normalizedGelfandTsetlinFibre_apply,
    normalizedGelfandTsetlinFibre_apply, map_smul,
    haxis, smul_smul, smul_smul]
  congr 1
  have hs : Real.sqrt sourceGram ≠ 0 :=
    (Real.sqrt_pos.mpr hsourceGram).ne'
  have ht : Real.sqrt targetGram ≠ 0 :=
    (Real.sqrt_pos.mpr htargetGram).ne'
  field_simp

#print axioms normalizedGelfandTsetlinFibre_channel_apply

end AllRankGelfandTsetlinFibreNormalization

end

end HigherHarmonicYoung
end Spherical
end MetricCodes

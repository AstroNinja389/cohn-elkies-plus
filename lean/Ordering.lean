import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choice of the last three sites in §2, “Counting the sums”. -/

open Finset

namespace GaussianPacking

variable {k : ℕ}

/-- Remove the least entry and compare the first gap with the available length
per gap. The induction counts indices, so coincident values are allowed. -/
private lemma close_pair_in_interval (d : Fin k → ℝ) (s : Finset (Fin k)) (a b r : ℝ)
    (hs : 2 ≤ s.card) (hl : ∀ i ∈ s, a ≤ d i) (hu : ∀ i ∈ s, d i ≤ b)
    (hlen : b - a ≤ (s.card - 1 : ℝ) * r) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ |d i - d j| ≤ r := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    obtain ⟨x, hx, hmin⟩ := s.exists_min_image d (card_pos.mp (by omega))
    have hcard := card_erase_add_one hx
    obtain ⟨y, hy, hnext⟩ := (s.erase x).exists_min_image d (card_pos.mp (by omega))
    obtain ⟨hne, hys⟩ := mem_erase.mp hy
    by_cases hgap : d y - d x ≤ r
    · exact ⟨y, hys, x, hx, hne, by rwa [abs_of_nonneg (sub_nonneg.mpr (hmin y hys))]⟩
    have htwo : 2 ≤ (s.erase x).card := by
      by_contra! h
      have he : s.card = 2 := by omega
      rw [he] at hlen
      norm_num at hlen
      linarith [hl x hx, hu y hys]
    have hlen' : b - d y ≤ ((s.erase x).card - 1 : ℝ) * r := by
      rw [← hcard, Nat.cast_add, Nat.cast_one] at hlen
      linarith [hl x hx]
    obtain ⟨i, hi, j, hj, hij, hd⟩ :=
      ih _ (erase_ssubset hx) (d y) htwo hnext (fun i hi => hu i (mem_erase.mp hi).2) hlen'
    exact ⟨i, (mem_erase.mp hi).2, j, (mem_erase.mp hj).2, hij, hd⟩

/-- At most half the entries can exceed v, since each such entry uses more than
2v of the total sum of the nonnegative quantities dᵢ + v. -/
private lemma half_in_interval (d : Fin k → ℝ) (v : ℝ) (hv : 0 ≤ v)
    (hl : ∀ i, -v ≤ d i) (hsum : ∑ i, d i ≤ 0) :
    k ≤ 2 * (univ.filter fun i => d i ≤ v).card := by
  let t := univ.filter fun i => ¬d i ≤ v
  have ht : (univ.filter fun i => d i ≤ v).card + t.card = k := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => d i ≤ v))
  by_contra! h
  have hlarge : (k : ℝ) ≤ 2 * t.card := by
    exact_mod_cast (show k ≤ 2 * t.card by omega)
  have hne : t.Nonempty := card_pos.mp (by omega)
  have hlt : ∑ _i ∈ t, 2 * v < ∑ i ∈ t, (d i + v) := by
    apply sum_lt_sum_of_nonempty hne
    intro i hi
    have hi' : v < d i := lt_of_not_ge (mem_filter.mp hi).2
    linarith
  have hle : ∑ i ∈ t, (d i + v) ≤ ∑ i, (d i + v) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ t) (fun i _ _ => by linarith [hl i])
  have htotal := hlt.trans_le hle
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, Fintype.card_fin] at htotal
  linarith [mul_le_mul_of_nonneg_right hlarge hv]

/-- Choose the final site z at the minimum −v, and two other sites i, j with
entries in [−v, v] differing by at most 8v/k. This also covers v = 0. -/
theorem ordering_last_three (hk : 8 ≤ k) (d : Fin k → ℝ) (hsum : ∑ i, d i ≤ 0) :
    ∃ z i j : Fin k, i ≠ z ∧ j ≠ z ∧ i ≠ j ∧
      (∀ l, d z ≤ d l) ∧ d z ≤ 0 ∧ d i ≤ -d z ∧ d j ≤ -d z ∧
      |d i - d j| ≤ 8 * (-d z) / k := by
  have hn : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨z, _, hleast⟩ := univ.exists_min_image d hn
  have hmin : ∀ i, d z ≤ d i := fun i => hleast i (mem_univ _)
  have hz : d z ≤ 0 := by
    by_contra! h
    exact hsum.not_gt (sum_pos (fun i _ => h.trans_le (hmin i)) hn)
  let v := -d z
  have hv : 0 ≤ v := neg_nonneg.mpr hz
  have hlo : ∀ i, -v ≤ d i := by simpa [v] using hmin
  let s := univ.filter fun i => d i ≤ v
  have hhalf : k ≤ 2 * s.card := half_in_interval d v hv hlo hsum
  have hzs : z ∈ s := mem_filter.mpr ⟨mem_univ _, hz.trans hv⟩
  have hcard := card_erase_add_one hzs
  have htwo : 2 ≤ (s.erase z).card := by omega
  have hlen : v - (-v) ≤ ((s.erase z).card - 1 : ℝ) * (8 * v / k) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hfour : (k : ℝ) + 4 ≤ 4 * (s.erase z).card := by
      exact_mod_cast (show k + 4 ≤ 4 * (s.erase z).card by omega)
    rw [← mul_div_assoc, le_div_iff₀ hk']
    linarith [mul_le_mul_of_nonneg_right hfour hv]
  have hhi : ∀ i ∈ s.erase z, d i ≤ v :=
    fun _ hi => (mem_filter.mp (mem_erase.mp hi).2).2
  obtain ⟨i, hi, j, hj, hij, hgap⟩ := close_pair_in_interval d (s.erase z) (-v) v
    (8 * v / k) htwo (fun i _ => hlo i) hhi hlen
  exact ⟨z, i, j, (mem_erase.mp hi).1, (mem_erase.mp hj).1, hij, hmin, hz,
    hhi i hi, hhi j hj, hgap⟩

#print axioms ordering_last_three

/- For the scalar estimates below, s denotes P². -/
private lemma projected_lower {s D v t : ℝ} (hs : 0 < s) (hD : 2 * s ≤ D)
    (hv : v ≤ s / 8) (ht : -v ≤ t ∧ t ≤ v) :
    s / 4 ≤ s - (s + t)^2 / D := by
  rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < D)]
  calc
    (s + t)^2 ≤ (9 * s / 8)^2 :=
      pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) _
    _ ≤ (s - s / 4) * (2 * s) := by nlinarith [sq_nonneg s]
    _ ≤ (s - s / 4) * D := mul_le_mul_of_nonneg_left hD (by linarith)

private lemma projected_gap {s D v x y : ℝ} (hs : 0 < s) (hD : 2 * s ≤ D)
    (hv : v ≤ s / 8) (hx : -v ≤ x ∧ x ≤ v) (hy : -v ≤ y ∧ y ≤ v)
    (hxy : |x - y| ≤ v / 4) :
    (s - (s + x)^2 / D) - (s - (s + y)^2 / D) ≤ v / 2 := by
  have hv0 : 0 ≤ v := by linarith [hx.1, hx.2]
  have hdiff : y - x ≤ v / 4 := by linarith [(abs_le.mp hxy).1]
  have hsum : 0 ≤ 2 * s + x + y := by linarith [hx.1, hy.1]
  have hub : 2 * s + x + y ≤ 2 * D := by linarith [hx.2, hy.2]
  calc
    _ = (y - x) * (2 * s + x + y) / D := by ring
    _ ≤ v / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < D)]
      exact (mul_le_mul_of_nonneg_right hdiff hsum).trans
        (by linarith [mul_le_mul_of_nonneg_left hub hv0])

private lemma log_radius_ratio {s v A B : ℝ} (hs : 0 < s) (hv : 0 ≤ v)
    (ha : 0 < A) (hb : s / 4 ≤ B) (hab : A - B ≤ v / 2) :
    Real.log (A / Real.sqrt (A * B)) ≤ v / s := by
  have hb' : 0 < B := by linarith
  have hlog : Real.log A - Real.log B ≤ 2 * (v / s) := by
    rw [← Real.log_div ha.ne' hb'.ne', ← mul_div_assoc]
    refine (Real.log_le_sub_one_of_pos (div_pos ha hb')).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb', add_mul, one_mul, div_mul_eq_mul_div,
      ← sub_le_iff_le_add, le_div_iff₀ hs]
    linarith [mul_le_mul_of_nonneg_right hab hs.le, mul_le_mul_of_nonneg_left hb hv]
  have hp := mul_pos ha hb'
  rw [Real.log_div ha.ne' (Real.sqrt_pos_of_pos hp).ne', Real.log_sqrt hp.le,
    Real.log_mul ha.ne' hb'.ne']
  linarith

/-- Using the larger projected radius at both sites costs at most v/P² in
logarithmic units. This is the gain from selecting the last site at −v. -/
theorem projected_radius_cost {P D v di dj : ℝ} (hk : 32 ≤ k) (hP : 0 < P)
    (hD : 2 * P^2 ≤ D) (hv : v ≤ P^2 / 8)
    (hi : -v ≤ di ∧ di ≤ v) (hj : -v ≤ dj ∧ dj ≤ v)
    (hij : |di - dj| ≤ 8 * v / k) :
    let A := P^2 - (P^2 + di)^2 / D
    let B := P^2 - (P^2 + dj)^2 / D
    0 < A ∧ 0 < B ∧ Real.log (max A B / Real.sqrt (A * B)) ≤ v / P^2 := by
  intro A B
  have hs : 0 < P^2 := sq_pos_of_pos hP
  have hv0 : 0 ≤ v := by linarith [hi.1, hi.2]
  have hgap : |di - dj| ≤ v / 4 := by
    have hk' : (32 : ℝ) ≤ k := by exact_mod_cast hk
    apply hij.trans
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < k)]
    linarith [mul_le_mul_of_nonneg_left hk' hv0]
  have hA : P^2 / 4 ≤ A := projected_lower hs hD hv hi
  have hB : P^2 / 4 ≤ B := projected_lower hs hD hv hj
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  refine ⟨ha, hb, ?_⟩
  rcases le_total A B with h | h
  · rw [max_eq_right h, mul_comm A B]
    exact log_radius_ratio hs hv0 hb hA
      (projected_gap hs hD hv hj hi (by rwa [abs_sub_comm]))
  · rw [max_eq_left h]
    exact log_radius_ratio hs hv0 ha hB (projected_gap hs hD hv hi hj hgap)

#print axioms projected_radius_cost

end GaussianPacking

import StrongLambertRoot
import StrongLambertWeights
import StrongLambertDegree

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

open Quantitative.Angle

theorem gap {t : ℝ} (ht : 0 < t) (j i : ℕ) (h : i ≠ j)
    (z : ℝ) (hz : z ∈ Set.Icc (odd t j) (even t j)) : node z ≠ pole t i := by
  rcases h.lt_or_gt with h|h
  · exact (node_anti (odd_pos ht i) ((odd_inc ht h).trans_le hz.1)).ne
  · exact (node_anti ((odd_pos ht j).trans_le hz.1)
      (hz.2.trans_lt ((even_odd ht j).trans_le ((odd_inc ht).monotone h)))).ne'

theorem choose_root {t : ℝ} (ht : 0 < t) {N j : ℕ} (hj : j < N) :
    ∃ z ∈ Set.Ioc (odd t j) (even t j),
      ∑ i ∈ range (N+1), weight t N i/(node z-pole t i) = 0 := by
  refine root_exists (j := j) (mem_range.mpr (by omega)) (weight_pos ht N j)
    (odd_pos ht j) (odd_even ht j) rfl (fun i hi => gap ht j i (mem_erase.mp hi).1) ?_
  rw [weight_transform]
  exact compressed_sign ht hj

theorem choose_all {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∃ z : ℕ → ℝ, ∀ j < N,
      (degree (odd t (j+1)) < z j ∧ z j < degree (odd t j)) ∧
      entropy (even t j) ≤ KL (z j) ∧
      ∑ i ∈ range (N+1), weight t N i/(z j*(1+z j)-pole t i) = 0 := by
  have he (j : ℕ) : ∃ s : ℝ, j < N → s ∈ Set.Ioc (odd t j) (even t j) ∧
      ∑ i ∈ range (N+1), weight t N i/(node s-pole t i) = 0 := by
    by_cases hj : j < N
    · obtain ⟨s,hs,hh⟩ := choose_root ht hj
      exact ⟨s,fun _ => ⟨hs,hh⟩⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose s hs using he
  refine ⟨fun j => degree (s j),fun j hj => ?_⟩
  obtain ⟨⟨hl,hu⟩,hr⟩ := hs j hj
  have hp := (odd_pos ht j).trans hl
  refine ⟨⟨degree_anti hp (hu.trans_lt (even_odd ht j)),degree_anti (odd_pos ht j) hl⟩,?_,?_⟩
  · rw [← entropy_degree (even_pos ht j)]
    apply KL_increasing.monotoneOn (degree_pos (even_pos ht j)) (degree_pos hp)
    rcases hu.eq_or_lt with h|h
    · rw [h]
    exact (degree_anti hp h).le
  rwa [node_degree hp]

end Quantitative.Lambert
#print axioms Quantitative.Lambert.choose_all

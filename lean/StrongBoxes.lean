import StrongTheta
import Mathlib.Analysis.Normed.Group.Tannery

/-! Pair frequencies in a finite union of copies of a cubic cell.
The overlap fraction for each fixed displacement tends to one. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace Quantitative.Boxes

abbrev Index (d : ℕ) := Fin d → ℤ

def box (d m : ℕ) : Finset (Index d) :=
  Fintype.piFinset (fun _ => Icc (-(m : ℤ)) m)

theorem card_box (d m : ℕ) : (box d m).card = (2*m+1)^d := by
  have he : (Icc (-(m : ℤ)) m).card = 2*m+1 := by rw [Int.card_Icc]; omega
  simp [box, Fintype.card_piFinset, he]

variable {d : ℕ}
def common (m : ℕ) (k : Index d) := (box d m).filter (fun n => n+k ∈ box d m)
def fraction (m : ℕ) (k : Index d) : ℝ := (common m k).card / ((box d m).card : ℝ)

theorem fraction_range (m : ℕ) (k : Index d) : 0 ≤ fraction m k ∧ fraction m k ≤ 1 := by
  unfold fraction
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast card_filter_le (box d m) (fun n => n+k ∈ box d m)

theorem inner_box {k : Index d} {C m : ℕ} (hm : C ≤ m)
    (hk : ∀ i, (k i).natAbs ≤ C) : box d (m-C) ⊆ common m k := by
  intro n hn
  have hd (i : Fin d) := mem_Icc.mp (Fintype.mem_piFinset.mp hn i)
  apply mem_filter.mpr
  constructor
  · refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have := hd i
    omega
  · refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    rw [Pi.add_apply]
    have := hd i
    have := hk i
    omega

theorem fraction_limit (k : Index d) : Tendsto (fun m => fraction m k) atTop (𝓝 1) := by
  let C := ∑ i, (k i).natAbs
  have hk (i : Fin d) : (k i).natAbs ≤ C :=
    single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ht : Tendsto (fun m : ℕ => 2 * (m : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ)) ?_ tendsto_natCast_atTop_atTop
    exact fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr : Tendsto (fun m : ℕ => (1 - 2 * (C : ℝ) / (2 * m + 1)) ^ d)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (ht.const_div_atTop (2 * (C : ℝ)))).pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr tendsto_const_nhds ?_
    (Eventually.of_forall fun m => (fraction_range m k).2)
  filter_upwards [eventually_ge_atTop C] with m hm
  have hc : ((box d (m-C)).card : ℝ) ≤ (common m k).card := by
    exact_mod_cast card_le_card (inner_box hm hk)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hc (by positivity :
    (0 : ℝ) ≤ (box d m).card))
  rw [card_box, card_box]
  push_cast [Nat.cast_sub hm]
  rw [← div_pow]
  congr 1
  field_simp
  ring

theorem average_limit {f : Index d → ℂ} (hf : Summable f) :
    Tendsto (fun m => ∑' k, (fraction m k : ℂ) * f k) atTop (𝓝 (∑' k, f k)) := by
  refine tendsto_tsum_of_dominated_convergence hf.norm (fun k => ?_) ?_
  · simpa using ((fraction_limit k).ofReal.mul_const (f k))
  · refine Eventually.of_forall fun m k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fraction_range m k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (fraction_range m k).2


theorem average_eq (m : ℕ) (f : Index d → ℂ) :
    (∑' k, (fraction m k : ℂ) * f k) =
      (∑ n ∈ box d m, ∑ l ∈ box d m, f (l-n)) / (box d m).card := by
  let B := box d m
  let g (n k : Index d) := if n+k ∈ B then f k else 0
  have hs (n : Index d) : HasSum (g n) (∑ l ∈ B, f (l-n)) := by
    have hh : HasSum (g n) (∑ k ∈ B.image (fun l => l-n), g n k) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
      have hn : n+k ∉ B := fun h => hk (mem_image.mpr ⟨n+k,h,by abel⟩)
      simp [g, hn]
    rw [sum_image (by intro i _ j _ he; exact sub_left_inj.mp he :
      Set.InjOn (fun l => l-n) ↑B)] at hh
    convert hh using 1
    refine sum_congr rfl fun l hl => ?_
    simp [g, show n+(l-n) = l by abel, hl]
  have h := (hasSum_sum (s := B) (f := g) (fun n _ => hs n)).div_const (B.card : ℂ)
  refine HasSum.tsum_eq (h.congr_fun ?_)
  intro k
  have he : ∑ n ∈ B, g n k = (common m k).card * f k := by
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [he, fraction, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  unfold B
  ring

#print axioms average_eq
#print axioms fraction_limit
#print axioms average_limit
end Quantitative.Boxes

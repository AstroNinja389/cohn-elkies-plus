import StrongCertificate

/-! A comparison of Fourier sums, using all frequencies jointly.
Each row of A is a nonnegative amount of spectral mass tested by one
dilation. B bounds the sum of the signed comparison transform. -/
noncomputable section
open Real MeasureTheory Filter
namespace Quantitative
namespace Transfer

variable {ι : Type*}

/-- Sum a pointwise lower bound with losses from other rows.
The summability of the mixed loss is proved from the row bound. -/
theorem sum_comparison {A : ℕ → ι → ℝ} {M t : ℝ} {c : ℕ → ℝ} {f g : ι → ℝ}
    (hA : ∀ i k, 0 ≤ A i k) (sA : ∀ i, Summable (A i))
    (hM : ∀ i, ∑' k, A i k ≤ M)
    (hc : ∀ i, 0 ≤ c i) (sc : Summable c) (tc : ∑' i, c i ≤ t)
    (sf : Summable f) (sg : Summable g)
    (h : ∀ k, f k ≤ g k + ∑' i, c i * A i k) :
    ∑' k, f k ≤ (∑' k, g k) + t * M := by
  have hM0 : 0 ≤ M := (tsum_nonneg (hA 0)).trans (hM 0)
  have terms (k : ι) : Summable (fun i => c i * A i k) := by
    refine (sc.mul_right M).of_nonneg_of_le (fun i => mul_nonneg (hc i) (hA i k)) ?_
    intro i
    exact mul_le_mul_of_nonneg_left (((sA i).le_tsum k (fun j _ => hA i j)).trans (hM i)) (hc i)
  apply le_of_tendsto_of_tendsto' sf.hasSum (sg.hasSum.add_const (t * M))
  intro s
  change (∑ k ∈ s, f k) ≤ (∑ k ∈ s, g k) + t * M
  refine (Finset.sum_le_sum (s := s) (fun k _ => h k)).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_right ?_ _
  have sub : HasSum (fun i => ∑ k ∈ s, c i * A i k)
      (∑ k ∈ s, ∑' i, c i * A i k) :=
    hasSum_sum (f := fun k i => c i * A i k) fun k _ => (terms k).hasSum
  rw [← sub.tsum_eq]
  refine (sub.summable.tsum_le_tsum (g := fun i => c i * M) ?_ (sc.mul_right M)).trans ?_
  · intro i
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (((sA i).sum_le_tsum s (fun k _ => hA i k)).trans
      (hM i)) (hc i)
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right tc hM0

/-- The constants are independent of the number of frequencies and scales.
The factor two comes from the row sum of the comparison matrix. -/
theorem compensate [DecidableEq ι] (k₀ : ι) {A F : ℕ → ι → ℝ} {T : ℕ → ℕ → ℝ}
    {B δ : ℝ} {g : ι → ℝ} {c : ℕ → ℝ}
    (hA : ∀ i k, 0 ≤ A i k) (sA : ∀ i, Summable (A i))
    (bounded : BddAbove (Set.range fun i => ∑' k, A i k))
    (hT : ∀ i j, 0 ≤ T i j) (sT : ∀ i, Summable (T i))
    (small : ∀ i, ∑' j, T i j ≤ 1 / 2)
    (sF : ∀ i, Summable (F i)) (up : ∀ i, ∑' k, F i k ≤ B)
    (test : ∀ i k, A i k ≤ F i k + ∑' j, T i j * A j k)
    (hc : ∀ i, 0 ≤ c i) (sc : Summable c) (tc : ∑' i, c i ≤ δ)
    (sg : Summable g) (point : ∀ k, k ≠ k₀ → -g k ≤ ∑' i, c i * A i k) :
    g k₀ - δ * (2 * B) ≤ ∑' k, g k := by
  let M := ⨆ i, ∑' k, A i k
  have maj (i : ℕ) : ∑' k, A i k ≤ M := le_ciSup bounded i
  have bound : M ≤ B + 1 / 2 * M := by
    apply ciSup_le
    intro i
    exact (sum_comparison hA sA maj (hT i) (sT i) (small i) (sA i) (sF i)
      (test i)).trans (add_le_add_left (up i) _)
  have maj' (i : ℕ) : ∑' k, A i k ≤ 2 * B := (maj i).trans (by linarith)
  have only := hasSum_ite_eq k₀ (g k₀)
  rw [sub_le_iff_le_add, ← only.tsum_eq]
  apply sum_comparison hA sA maj' hc sc tc only.summable sg
  intro k
  split
  · subst k
    exact le_add_of_nonneg_right (tsum_nonneg fun i => mul_nonneg (hc i) (hA i _))
  · linarith [point k (by assumption)]

end Transfer
#print axioms Transfer.sum_comparison
#print axioms Transfer.compensate
end Quantitative

import StrongAverage

/-! The constant component of a continuous zonal positive kernel.
A greedy sequence suffices for the sign of the mean. -/
noncomputable section
open MeasureTheory Submodule Finset Set
namespace Quantitative.Code

variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S]
  [OpensMeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {B : S → S → ℝ} {D r : ℝ}

theorem PSD.row [Nonempty S] (h : PSD B) (hc : ∀ x, Continuous (B x))
    (hs : ∀ x y, B x y = B y x) (hd : ∀ x, B x x ≤ D)
    (hr : ∀ x, ∫ y, B x y ∂μ = r) : 0 ≤ r := by
  have aux (n : ℕ) : ∃ x : Fin n → S, mass B x x ≤ n*D + n*(n-1)*r := by
    induction n with
    | zero => exact ⟨Fin.elim0, by simp [mass]⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      let f (z : S) := ∑ i, B (x i) z
      have hf : Continuous f := continuous_finsetSum _ fun i _ => hc (x i)
      obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
      have h₁ : f z ≤ n*r := by
        have h₂ := integral_mono (μ := μ) (integrable_const (f z)) (int_cont hf)
          (show (fun _ => f z) ≤ f from fun y => hz (mem_univ y))
        unfold f at h₂
        rw [integral_finsetSum _ (fun i _ => int_cont (hc (x i)))] at h₂
        simpa [f,hr] using h₂
      let y : Fin (n+1) → S := Fin.cons z x
      have h₂ : mass B y y = B z z + f z + (f z + mass B x x) := by
        have he : (∑ i, B z (x i)) = f z := sum_congr rfl fun _ _ => hs _ _
        simp only [mass, Fin.sum_univ_succ, y, Fin.cons_zero, Fin.cons_succ,
          sum_add_distrib, he]
        rfl
      refine ⟨y, ?_⟩
      rw [h₂, Nat.cast_succ]
      linarith [hd z]
  by_contra! hneg
  obtain ⟨n,hn⟩ := exists_nat_gt ((|D|+1)/(-r))
  have hr' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
  obtain ⟨x,hx⟩ := aux (n+1)
  have he := (h.mass_nonneg x).trans hx
  rw [Nat.cast_succ] at he
  have h₁ : D+n*r < 0 := by linarith [le_abs_self D]
  have h₂ := mul_neg_of_pos_of_neg (show (0:ℝ) < n+1 by positivity) h₁
  linarith

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : S → V}

theorem centered (hp : Continuous p) (hb : ∀ x y, B x y = inner ℝ (p x) (p y))
    (hm : ∀ x, ∫ y, B x y ∂μ = 1) :
    PSD (fun x y => B x y - 1) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let w := ∫ x, p x ∂μ
  have hw (x : S) : inner ℝ (p x) w = 1 := by
    unfold w
    rw [← integral_inner (int_cont hp), ← hm x]
    simp only [hb]
  have hw' (x : S) : inner ℝ w (p x) = 1 := (real_inner_comm _ _).trans (hw x)
  have hi : inner ℝ w w = 1 := by
    calc
      _ = ∫ x, inner ℝ w (p x) ∂μ := (integral_inner (int_cont hp) w).symm
      _ = 1 := by simp [hw']
  let q (x : S) := p x - w
  have he (x y : S) : B x y - 1 = inner ℝ (q x) (q y) := by
    simp only [q, hb, inner_sub_left, inner_sub_right, hw, hw', hi]
    ring
  intro I _ x a
  simp only [he, gram_sum, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

end Quantitative.Code
#print axioms Quantitative.Code.PSD.row
#print axioms Quantitative.Code.centered

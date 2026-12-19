import StrongIncidence

/-! Finite form of (3), including the cardinality estimate used in (8). -/
noncomputable section
open Finset
namespace Quantitative.Code

variable {S ι κ : Type} [Fintype ι] [Fintype κ]
variable {t H : S → S → ℝ} {a b γ δ D E P Q c L : ℝ} {x : ι → S} {y : κ → S}

def incidences (t : S → S → ℝ) (x : ι → S) (y : κ → S) (c : ℝ) : ℕ :=
  #{p : ι × κ | c ≤ |t (x p.1) (y p.2)|}

structure Common (t H : S → S → ℝ) (c L : ℝ) : Prop where
  positive : PSD H
  symm : ∀ u v, H u v = H v u
  nn : ∀ u v, 0 ≤ H u v
  lower : ∀ u v, c ≤ |t u v| → L ≤ H u v

theorem Common.count (h : Common t H c L) (x : ι → S) (y : κ → S) :
    incidences t x y c * L ≤ mass H x y := by
  let f (p : ι × κ) := H (x p.1) (y p.2)
  have he : mass H x y = ∑ p, f p := (Fintype.sum_prod_type f).symm
  rw [he, incidences, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun p _ => ?_
  split
  · exact h.lower _ _ ‹_›
  · exact h.nn _ _

theorem incidence (h : Common t H c L) (hL : 0 ≤ L)
    {J : Type} [Fintype J] (v : S → J → ℝ)
    (ht : ∀ u w, t u w = ∑ j, v u j * v w j)
    (hx : Separated t a x) (hy : Separated t b y)
    (hx' : Comparison t H a γ D P) (hy' : Comparison t H b δ E Q) :
    (incidences t x y c * L)^2 ≤
      (Fintype.card ι * cost a γ D P) * (Fintype.card κ * cost b δ E Q) := by
  have hp : PSD (fun u w => t u w * H u w) := by
    simp_rw [ht]
    exact h.positive.gram v
  have h₁ := hx'.control hx h.nn hp
  have h₂ := hy'.control hy h.nn hp
  exact (pow_le_pow_left₀ (by positivity) (h.count x y) 2).trans
    ((h.positive.cauchy h.symm x y).trans
      (mul_le_mul h₁ h₂ (h.positive.mass_nonneg y) ((h.positive.mass_nonneg x).trans h₁)))

theorem cost_nonneg (h : Comparison t H a γ D P) (hd : 0 ≤ D) : 0 ≤ cost a γ D P := by
  have := h.factor
  have := h.bound.gap
  have := h.positive
  have := sub_nonneg.mpr h.bound.small
  unfold cost rate
  positivity

theorem incidence_abs (h : Common t H c L) (hL : 0 ≤ L)
    {J : Type} [Fintype J] (v : S → J → ℝ)
    (ht : ∀ u w, t u w = ∑ j, v u j * v w j)
    (hx : Separated t a x) (hy : Separated t b y)
    (hx' : Comparison t H a γ D P) (hy' : Comparison t H b δ E Q)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hm : PSD (fun u w => hx'.B u w - 1)) (hn : PSD (fun u w => hy'.B u w - 1)) :
    (incidences t x y c * L)^2 ≤
      (rate a γ D * cost a γ D P) * (rate b δ E * cost b δ E Q) := by
  have ha := cost_nonneg hx' hD
  have hb := cost_nonneg hy' hE
  have h₁ := mul_le_mul_of_nonneg_right (hx'.bound.size hx hm hD) ha
  have h₂ := mul_le_mul_of_nonneg_right (hy'.bound.size hy hn hE) hb
  exact (incidence h hL v ht hx hy hx' hy').trans
    (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))

end Quantitative.Code
#print axioms Quantitative.Code.incidence
#print axioms Quantitative.Code.incidence_abs

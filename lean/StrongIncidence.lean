import StrongKernel

/-! The finite incidence argument of §2. We retain all prefactors and
allow the two lists to have different angular cutoffs. -/
noncomputable section
open Finset
namespace Quantitative.Code

variable {S ι κ : Type} [Fintype ι] [Fintype κ]
variable {t B H : S → S → ℝ} {s γ D P : ℝ} {x : ι → S}

/-- Separation within a list is the only packing hypothesis. -/
structure Separated (t : S → S → ℝ) (s : ℝ) (x : ι → S) : Prop where
  diag : ∀ i, t (x i) (x i) = 1
  off : ∀ i j, i ≠ j → t (x i) (x j) ≤ s

structure Bound (t B : S → S → ℝ) (s γ D : ℝ) : Prop where
  gap : 0 < γ
  small : s ≤ 1
  nn : ∀ u v, 0 ≤ B u v
  diag : ∀ u, B u u ≤ D
  shift : PSD (fun u v => (t u v - s - γ) * B u v)

def rate (s γ D : ℝ) := (1-s)*D/γ

theorem Bound.control (h : Bound t B s γ D) (hx : Separated t s x) :
    mass B x x ≤ Fintype.card ι * rate s γ D := by
  have hh := mass_diag (B := fun u v => (t u v - s - γ) * B u v) x B
    (-γ) ((1-s)*D) (by
      intro i j hij
      exact mul_le_mul_of_nonneg_right (by linarith [hx.off i j hij]) (h.nn _ _))
    (by
      intro i
      rw [hx.diag]
      linarith [mul_le_mul_of_nonneg_left (h.diag (x i)) (sub_nonneg.mpr h.small)])
  have hu := (h.shift.mass_nonneg x).trans hh
  unfold rate
  rw [← mul_div_assoc, le_div_iff₀ h.gap]
  linarith

theorem Bound.size (h : Bound t B s γ D) (hx : Separated t s x)
    (hmean : PSD (fun u v => B u v - 1)) (hD : 0 ≤ D) :
    (Fintype.card ι : ℝ) ≤ rate s γ D := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.small) hD) h.gap.le
  have hh := hmean.mass_nonneg x
  simp only [mass, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : (0:ℝ) < _)
  exact (sub_nonneg.mp hh).trans (h.control hx)

/-- The smoothed comparison kernel J is dominated by B in PSD order.
The common kernel H only needs a pointwise comparison on [-s,s]. -/
structure Comparison (t H : S → S → ℝ) (s γ D P : ℝ) where
  B : S → S → ℝ
  J : S → S → ℝ
  bound : Bound t B s γ D
  positive : 0 < s
  factor : 0 ≤ P
  nn : ∀ u v, 0 ≤ J u v
  order : PSD (fun u v => B u v - J u v)
  diag : ∀ u, H u u ≤ D
  compare : ∀ u v, |t u v| ≤ s → H u v ≤ P * J u v

def cost (s γ D P : ℝ) := 2*P*rate s γ D + (1+1/s)*D

theorem Comparison.control (h : Comparison t H s γ D P) (hx : Separated t s x)
    (hn : ∀ u v, 0 ≤ H u v) (hp : PSD (fun u v => t u v * H u v)) :
    mass H x x ≤ Fintype.card ι * cost s γ D P := by
  have hs := h.positive
  let K := fun u v => (1 + t u v / s) * H u v
  have h₀ : mass H x x ≤ mass K x x := by
    have hu := div_nonneg (hp.mass_nonneg x) hs.le
    unfold mass at *
    simp only [K, add_mul, one_mul, div_mul_eq_mul_div, sum_add_distrib]
    simp only [div_eq_mul_inv, ← sum_mul] at hu ⊢
    exact le_add_of_nonneg_right hu
  have h₁ : mass h.J x x ≤ Fintype.card ι * rate s γ D := by
    have hj := h.order.mass_nonneg x
    simp only [mass, sum_sub_distrib] at hj
    exact (sub_nonneg.mp hj).trans (h.bound.control hx)
  have hc : 0 ≤ 2*P := by have := h.factor; positivity
  have h₂ := mass_diag (B := K) x h.J (2*P) ((1+1/s)*D) (by
    intro i j hij
    dsimp [K]
    by_cases hneg : t (x i) (x j) < -s
    · have hq : t (x i) (x j) / s ≤ -1 := (div_le_iff₀ hs).mpr (by linarith)
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hn _ _))
        (mul_nonneg hc (h.nn _ _))
    · have ha := hx.off i j hij
      have hb := h.compare _ _ (abs_le.mpr ⟨le_of_not_gt hneg, ha⟩)
      have hq := (div_le_iff₀ hs).mpr (show t (x i) (x j) ≤ 1*s by simpa using ha)
      linarith [mul_le_mul_of_nonneg_right hq (hn (x i) (x j))])
    (by
      intro i
      dsimp [K]
      rw [hx.diag]
      exact le_add_of_nonneg_of_le (mul_nonneg hc (h.nn _ _))
        (mul_le_mul_of_nonneg_left (h.diag _) (by positivity)))
  refine h₀.trans (h₂.trans ?_)
  unfold cost
  linarith [mul_le_mul_of_nonneg_left h₁ hc]

end Quantitative.Code
#print axioms Quantitative.Code.Bound.control
#print axioms Quantitative.Code.Bound.size
#print axioms Quantitative.Code.Comparison.control

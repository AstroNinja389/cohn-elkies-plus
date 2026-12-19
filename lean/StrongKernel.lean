import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positive kernels on two finite lists, with no cross separation.
The underlying set S will be the unit sphere. -/
noncomputable section
open Finset
namespace Quantitative.Code

variable {S ι κ : Type} [Fintype ι] [Fintype κ]

def PSD (B : S → S → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → S) (a : I → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * B (x i) (x j)

def mass (B : S → S → ℝ) (x : ι → S) (y : κ → S) :=
  ∑ i, ∑ j, B (x i) (y j)

variable {B : S → S → ℝ}

theorem PSD.mass_nonneg (h : PSD B) (x : ι → S) : 0 ≤ mass B x x := by
  simpa only [one_mul, mass] using h ι x (fun _ => 1)

theorem PSD.cauchy (h : PSD B) (hs : ∀ u v, B u v = B v u)
    (x : ι → S) (y : κ → S) :
    mass B x y ^ 2 ≤ mass B x x * mass B y y := by
  have he : mass B y x = mass B x y := by
    unfold mass
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _
  have hp (t : ℝ) :
      0 ≤ mass B x x * (t*t) + 2 * mass B x y * t + mass B y y := by
    have hh := h (ι ⊕ κ) (Sum.elim x y) (Sum.elim (fun _ => t) (fun _ => 1))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
      mul_one, sum_add_distrib, ← mul_sum] at hh
    change 0 ≤ (t*t * mass B x x + t * mass B y x) +
      (t * mass B x y + mass B y y) at hh
    rw [he] at hh
    linarith
  have hh := discrim_le_zero hp
  unfold discrim at hh
  linarith

/-- Multiplication by a finite-dimensional Gram kernel preserves positivity. -/
theorem PSD.gram (h : PSD B) {J : Type} [Fintype J] (v : S → J → ℝ) :
    PSD (fun x y => (∑ k, v x k * v y k) * B x y) := by
  intro I _ x a
  simp only [sum_mul, mul_sum]
  conv_rhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  refine sum_nonneg fun k _ => le_trans (h I x (fun i => a i * v (x i) k)) (le_of_eq ?_)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem mass_diag (x : ι → S) (K : S → S → ℝ) (c d : ℝ)
    (h : ∀ i j, i ≠ j → B (x i) (x j) ≤ c * K (x i) (x j))
    (hd : ∀ i, B (x i) (x i) ≤ c * K (x i) (x i) + d) :
    mass B x x ≤ c * mass K x x + Fintype.card ι * d := by
  classical
  have ht (i j : ι) :
      B (x i) (x j) ≤ c * K (x i) (x j) + if i = j then d else 0 := by
    split
    · subst j; exact hd i
    · rw [add_zero]; exact h i j ‹_›
  have hu := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => ht i j))
  simpa [sum_add_distrib, ← mul_sum, mass] using hu

end Quantitative.Code
#print axioms Quantitative.Code.PSD.cauchy
#print axioms Quantitative.Code.PSD.gram
#print axioms Quantitative.Code.mass_diag

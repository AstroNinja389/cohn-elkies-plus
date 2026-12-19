import StrongGaussianMoments

/-! One-sided subdivision of the scaled squared radius r. On either
side of 1, use the endpoint closer to 1 as the comparison parameter.
This also gives the two unbounded-distance tail estimates. -/
noncomputable section
open Real
namespace Quantitative.FourPoint

structure Mesh where
  N : ℕ
  positive : 0 < N
  left : ℝ
  right : ℝ
  hl : 0 < left
  hr : 0 < right
  hl' : left < 1
  hr' : right ≤ 1

namespace Mesh
variable (M : Mesh)

abbrev Label := Bool × Fin (M.N+1)
def length (b : Bool) := if b then M.right else M.left
def offset (b : Bool) (i : ℕ) := M.length b * i / M.N
def node (j : M.Label) :=
  if j.1 then 1 + M.offset true j.2.val else 1 - M.offset false j.2.val

def Fits (r : ℝ) (j : M.Label) :=
  0 ≤ (r - M.node j) * (M.node j - 1) ∧
  (j.2.val < M.N → |r - M.node j| ≤ 1 / (M.N : ℝ))

theorem length_pos (b : Bool) : 0 < M.length b := by
  cases b
  · exact M.hl
  · exact M.hr

theorem length_le (b : Bool) : M.length b ≤ 1 := by
  cases b
  · exact M.hl'.le
  · exact M.hr'

theorem offset_nonneg (b : Bool) (j : ℕ) : 0 ≤ M.offset b j := by
  have := M.length_pos b
  unfold offset
  positivity

theorem offset_le (b : Bool) {j : ℕ} (hj : j ≤ M.N) : M.offset b j ≤ M.length b := by
  have hn : (0 : ℝ) < M.N := by exact_mod_cast M.positive
  exact (div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hj)
    (M.length_pos b).le)

theorem node_bounds (j : M.Label) : 1-M.left ≤ M.node j ∧ M.node j ≤ 1+M.right := by
  obtain ⟨b,i⟩ := j
  have h := M.offset_le b (Nat.le_of_lt_succ i.isLt)
  have h' := M.offset_nonneg b i
  cases b <;> simp only [length, node, Bool.false_eq_true, ite_false, ite_true] at * <;>
    constructor <;> linarith [M.hl, M.hr]

theorem node_pos (j : M.Label) : 0 < M.node j :=
  (sub_pos.mpr M.hl').trans_le (M.node_bounds j).1

theorem piece (b : Bool) {s : ℝ} (hs : 0 ≤ s) :
    ∃ i : Fin (M.N+1), M.offset b i ≤ s ∧
       (i.val < M.N → s - M.offset b i ≤ 1 / (M.N : ℝ)) := by
  have hn : (0 : ℝ) < M.N := by exact_mod_cast M.positive
  have hp := M.length_pos b
  let v := s * M.N / M.length b
  let k := ⌊v⌋₊
  let i := min k M.N
  refine ⟨⟨i, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_, ?_⟩
  · have hi : (i : ℝ) ≤ v := le_trans (Nat.cast_le.mpr (min_le_left _ _))
      (Nat.floor_le (by unfold v; positivity))
    rw [offset, div_le_iff₀ hn, mul_comm]
    exact (le_div_iff₀ hp).mp hi
  · intro hi
    have hh : i = k := by change i < M.N at hi; unfold i at *; omega
    have h : s * M.N < ((k : ℝ)+1) * M.length b := (div_lt_iff₀ hp).mp
      (Nat.lt_floor_add_one v)
    change s - M.offset b i ≤ _
    rw [hh, offset, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
    nlinarith [M.length_le b]

theorem exists_label (r : ℝ) : ∃ j, M.Fits r j := by
  rcases le_total r 1 with h | h
  · obtain ⟨i,hi,he⟩ := M.piece false (sub_nonneg.mpr h)
    refine ⟨(false,i), ?_⟩
    simp only [Fits, node, Bool.false_eq_true, ite_false]
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [M.offset_nonneg false i])
    · intro hj
      rw [abs_of_nonpos (by linarith : r - (1 - M.offset false i) ≤ 0)]
      linarith [he hj]
  · obtain ⟨i,hi,he⟩ := M.piece true (sub_nonneg.mpr h)
    refine ⟨(true,i), ?_⟩
    simp only [Fits, node, ite_true]
    constructor
    · exact mul_nonneg (by linarith) (by linarith [M.offset_nonneg true i])
    · intro hj
      rw [abs_of_nonneg (by linarith : 0 ≤ r - (1 + M.offset true i))]
      linarith [he hj]

def label (r : ℝ) := (M.exists_label r).choose
theorem fits (r : ℝ) : M.Fits r (M.label r) := (M.exists_label r).choose_spec

theorem tail (j : M.Label) (h : ¬ j.2.val < M.N) :
    M.node j = 1-M.left ∨ M.node j = 1+M.right := by
  have hn : (M.N : ℝ) ≠ 0 := by exact_mod_cast M.positive.ne'
  have he : j.2.val = M.N := by have := j.2.isLt; omega
  unfold node offset length
  rw [he, mul_div_cancel_right₀ _ hn, mul_div_cancel_right₀ _ hn]
  split <;> simp

#print axioms exists_label
#print axioms tail
end Mesh
end Quantitative.FourPoint

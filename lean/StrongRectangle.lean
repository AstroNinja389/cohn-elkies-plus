import StrongBarrierSides

/-! Maximum modulus comparison at finite dimension. The logarithm is
applied only to the explicit comparison function, so zeros of the
theta sum require no separate treatment. -/
noncomputable section
open Real Set
open scoped Complex
namespace Quantitative.Rectangle

theorem closure_box : closure box = box := by
  rw [box,Complex.closure_reProdIm,closure_Icc,closure_Icc]

theorem sides {z : ℂ} (hz : z ∈ frontier box) :
    z.im = -1/2 ∨ z.im = 0 ∨ z.re = 3.64 ∨ z.re = 6.25 := by
  have hn : z ∉ interior box := hz.2
  have hb : z ∈ box := closure_box ▸ frontier_subset_closure hz
  rw [box,Complex.interior_reProdIm,interior_Icc,interior_Icc,Complex.mem_reProdIm] at hn
  by_contra! h
  exact hn ⟨⟨lt_of_le_of_ne hb.1.1 h.2.2.1.symm,lt_of_le_of_ne hb.1.2 h.2.2.2⟩,
    ⟨lt_of_le_of_ne hb.2.1 h.1.symm,lt_of_le_of_ne hb.2.2 h.2.1⟩⟩

def A (s : ℝ) := line 2495 500 s
def B (s : ℝ) := line 607 104 s

structure EdgeBounds (f : ℂ → ℂ) (k ε : ℝ) : Prop where
  diff : DifferentiableOn ℂ f box
  coarse : ∀ z ∈ box, ‖f z‖ ≤ exp (k*(500000*(-z.im)^2/z.re^2+ε))
  deep : ∀ z ∈ box, z.im = -1/2 →
    ‖f z‖ ≤ exp (k*(-max (A z.re) (B z.re)+ε))

variable {f : ℂ → ℂ} {u v k ε : ℝ}

theorem EdgeBounds.front (h : EdgeBounds f k ε) (hk : 0 ≤ k)
    (hl : line u v 3.64 ≤ 675) (hr : line u v 6.25 ≤ 0)
    (ht : ∀ s, line u v s ≤ max (A s) (B s)) {z : ℂ} (hz : z ∈ frontier box) :
    ‖f z‖ ≤ exp (k*(exponent u v z.re (-z.im)+ε)) := by
  have hb : z ∈ box := closure_box ▸ frontier_subset_closure hz
  have hy : 0 ≤ -z.im := by linarith [hb.2.2]
  have hu : -z.im ≤ 1/2 := by linarith [hb.2.1]
  rcases sides hz with he | he
  · refine (h.deep z hb he).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hk))
    have hh := edges_nn hb.1 hy hu
    unfold exponent
    rw [he] at hh ⊢
    linarith only [hh,ht z.re]
  refine (h.coarse z hb).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add ?_ le_rfl) hk))
  rcases he with he | he | he
  · have hh := edges_nn hb.1 hy hu
    unfold exponent
    rw [he] at hh ⊢
    simpa using hh
  · rw [he]; exact edge_left hl hy hu
  · rw [he]; exact edge_right hr hy hu

theorem EdgeBounds.interior_bound (h : EdgeBounds f k ε) (hk : 0 ≤ k)
    (hl : line u v 3.64 ≤ 675) (hr : line u v 6.25 ≤ 0)
    (ht : ∀ s, line u v s ≤ max (A s) (B s)) {z : ℂ} (hz : z ∈ box) :
    ‖f z‖ ≤ exp (k*(exponent u v z.re (-z.im)+ε)) := by
  let g (w : ℂ) := f w * Complex.exp (-(k : ℂ) * modifier u v w)
  have he (w : ℂ) (hw : w ∈ box) :
      ‖g w‖ ≤ exp (k*ε) ↔ ‖f w‖ ≤ exp (k*(exponent u v w.re (-w.im)+ε)) := by
    unfold g
    rw [norm_mul,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
      modifier_re hw,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add]
    ring_nf
  have hd : DifferentiableOn ℂ g (closure box) := by
    rw [closure_box]
    intro w hw
    exact (h.diff w hw).mul (((differentiableAt_const _).mul
      (modifier_diff hw u v)).cexp.differentiableWithinAt)
  have hu : Bornology.IsBounded box := isCompact_Icc.isBounded.reProdIm isCompact_Icc.isBounded
  apply (he z hz).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hu hd.diffContOnCl
    (fun w hw => ?_) (subset_closure hz)
  exact (he w (closure_box ▸ frontier_subset_closure hw)).mpr (h.front hk hl hr ht hw)

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.EdgeBounds.interior_bound

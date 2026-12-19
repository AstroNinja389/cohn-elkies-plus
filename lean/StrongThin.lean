import StrongSmallBall
import StrongMixedLimit

/-! Projection lists with small errors in all Gram entries. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Quantitative.Angle
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {x y b A r δ : ℝ}

def Allow (x A δ : ℝ) : Prop :=
  δ < x ∧ x+δ-(1-δ)/2 < A*(x-δ)

theorem allow_eventually (hx : 1/2 < x) (hA : cutoffAt x < A) :
    ∀ᶠ δ in 𝓝 (0:ℝ), Allow x A δ := by
  have hp : 0 < x := by linarith
  have h₀ : x-1/2 < A*x := by
    have hh := mul_lt_mul_of_pos_right hA hp
    unfold cutoffAt at hh
    field_simp at hh
    linarith
  have hc : Continuous (fun t : ℝ => A*(x-t)-(x+t-(1-t)/2)) := by fun_prop
  have hh := (hc.tendsto 0).eventually
    (lt_mem_nhds (show 0 < A*(x-0)-(x+0-(1-0)/2) by linarith))
  filter_upwards [hh, gt_mem_nhds hp] with δ hd hd'
  exact ⟨hd',sub_pos.mp hd⟩

theorem cosine_eventually (hx : 1/2 < x) (hy : 1/2 < y)
    (hr : r = 0 ∨ r < cosine x y b) :
    ∀ᶠ δ in 𝓝 (0:ℝ), r = 0 ∨ r*√((x+δ)*(y+δ)) ≤ |b|-δ := by
  rcases hr with h | h
  · exact Eventually.of_forall fun _ => Or.inl h
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have h₀ := (lt_div_iff₀ (show 0 < √(x*y) by positivity)).mp h
  have hc : Continuous (fun t : ℝ => r*√((x+t)*(y+t))+t) := by fun_prop
  have hh := (hc.tendsto 0).eventually
    (gt_mem_nhds (show r*√((x+0)*(y+0))+0 < |b| by simpa using h₀))
  filter_upwards [hh] with δ hd
  exact Or.inr (le_sub_iff_add_le.mpr (le_of_lt hd))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

structure Thin (v : ι → V) (x δ : ℝ) : Prop where
  norms : ∀ i, |‖v i‖^2-x| ≤ δ
  sep : ∀ i j, i ≠ j → 1-δ ≤ ‖v i-v j‖^2

omit [InnerProductSpace ℝ V] in
theorem Thin.pos {v : ι → V} (h : Thin v x δ) (hx : δ < x) (i : ι) :
    0 < ‖v i‖ := by nlinarith [(abs_le.mp (h.norms i)).1,norm_nonneg (v i)]

theorem Thin.directions {v : ι → V} (h : Thin v x δ) (ha : Allow x A δ)
    (hA : 0 < A) :
    Separated dot A (fun i => direction _ (h.pos ha.1 i)) := by
  refine ⟨fun _ => direction_diag _, ?_⟩
  intro i j hij
  rw [direction_dot, div_le_iff₀ (mul_pos (h.pos ha.1 i) (h.pos ha.1 j))]
  obtain ⟨hi,hi'⟩ := abs_le.mp (h.norms i)
  obtain ⟨hj,hj'⟩ := abs_le.mp (h.norms j)
  have hh := h.sep _ _ hij
  rw [norm_sub_sq_real] at hh
  have hl : x-δ ≤ ‖v i‖*‖v j‖ := by
    rcases le_total ‖v i‖ ‖v j‖ with h₁ | h₁
    · nlinarith [norm_nonneg (v i)]
    · nlinarith [norm_nonneg (v j)]
  linarith only [mul_le_mul_of_nonneg_left hl hA.le, ha.2, hi', hj', hh]

theorem cross_cosine {v w : V} (hv : 0 < ‖v‖) (hw : 0 < ‖w‖)
    (hp : ‖v‖^2 ≤ x+δ) (hq : ‖w‖^2 ≤ y+δ)
    (hb : |⟪v,w⟫-b| ≤ δ) (hr : 0 ≤ r)
    (ht : r = 0 ∨ r*√((x+δ)*(y+δ)) ≤ |b|-δ) :
    r ≤ |dot (direction v hv) (direction w hw)| := by
  rcases ht with h | h
  · rw [h]; exact abs_nonneg _
  rw [direction_dot, abs_div, abs_of_pos (mul_pos hv hw), le_div_iff₀ (mul_pos hv hw)]
  have he : ‖v‖*‖w‖ ≤ √((x+δ)*(y+δ)) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow]
    exact mul_le_mul hp hq (sq_nonneg _) ((sq_nonneg _).trans hp)
  linarith only [h, mul_le_mul_of_nonneg_left he hr,
    abs_sub_abs_le_abs_sub b ⟪v,w⟫, abs_sub_comm b ⟪v,w⟫,hb]

end Quantitative.Code
#print axioms Quantitative.Code.allow_eventually
#print axioms Quantitative.Code.cosine_eventually
#print axioms Quantitative.Code.Thin.directions
#print axioms Quantitative.Code.cross_cosine

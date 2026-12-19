import StrongOneList
import StrongThin
import StrongTangent

/-! Pair counts in a single translated thin annulus. -/
noncomputable section
open Real MeasureTheory Filter Topology Quantitative.Angle
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {m : ℕ} {ι : Type} {x δ t A T : ℝ}

def closePairs {V : Type} [NormedAddCommGroup V] [Fintype ι] (v : ι → V) (t : ℝ) :=
  Finset.univ.filter (fun b : ι × ι => ‖v b.1 - v b.2‖^2 ≤ t)

def pairLatitude (x δ t : ℝ) := 1-(t+2*δ)/(2*x)

theorem pairLatitude_bounds (hx : 0 < x) (ht : 1 ≤ t) (hd : 0 < δ)
    (hu : t+2*δ ≤ 2*x) :
    0 ≤ pairLatitude x δ t ∧ pairLatitude x δ t ≤ cutoffAt x ∧
    log (1-pairLatitude x δ t ^ 2) ≤ log t - log x + 2*δ := by
  let c := pairLatitude x δ t
  have ht₀ : 0 < t := by linarith
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu)
  have hc' : c ≤ cutoffAt x := by
    unfold c pairLatitude cutoffAt
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) _
  have ha : cutoffAt x < 1 := sub_lt_self _ (by positivity)
  have hb : 0 < 1-c^2 := by nlinarith
  have hs : 1-c^2 ≤ (t+2*δ)/x := by
    have he : 2*(1-c) = (t+2*δ)/x := by unfold c pairLatitude; ring
    nlinarith [sq_nonneg (1-c)]
  refine ⟨hc,hc',(log_le_log hb hs).trans ?_⟩
  have hl := log_minor ht₀ (show 0 < t+2*δ by positivity)
  have h₀ : (t+2*δ)/t ≤ 1+2*δ := by rw [div_le_iff₀ ht₀]; nlinarith
  rw [log_div (by positivity) hx.ne']
  linarith

theorem annular_count [Fintype ι] (v : ι → Space m)
    (ha : Allow x A δ) (hx : 1/2 < x) (hd : 0 < δ)
    (hA : cutoffAt x < A) (hv : Thin v x δ) (hn : ∀ i, ‖v i‖^2 ≤ x)
    (h : ListBound m A (cutoffAt x) T) (ht : 1 ≤ t) (hu : t+2*δ ≤ 2*x) :
    ((closePairs v t).card : ℝ) ≤
      Fintype.card ι * exp (dim m * (T + (log t-log x)/2+δ)) := by
  have hx₀ : 0 < x := by linarith
  have h₀ : 0 < cutoffAt x :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  let y := fun i => direction _ (hv.pos ha.1 i)
  let c := pairLatitude x δ t
  obtain ⟨hc,hc',hl⟩ := pairLatitude_bounds hx₀ ht hd hu
  have hb : (closePairs v t).card ≤ incidences dot y y c := by
    apply Finset.card_le_card
    intro b hb
    obtain ⟨i,j⟩ := b
    have he : ‖v i-v j‖^2 ≤ t := (Finset.mem_filter.mp hb).2
    rw [norm_sub_sq_real] at he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change c ≤ |dot (y i) (y j)|
    refine le_trans ?_ (le_abs_self _)
    unfold y
    rw [direction_dot,le_div_iff₀ (mul_pos (hv.pos ha.1 i) (hv.pos ha.1 j))]
    have h₁ : ‖v i‖*‖v j‖ ≤ x := by nlinarith [hn i,hn j,sq_nonneg (‖v i‖-‖v j‖)]
    have h₂ : c*x = x - (t+2*δ)/2 := by unfold c pairLatitude; field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ hc,he,h₂,
      (abs_le.mp (hv.norms i)).1,(abs_le.mp (hv.norms j)).1]
  refine (Nat.cast_le.mpr hb).trans ((h y (hv.directions ha (h₀.trans hA)) c hc hc').trans ?_)
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hl]) (dim_pos _).le))
    (Nat.cast_nonneg _)

end Quantitative.Code
#print axioms Quantitative.Code.pairLatitude_bounds
#print axioms Quantitative.Code.annular_count

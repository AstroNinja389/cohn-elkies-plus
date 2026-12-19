import StrongStationary
import StrongOptimization

/-! The second counting argument of §3, from the mixed incidence
estimate and the three inequalities on the spherical code remainder.
The proof of those inputs and the reduction in Appendix A are separate. -/
noncomputable section
open Real Quantitative.FourPoint
namespace Quantitative.Angle

def L (x : ℝ) := (log (2 * exp 1 / π) + log x)/2
def A (Y Z : ℝ) := 4*Y*Z/(Y+Z)
def cosine (x y b : ℝ) := |b|/√(x*y)

variable {Y Z r w : ℝ}

theorem deficit_eq (hY : 0 < Y) (hZ : 0 < Z) (hr : 0 < r) (hw : 0 < w)
    {B : ℝ} (hb : 0 < B) (H M : ℝ) :
    deficit Y Z B H r w M = model w r Y Z + M*H - L (A Y Z) - L B := by
  have hx := add_pos hY hZ
  have h1 : 0 < 1+r := by positivity
  unfold deficit entropy ratio model omegaAt L A
  dsimp only
  rw [show (4:ℝ) = 2*2 by norm_num]
  simp (disch := positivity) only [log_div, log_mul]
  field_simp
  ring

theorem log_det {x y b B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hY : 0 < Y) (hZ : 0 < Z) (hb : 0 < B) (he : x*y-b^2 = A Y Z * B) :
    L x + L y + log (1-cosine x y b ^ 2)/2 = L (A Y Z) + L B := by
  have hp := mul_pos hx hy
  have ha : 0 < A Y Z := by unfold A; positivity
  have hi : 1 - cosine x y b ^ 2 = A Y Z * B / (x*y) := by
    rw [← he, sub_div, div_self hp.ne', cosine, div_pow, sq_abs, sq_sqrt hp.le]
  unfold L
  rw [hi, log_div (by positivity) hp.ne', log_mul ha.ne' hb.ne', log_mul hx.ne' hy.ne']
  ring

/-- In the range selected by (9), (8) yields the full 4.40 constant.
Here g is a function of squared radius. -/
theorem mixed_count {g : ℝ → ℝ} (hg : Remainder g)
    (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (C D H M T : ℝ) (hc : Z-H/2 ≤ C) (hcd : 0 ≤ C*D) (hH : 0 ≤ H)
    (hM : 1/(2*w) ≤ M) (hB : 0 < residual Y Z C D)
    (hcost : deficit Y Z (residual Y Z C D) H r w M < 0.021)
    (hcount :
      let x := diagonal (Y+Z) C D
      let y := diagonal (Y+Z) C (-D)
      let q := cosine x y (mixed Y Z C D)
      1/2 < x → 1/2 < y → q ≤ min (1-1/(2*x)) (1-1/(2*y)) →
        T ≤ L x + g x + (L y + g y) + log (1-q^2)/2) :
    T - M*H ≤ model w r Y Z + 4.4 * exp (-8*reference r w) := by
  let x := diagonal (Y+Z) C D
  let y := diagonal (Y+Z) C (-D)
  let b := mixed Y Z C D
  let a := reference r w
  have hw' : 0 < w := by linarith
  have hrp : 0 < r := by linarith
  obtain ⟨hT,hs,hs'⟩ := reference_bounds hw hr hr'
  have ht : 0 < a := lt_of_lt_of_le (by norm_num) hT
  obtain ⟨h₁,h₂,h₃⟩ := incidence_condition hY hZ hr hr' hw C D H M hc hcd hH hM hB hcost
  have h₄ := hcount h₁ (h₁.trans_le h₂) h₃.le
  have hx : 0 < x := lt_trans (by norm_num) h₁
  have hy : 0 < y := hx.trans_le h₂
  have hd : x*y-b^2 = A Y Z * residual Y Z C D := by
    rw [show x*y-b^2 = _ from det_eq hY hZ C D, A]
    ring
  have hdet : (b/a)^2 < x/a * (y/a) := by
    apply sub_pos.mp
    rw [div_mul_div_comm, ← sq, div_pow, ← sub_div, hd, A]
    positivity
  have hb := (one_diagonal hs hs' (div_pos hx ht) hdet).trans
    (projected_loss hY hZ hrp hw' C D H M hc hH hM hB)
  have he := finish hg hT hx h₂ hcost hb
  have hd' := log_det hx hy hY hZ hB hd
  rw [deficit_eq hY hZ hrp hw' hB] at he
  change T ≤ L x + g x + (L y + g y) + log (1 - cosine x y b ^ 2)/2 at h₄
  linarith only [he, hd', h₄]

#print axioms deficit_eq
#print axioms log_det
#print axioms mixed_count
end Quantitative.Angle

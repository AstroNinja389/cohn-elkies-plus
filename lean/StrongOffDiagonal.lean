import StrongCounting

/-! Bound for the off-diagonal theta sum along the contour.
All constants, the diagonal, and the finite partition factor are explicit. -/
noncomputable section
open Real
namespace Quantitative.FourPoint

def shiftCost (H : ℝ) (z : ℂ) := H - log z.re + log (‖z‖/z.re)

theorem shift_identity (H : ℝ) (d : ℕ) {z : ℂ} (ha : 0 < z.re) :
    exp ((d / 2 : ℝ)*H) = exp ((d / 2 : ℝ)*shiftCost H z) *
      (z.re^2 / ‖z‖) ^ (d / 2 : ℝ) := by
  have hn : z ≠ 0 := by intro h; rw [h] at ha; simp at ha
  have hp := norm_pos_iff.mpr hn
  unfold shiftCost
  rw [Real.rpow_def_of_pos (by positivity), ← exp_add, log_div hp.ne' ha.ne',
    log_div (by positivity) hp.ne', log_pow]
  congr 1
  push_cast
  ring

theorem off_diagonal (M : Mesh) (p : Cell) {z : ℂ} {r t δ c S : ℝ}
    (H : ℝ) (ha : 0 < z.re) (hr : 0 < r) (hu : 0 < alphaAt z.re r) (ht : 0 < t)
    (hne : p.sites.Nonempty)
    (counts : Quadruples M (Space p.dim) p.dim z.re r
        (GaussianCS.width (alphaAt z.re r) t) δ)
    (hl : -rate (1-M.left) ≤ c) (hh : -rate (1+M.right) ≤ c)
    (hg : log (GaussianCS.width (alphaAt z.re r) t / t) / 4 +
      (valueAt z.re r + δ + 5/(2*M.N)) / 2 ≤ c)
    (hS : 1 ≤ S)
    (hθ : ∀ y, 1-M.left ≤ y → y ≤ 1+M.right →
      (z.re/y) ^ (p.dim / 2 : ℝ) * (p.gaussianSum (↑(z.re/y))).re ≤ S) :
    exp ((p.dim / 2 : ℝ) * H) * ‖p.gaussianSum (z - Complex.I*t) - 1‖ ≤
      2 * (2 * ((M.N:ℝ)+1))^2 * S *
        exp ((p.dim / 2 : ℝ) * (shiftCost H z + c)) + exp ((p.dim / 2 : ℝ) * H) := by
  have ht' := theta_estimate M p ha hu ht hne
    (count_to_geometry ha hr p.positive counts) hl hh hg hS hθ
  have h := norm_sub_le (p.gaussianSum (z - Complex.I*t)) 1
  rw [norm_one] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [mul_add, mul_one]
  refine add_le_add_left ?_ _
  rw [shift_identity H p.dim ha, mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht' (exp_pos _).le).trans_eq ?_
  rw [mul_add (p.dim / 2 : ℝ), exp_add]
  ring

#print axioms shift_identity
#print axioms off_diagonal
end Quantitative.FourPoint

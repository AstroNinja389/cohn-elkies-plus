import StrongMesh

/-! Exact Gaussian comparison on each member of the subdivision.
Here r = 4π a ‖s-x‖²/d, and y is the comparison node. -/
noncomputable section
open Real
namespace Quantitative.FourPoint

def rate (y : ℝ) := y - 1 - log y

def disc (d : ℕ) (a y : ℝ) :=
  exp (-(d / 2 : ℝ) * rate y) / scale d a

theorem scale_pos (d : ℕ) {a : ℝ} (ha : 0 < a) : 0 < scale d a := by
  unfold scale; positivity

theorem disc_le (d : ℕ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    disc d a y ≤ 1 / scale d a := by
  apply div_le_div_of_nonneg_right _ (scale_pos d ha).le
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hy)))

theorem disc_scale (d : ℕ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    disc d a y * scale d (a/y) = exp (-(d/2 : ℝ) * (y-1)) := by
  unfold disc scale rate
  rw [← mul_div_assoc 2 a y, Real.div_rpow (by positivity) hy.le,
    Real.rpow_def_of_pos hy, show -(d/2 : ℝ) * (y - 1 - log y) =
      -(d/2 : ℝ) * (y-1) + log y * (d/2 : ℝ) by ring, Real.exp_add]
  field_simp

variable {V : Type*} [NormedAddCommGroup V]

def scaledSq (d : ℕ) (a : ℝ) (x s : V) :=
  4 * π * a * ‖s-x‖ ^ 2 / d

theorem weight_eq {d : ℕ} (hd : 0 < d) (a : ℝ) (x s : V) :
    weight a x s = exp (-(d/2 : ℝ) * scaledSq d a x s) := by
  unfold weight scaledSq
  congr 1
  field_simp
  ring

theorem weight_compare {d : ℕ} (hd : 0 < d) {a y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (x s : V) (h : 0 ≤ (scaledSq d a x s - y) * (y - 1)) :
    weight a x s ≤ disc d a y * (scale d (a/y) * weight (a/y) x s) := by
  rw [← mul_assoc, disc_scale d ha hy, weight_eq hd, weight_eq hd, ← exp_add,
    Real.exp_le_exp]
  have hi : scaledSq d (a/y) x s = scaledSq d a x s / y := by
    unfold scaledSq; ring
  rw [hi, ← mul_add]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  rw [← le_sub_iff_add_le', div_le_iff₀ hy]
  nlinarith

namespace Mesh

def lo (M : Mesh) (d : ℕ) (j : M.Label) := exp (-(d/2 : ℝ) * (M.node j + 1/M.N))
def hi (M : Mesh) (d : ℕ) (j : M.Label) := exp (-(d/2 : ℝ) * (M.node j - 1/M.N))

theorem weight_interval (M : Mesh) {d : ℕ} (hd : 0 < d) {a : ℝ} {x s : V}
    {j : M.Label} (h : M.Fits (scaledSq d a x s) j) (hj : j.2.val < M.N) :
    M.lo d j ≤ weight a x s ∧ weight a x s ≤ M.hi d j := by
  obtain ⟨hl,hu⟩ := abs_le.mp (h.2 hj)
  rw [weight_eq hd]
  exact ⟨exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (by positivity))),
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (by positivity)))⟩

end Mesh
#print axioms weight_compare
#print axioms disc_le
#print axioms Mesh.weight_interval
end Quantitative.FourPoint

import StrongZonalTent

noncomputable section
open Real Finset
namespace Quantitative.Zonal
variable {n : ℕ}

def blend (m : ℕ) (r : ℝ) (F : ℕ → ℝ) :=
  ∑ j ∈ range (m+1), coeff m r j*F j

theorem blend_mono {m : ℕ} {r : ℝ} (hr : 0 < r) {F G : ℕ → ℝ} (h : ∀ j, F j ≤ G j) :
    blend m r F ≤ blend m r G :=
  sum_le_sum (fun _ hj => mul_le_mul_of_nonneg_left (h _) (coeff_nn hr hj))

theorem blend_scale (m : ℕ) (r a : ℝ) (F : ℕ → ℝ) :
    blend m r (fun j => a*F j) = a*blend m r F := by
  simp only [blend,mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem blend_lower {r : ℝ} (hr : 0 < r) (m : ℕ) {F : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i) :
    F 0 ≤ blend m r F := by
  have hh : 1 ≤ coeff m r 0 := by
    rw [coeff,pow_zero,div_one]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m)).trans (arch_min (Nat.zero_le m))
  exact (le_mul_of_one_le_left (hF 0) hh).trans (single_le_sum
    (f := fun j => coeff m r j*F j) (fun j hj => mul_nonneg (coeff_nn hr hj) (hF _))
    (mem_range.mpr (Nat.succ_pos _)))

theorem blend_shift {r : ℝ} (hr : 0 < r) (m : ℕ) {F : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i) :
    factor m*r*blend m r (fun j => F (j+1)) ≤
      blend m r (fun j => F (j+2)+r^2*F j) := by
  have hh := mul_le_mul_of_nonneg_left
    (arch_sum m (f := fun i => F i/r^i) (fun i => div_nonneg (hF _) (by positivity)))
    (sq_nonneg r)
  refine le_trans ?_ (hh.trans ?_)
  · apply le_of_eq
    simp only [blend,coeff,mul_sum,pow_succ]
    apply sum_congr rfl
    intro i _
    field_simp
  · apply le_of_eq
    simp only [blend,coeff,mul_sum,pow_succ]
    apply sum_congr rfl
    intro i _
    field_simp

end Quantitative.Zonal
#print axioms Quantitative.Zonal.blend_shift

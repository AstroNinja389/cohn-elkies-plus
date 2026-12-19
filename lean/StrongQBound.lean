import StrongExteriorMaximum
import StrongExteriorBranch

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

theorem inverted_size {v : ℂ} (hv : R ≤ ‖v‖) : ‖(R:ℂ)/v‖ ≤ 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R_pos,div_le_iff₀ (R_pos.trans_le hv),
    one_mul]
  exact hv

theorem Exterior.zeta_invert {v : ℂ} (hv : R ≤ ‖v‖) (hy : v.im < 0) : ζ (R/v) = zeta v := by
  have hn := norm_pos_iff.mp (R_pos.trans_le hv)
  have he : v ≠ R := by rintro rfl; simp at hy
  have hh : (R:ℂ)/v ≠ 1 := fun h => he ((div_eq_one_iff_eq hn).mp h).symm
  rw [ζ,d,ite_eq_right hh,inverted_W hy,div_div_eq_mul_div,zeta,ite_eq_right he]

theorem Exterior.E_invert {v : ℂ} (hv : R ≤ ‖v‖) (hy : v.im < 0) : E (R/v) = v * Hc v := by
  have hn := norm_pos_iff.mp (R_pos.trans_le hv)
  rw [E_eq (inverted_size hv) (div_ne_zero R_ne hn),zeta_invert hv hy,
    div_div_cancel₀ R_ne]
  rfl

theorem Hc_weight {v : ℂ} (h : v.im < 0 ∨ ‖v‖ ≤ R) : ‖v‖*‖Hc v‖ ≤ 7.5 := by
  by_cases hv : ‖v‖ ≤ R
  · exact (mul_le_mul hv (Hc_disk hv) (norm_nonneg _) R_pos.le).trans (by norm_num [R])
  have he := (lt_of_not_ge hv).le
  rw [← norm_mul,← Exterior.E_invert he (h.resolve_right hv)]
  exact Exterior.E_bound (inverted_size he)

theorem Hc_bound {v : ℂ} (h : v.im < 0 ∨ ‖v‖ ≤ R) : ‖Hc v‖ ≤ 5.21 := by
  by_cases hv : ‖v‖ ≤ R
  · exact (Hc_disk hv).trans (by norm_num)
  have hh := (mul_le_mul_of_nonneg_right (lt_of_not_ge hv).le (norm_nonneg _)).trans (Hc_weight h)
  unfold R at hh
  linarith

theorem Q_error {v : ℂ} (h : v.im < 0 ∨ ‖v‖ ≤ R) : ‖Q v-Hc v‖ ≤ 0.0046 := by
  have he : Q v-Hc v = -(3*I*q*scale)*(v*Hc v) := by
    unfold Q correction Hc
    ring
  rw [he,norm_mul,norm_neg,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg q_bounds.1,
    abs_of_pos scale_pos,show ‖(3:ℂ)‖ = 3 by norm_num]
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left q_bounds.2
    (by norm_num : (0:ℝ) ≤ 3*1)) scale_bounds.2 scale_pos.le (by norm_num)
  exact (mul_le_mul hu (Hc_weight h) (by positivity) (by norm_num)).trans (by norm_num)

theorem Q_bound {v : ℂ} (h : v.im < 0 ∨ ‖v‖ ≤ R) : ‖Q v‖ ≤ 5.3 := by
  exact (norm_le_norm_sub_add (Q v) (Hc v)).trans
    ((add_le_add (Q_error h) (Hc_bound h)).trans (by norm_num))

end Quantitative.Central
#print axioms Quantitative.Central.Hc_weight
#print axioms Quantitative.Central.Q_error
#print axioms Quantitative.Central.Q_bound

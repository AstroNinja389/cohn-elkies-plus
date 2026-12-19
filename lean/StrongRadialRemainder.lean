import StrongArcSlope

/-! A one-sided Taylor remainder from the fourth-order derivative error. -/
noncomputable section
open Real Set
namespace Quantitative.Central

theorem radial_remainder {g : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ ≤ 0.005)
    (hd : ∀ z, ‖z‖ ≤ 0.005 → DifferentiableAt ℂ g z ∧ ‖deriv g z‖ ≤ 0.1*‖z‖^4) :
    (g w).re - (g 0).re ≤ 0.020*‖w‖^5 := by
  let f (z : ℂ) := g (z*w)
  let h (t : ℝ) := (f t).re - 0.020*‖w‖^5*t^5
  let h' (t : ℝ) := (deriv g (t*w)*w).re - 0.1*‖w‖^5*t^4
  have hn (t : ℝ) (ht : t ∈ Icc 0 1) : ‖(t:ℂ)*w‖ ≤ 0.005 := by
    rw [norm_mul,Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt h (h' t) t := by
    have hc : HasDerivAt f (deriv g (t*w)*w) (t:ℂ) := by
      have hb : HasDerivAt (fun z : ℂ => z*w) w (t:ℂ) := by
        simpa using (hasDerivAt_id' (t:ℂ)).mul_const w
      exact (hd _ (hn _ ht)).1.hasDerivAt.comp (t:ℂ) hb
    have he := hc.real_of_complex.sub ((hasDerivAt_pow 5 t).const_mul (0.020*‖w‖^5))
    convert he using 1
    unfold h'
    norm_num
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one
    (fun s hs => (hh s hs).continuousAt.continuousWithinAt)
    (fun s hs => hh s (Ioo_subset_Icc_self hs))
  have hl : h' t ≤ 0 := by
    have hu := hd _ (hn t (Ioo_subset_Icc_self ht))
    unfold h'
    apply sub_nonpos.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)).trans_eq ?_
    rw [norm_mul,Complex.norm_of_nonneg ht.1.le]
    ring
  rw [he] at hl
  simp [h,f] at hl
  linarith

end Quantitative.Central
#print axioms Quantitative.Central.radial_remainder

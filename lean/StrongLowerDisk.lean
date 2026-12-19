import StrongLocalLog

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem dual_at_two (w : ℂ) : dual w = -(w-axis 2) := by
  simp [dual,axis]; ring

theorem dual_size (w : ℂ) : ‖dual w‖ = ‖w-axis 2‖ := by rw [dual_at_two,norm_neg]

theorem lower_diff {w : ℂ} (hw : dual w ∈ strip) :
    HasDerivAt fullH (I*dual w/2*(deriv Z (dual w)/Z (dual w))) w ∧
    HasDerivAt fullZ (deriv Z (dual w)/Z (dual w)^2) w := by
  have he := (dual_deriv w).continuousAt.eventually (strip_domain.isOpen.eventually_mem hw)
  have hh := (G_deriv hw).comp w (dual_deriv w)
  have hz := ((Z_diff hw).hasDerivAt.inv (Z_ne hw)).comp w (dual_deriv w)
  have ht := hh.congr_of_eventuallyEq (f₁ := fullH) (he.mono fun _ hx => (lower_eq hx).2)
  have hu := hz.congr_of_eventuallyEq (f₁ := fullZ) (he.mono fun _ hx => (lower_eq hx).1)
  constructor
  · convert ht using 1
    unfold h; ring
  convert hu using 1
  ring

theorem lower_near {w : ℂ} (hw : ‖w-axis 2‖ ≤ 0.001) : dual w ∈ strip := by
  change |(dual w).im| < 2
  exact (Complex.abs_im_le_norm _).trans_lt (by rw [dual_size]; linarith)

theorem lower_bounds {w : ℂ} (hw : ‖w-axis 2‖ ≤ 0.001) :
    ‖deriv fullH w+(w-axis 2)/4‖ ≤ 5e-7 ∧ ‖deriv fullZ w‖ ≤ 1 := by
  obtain ⟨hh,hz⟩ := lower_diff (lower_near hw)
  have ht : ‖dual w‖ ≤ 0.001 := by rwa [dual_size]
  constructor
  · have he : deriv fullH w + (w-axis 2)/4 =
        I*dual w/2*(deriv Z (dual w)/Z (dual w)+I/2) := by
      rw [hh.deriv,dual_at_two]
      linear_combination ((w-axis 2)/4)*Complex.I_sq
    rw [he,norm_mul,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_ofNat]
    exact (mul_le_mul (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2))
      (log_small ht) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [hz.deriv,norm_div,norm_pow,div_le_iff₀ (pow_pos (lt_of_lt_of_le (by norm_num)
    (Z_large ht)) 2)]
  linarith only [Z_deriv_bound (ht.trans (by norm_num)),
    pow_le_pow_left₀ (by norm_num) (Z_large ht) 2]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.lower_bounds

import StrongGlobalDrop

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem perturbation (P : ℂ → ℂ) (c y s : ℝ) :
    (horizontal (fullH+P) c y s).re-(horizontal (fullH+P) c y 0).re =
      basePhase y s-basePhase y 0+(c-axisR y)*(z y-(fullZ (line y s)).re)+
      ((P (line y s)).re-(P (axis y)).re) := by
  simp only [basePhase,horizontal,z,line_zero,Pi.add_apply,Complex.sub_re,
    Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem speed_eq {y : ℝ} (hy : |y| < 2) : dz y = speed y := by
  have he : fullZ =ᶠ[𝓝 (axis y)] Z :=
    (strip_domain.isOpen.eventually_mem (axis_strip hy)).mono fun _ hz => (upper_eq hz).1
  rw [dz,he.deriv_eq]
  rfl

theorem test_error {δ y : ℝ} (hd : 0 < δ) (hu : δ ≤ 1e-10)
    (hy : y ∈ Icc (0:ℝ) 2) (s : ℝ) :
    (testC δ y-axisR y)*(z y-(fullZ (line y s)).re) ≤
      0.008*y*min (s^2) 1+0.9*δ*s^2 := by
  have hp := sub_nonneg.mpr (Z_max hy s)
  have hl := mul_nonneg hd.le hy.1
  have hm : 0 ≤ min (s^2) 1 := le_min (sq_nonneg _) zero_le_one
  rw [testC_eq,add_sub_cancel_left]
  rcases le_total y 0.005 with h | h
  · have hs : dz y ≤ -0.78 := by
      rw [speed_eq (by rw [abs_of_nonneg hy.1]; linarith)]
      exact (speed_near ⟨hy.1,h⟩).2
    have hc : 2*δ*(y-1)/dz y ≤ 2.6*δ := by
      rw [div_le_iff_of_neg (by linarith : dz y < 0)]
      linarith only [mul_le_mul_of_nonneg_left hs hd.le,hl,hd]
    have ht := mul_le_mul hc (real_gap hy s) hp (by positivity)
    linarith only [ht,mul_nonneg hy.1 hm,mul_nonneg hd.le (sq_nonneg s)]
  have hs := dz_bound hy
  have hc : 2*δ*(y-1)/dz y ≤ 14*δ := by
    rw [div_le_iff_of_neg (by linarith : dz y < 0)]
    linarith only [mul_le_mul_of_nonneg_left hs hd.le,hl,hd]
  have ht := mul_le_mul hc (Z_loss hy s) hp (by positivity)
  have he : 14*δ*1.58 ≤ 0.008*y := by linarith
  linarith only [ht,mul_le_mul_of_nonneg_right he hm,mul_nonneg hd.le (sq_nonneg s)]

theorem test_complete {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1e-10) :
    ∃ p, TestData δ threshold p (radius δ) := by
  apply auxiliary hd hu (show 0 < 0.1*δ by positivity)
  intro y hy s
  rw [perturbation,test_re,test_re,axis_im,line_eq,Complex.add_re,Complex.ofReal_re,
    Complex.add_im,Complex.ofReal_im,axis_im,show (axis y).re = 0 by simp [axis]]
  have hh := test_error hd hu hy s
  rw [line_eq] at hh
  linarith only [hh,global_drop hy s]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.test_complete

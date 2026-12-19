import StrongVerticalReal

noncomputable section
open Real Set Filter Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

theorem axis_extend {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 2))
    (hg : ContinuousOn g (Icc 0 2)) (h : ∀ y ∈ Ioo (0:ℝ) 2, f y = g y)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) : f y = g y := by
  have hc := (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0:ℝ)))
  have ht : Ioo (0:ℝ) 2 ⊆ Icc (0:ℝ) 2 ∩ (f-g) ⁻¹' {0} :=
    fun x hx => ⟨Ioo_subset_Icc_self hx,sub_eq_zero.mpr (h x hx)⟩
  have he := closure_minimal ht hc
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 2)] at he
  exact sub_eq_zero.mp (he hy).2

theorem verticalZ : Vertical fullZ := by
  refine ⟨fun _ hw => (full_analytic hw).1,?_⟩
  intro y hy
  refine axis_extend (f := fun t => (fullZ (axis t)).im) ?_ continuousOn_const ?_ hy
  · intro x hx
    exact (Complex.continuous_im.continuousAt.comp
      ((full_diff (axis_wall hx)).1.continuousAt.comp axis_cont.continuousAt)).continuousWithinAt
  intro x hx
  rw [axis_tan hx,Complex.ofReal_im]

theorem real_r {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) : (r (axis y)).im = 0 := by
  have hs := axis_strip (y := y) (by rw [abs_of_pos hy.1]; exact hy.2)
  have he := congrArg Complex.im (rZ hs)
  rw [← (upper_eq hs).1,Complex.mul_im,verticalZ.real _ (Ioo_subset_Icc_self hy),
    mul_zero,zero_add,Complex.sub_im,Complex.one_im,Complex.div_ofNat_im,Complex.I_mul_im,
    show (axis y).re = 0 by simp [axis],zero_div,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (z_pos (Ioo_subset_Icc_self hy)).ne'

theorem H_axis_slope {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) :
    deriv fullH (axis y) = r (axis y)*deriv fullZ (axis y) := by
  have hs := axis_strip (y := y) (by rw [abs_of_pos hy.1]; exact hy.2)
  have ht := strip_domain.isOpen.eventually_mem hs
  have he : fullZ =ᶠ[nhds (axis y)] Z := ht.mono fun _ hx => (upper_eq hx).1
  rw [he.deriv_eq]
  exact ((H_deriv hs).congr_of_eventuallyEq (ht.mono fun _ hx => (upper_eq hx).2)).deriv

end Quantitative.Saddle
#print axioms Quantitative.Saddle.verticalZ
#print axioms Quantitative.Saddle.H_axis_slope

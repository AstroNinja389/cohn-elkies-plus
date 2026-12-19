import StrongLineDecay

/-! Horizontal translation of the full integral. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Quantitative.Central

theorem Decays.translate {f : ℂ → ℂ} (h : Decays f) {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 0) :
    (∫ s : ℝ, f s) = ∫ s : ℝ, row f t s := by
  have hc : ∀ R : ℝ, Path.horiz f 0 (-R) R =
      Path.horiz f t (-R) R + Path.vert f R t 0 - Path.vert f (-R) t 0 := by
    intro R
    have hu : Complex.Rectangle (Path.xy (-R) t) (Path.xy R 0) ⊆ wall := by
      intro w hw
      have hh := hw.2
      rw [Path.xy_im,Path.xy_im,uIcc_of_le ht.2] at hh
      exact ⟨ht.1.trans hh.1,hh.2⟩
    have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (Path.xy (-R) t) (Path.xy R 0) (fun w hw => (h.diff _ (hu hw)).differentiableWithinAt)
    rw [Path.xy_re,Path.xy_re,Path.xy_im,Path.xy_im] at he
    change Path.horiz f t (-R) R - Path.horiz f 0 (-R) R +
      Path.vert f R t 0 - Path.vert f (-R) t 0 = 0 at he
    linear_combination -he
  have hl (u : ℝ) (hu : u ∈ Icc (-2:ℝ) 0) :
      Tendsto (fun R : ℝ => Path.horiz f u (-R) R) atTop (𝓝 (∫ s, row f u s)) :=
    intervalIntegral_tendsto_integral (h.integrable hu) tendsto_neg_atTop_atBot tendsto_id
  have hd := ((hl t ht).add (h.side ht (s := fun x => x) (fun _ => rfl))).sub
    (h.side ht (s := fun x => -x) neg_sq)
  rw [add_zero,sub_zero] at hd
  have he := tendsto_nhds_unique (hl 0 (by norm_num)) (hd.congr' (Eventually.of_forall
    fun R => (hc R).symm))
  simpa only [row,Path.xy,Complex.ofReal_zero,zero_mul,add_zero] using he

end Quantitative.Central
#print axioms Quantitative.Central.Decays.translate

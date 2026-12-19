import StrongVerticalTaylor
import StrongVerticalH

noncomputable section
open Real Set Quantitative.Central
namespace Quantitative.Saddle

def horizontal (f : ℂ → ℂ) (c y s : ℝ) :=
  f (line y s) - (c:ℂ)*fullZ (line y s)

theorem sub_bound {x y a b r c M : ℝ}
    (hc : |c| ≤ M) (hx : |x| ≤ a*r) (hy : |y| ≤ b*r) :
    |x-c*y| ≤ (a+M*b)*r := by
  rw [add_mul,mul_assoc]
  refine (abs_sub _ _).trans (add_le_add hx ?_)
  rw [abs_mul]
  exact mul_le_mul hc hy (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem Vertical.peaks {f : ℂ → ℂ} (h : Vertical f) {b M : ℝ} (hb : 0 < b) (hm : 0 ≤ M) :
    ∃ p : Bounds, ∀ y ∈ Icc (0:ℝ) 2, ∀ c : ℝ, |c| ≤ M →
      (deriv f (axis y)).im = c*dz y →
      (∀ s, (horizontal f c y s).re-(horizontal f c y 0).re ≤ -b*s^2) →
      Peak p (horizontal f c y) (horizontal f c y 0).re := by
  obtain ⟨A,B,hf⟩ := h.taylor
  obtain ⟨L,K,hz⟩ := verticalZ.taylor
  refine ⟨⟨A+M*L,b,B+M*K,1,hb,add_nonneg hf.nonneg (mul_nonneg hm hz.nonneg),one_pos⟩,?_⟩
  intro y hy c hc hs hh
  refine ⟨?_,hh,?_,?_⟩
  · have hg : Continuous (fun t => f (line y t)) := continuous_iff_continuousAt.mpr
      fun t => (h.analytic _ (line_wall hy t)).continuousAt.comp (line_cont y).continuousAt
    have hu : Continuous (fun t => fullZ (line y t)) := continuous_iff_continuousAt.mpr
      fun t => (verticalZ.analytic _ (line_wall hy t)).continuousAt.comp (line_cont y).continuousAt
    exact hg.sub (continuous_const.mul hu)
  · intro s hu
    have ht := (abs_le.mp (sub_bound hc (hf.real y hy s hu)
      (hz.real y hy s hu))).1
    simp only [horizontal,Complex.sub_re,Complex.re_ofReal_mul,line_zero]
    linarith only [ht]
  intro s hu
  have ht := sub_bound hc
    (hf.imag y hy s hu) (hz.imag y hy s hu)
  rw [hs,show (deriv fullZ (axis y)).im = dz y from rfl,
    show (f (line y s)).im-s*(c*dz y)-c*((fullZ (line y s)).im-s*dz y) =
      (f (line y s)).im-c*(fullZ (line y s)).im by ring] at ht
  rw [horizontal,Complex.sub_im,Complex.im_ofReal_mul]
  exact ht

end Quantitative.Saddle
#print axioms Quantitative.Saddle.Vertical.peaks

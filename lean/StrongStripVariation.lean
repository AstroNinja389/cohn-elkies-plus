import StrongHBounds

noncomputable section
open Real Set
open Complex (I)
namespace Quantitative.Central

def G (w : ℂ) := H w - Complex.log (Z w)

theorem G_deriv {w : ℂ} (hw : w ∈ strip) :
    HasDerivAt G ((h w-1)*(deriv Z w / Z w)) w := by
  have hh := (H_deriv hw).sub ((Z_diff hw).hasDerivAt.clog
    (Complex.mem_slitPlane_iff.mpr (.inl (Z_pos hw))))
  have he : h w = r w*Z w := (rZ hw).symm
  rw [he]
  have hn := Z_ne hw
  convert hh using 1
  · rfl
  field_simp

def upper : Set ℂ := Complex.im ⁻¹' Icc (-1) 0

theorem upper_small {w : ℂ} (hw : w ∈ upper) : |w.im| ≤ 1 :=
  abs_le.mpr ⟨hw.1,by linarith [hw.2]⟩

theorem upper_mem {w : ℂ} (hw : w ∈ upper) : w ∈ strip :=
  show |w.im| < 2 by linarith [upper_small hw]

theorem G_far {w : ℂ} (hw : w ∈ upper) (hs : 1 ≤ |w.re|) :
    ‖deriv G w‖ ≤ 3 := by
  have hu := upper_mem hw
  have hh : ‖h w-1‖ ≤ ‖h w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
    have he : (h w).re = 1+w.im/2 := by
      simp [h,Complex.div_ofNat_re]
      ring
    rw [he]
    linarith only [hw.1]
  rw [(G_deriv hu).deriv,norm_mul]
  refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
  rw [← norm_mul,show h w = r w*Z w from (rZ hu).symm,
    show r w*Z w*(deriv Z w/Z w) = r w*deriv Z w by field_simp [Z_ne hu],
    ← (H_deriv hu).deriv]
  exact H_far (upper_small hw) hs

theorem up_variation {w : ℂ} (hw : w ∈ upper) (hs : 1 ≤ |w.re|)
    {f : ℂ → ℂ} (hf : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hd : ∀ z ∈ upper, 1 ≤ |z.re| → ‖deriv f z‖ ≤ 3) :
    (f w).re ≤ (f w.re).re+3 := by
  let S : Set ℂ := (Complex.re ⁻¹' {w.re}) ∩ upper
  have hc : Convex ℝ S :=
    ((convex_singleton w.re).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Icc (-1:ℝ) 0).linear_preimage Complex.imCLM.toLinearMap)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := S) (f := f) (C := 3)
    (fun z hz => hf z hz.2)
    (fun z hz => hd z hz.2 (by rw [show z.re = w.re from hz.1]; exact hs)) hc
    (show (w.re:ℂ) ∈ S by norm_num [S,upper])
    (show w ∈ S from ⟨rfl,hw⟩)
  have hh : w-(w.re:ℂ) = (w.im:ℂ)*I := by
    linear_combination -Complex.re_add_im w
  rw [hh,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs] at he
  have ht := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re] at ht
  linarith only [ht,upper_small hw]

end Quantitative.Central
#print axioms Quantitative.Central.G_far
#print axioms Quantitative.Central.up_variation

import StrongExteriorRays

noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

theorem offset_parts (σ : ℝ) (w : ℂ) :
    (offset σ w).re = w.re/scale ∧ (offset σ w).im = w.im/scale-σ := by
  simp [offset,Complex.div_ofReal_re,Complex.div_ofReal_im]

theorem offset_lower {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : w.im ≤ 0) : (offset σ w).im < 0 := by
  rw [(offset_parts σ w).2]
  exact sub_neg.mpr ((div_nonpos_of_nonpos_of_nonneg hw scale_pos.le).trans_lt hσ)

theorem origin_margin : ∀ᶠ σ : ℝ in 𝓝 0, 0.4534 ≤ (Q (-I*σ)).re := by
  have hh : ContinuousAt (fun σ : ℝ => (Q (-I*σ)).re) 0 := by
    have hc : ContinuousAt Q (-I*↑(0:ℝ)) := by
      simpa using (Q_diff (v := 0) (.inr (by simpa using R_pos))).continuousAt
    exact Complex.continuous_re.continuousAt.comp
      (hc.comp (f := fun s : ℝ => -I*s) (by fun_prop))
  have hg : (0.4534:ℝ) < (Q (-I*↑(0:ℝ))).re := by
    simp only [Complex.ofReal_zero,mul_zero]
    linarith [Q_gain]
  exact hh.eventually (le_mem_nhds hg)

theorem Hc_far {v : ℂ} (hy : v.im < 0) (hn : 2000 ≤ ‖v‖) : (Hc v).re ≤ 0.00375 := by
  have hh := (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (Hc_weight (.inl hy))
  linarith only [hh,Complex.re_le_norm (Hc v)]

theorem height_saving {σ : ℝ} (h₀ : 0.4534 ≤ (Q (-I*σ)).re)
    {v : ℂ} (hy : v.im < 0) (hv : (Hc v).re ≤ 0.00375) :
    height*((Q v).re-(Q (-I*σ)).re) ≤ -4.42e-11 := by
  have hh := (Complex.re_le_norm _).trans (Q_error (.inl hy))
  rw [Complex.sub_re] at hh
  have ht : (Q v).re-(Q (-I*σ)).re ≤ -0.44505 := by linarith
  have hp : 0 ≤ height := by linarith [height_bounds.1]
  linarith only [mul_le_mul_of_nonneg_left ht hp,height_bounds.1]

def Savings (σ : ℝ) : Prop :=
  ∀ w : ℂ, w.im ≤ 0 →
    (w.im = 0 ∧ scale*R ≤ |w.re| ∨ 2 ≤ |w.re| ∨ w.im = -2) →
    height*((Q (offset σ w)).re-(Q (-I*σ)).re) ≤ -4.42e-11

theorem savings_small : ∀ᶠ σ : ℝ in 𝓝[>] 0, Savings σ := by
  obtain ⟨δ,hd,hu⟩ := Exterior.ray_uniform (ε := 0.00375) (by norm_num)
  have he : ∀ᶠ σ : ℝ in 𝓝 0, σ < δ := gt_mem_nhds hd
  have hp : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  filter_upwards [hp,origin_margin.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with σ hσ h₀ hs
  intro w hw hh
  have hy := offset_lower hσ hw
  apply height_saving h₀ hy
  obtain ⟨hr,hi⟩ := offset_parts σ w
  rcases hh with ⟨hx,hh⟩ | hx | hx
  · apply (le_abs_self _).trans (hu _ _ hy _)
    · rw [hr,abs_div,abs_of_pos scale_pos,le_div_iff₀ scale_pos,mul_comm]
      exact hh
    rw [hi,hx,zero_div,zero_sub,abs_neg,abs_of_pos hσ]
    exact hs
  · apply Hc_far hy
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [hr,abs_div,abs_of_pos scale_pos,le_div_iff₀ scale_pos]
    linarith [scale_bounds.2]
  apply Hc_far hy
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [abs_of_neg hy,hi,hx,neg_sub,neg_div,sub_neg_eq_add,← sub_le_iff_le_add',
    le_div_iff₀ scale_pos]
  nlinarith [scale_pos,scale_bounds.2]

end Quantitative.Central
#print axioms Quantitative.Central.savings_small

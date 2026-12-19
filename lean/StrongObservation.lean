import StrongLensVolume

/-! The two discarded balls have uniformly exponentially small
relative volume for any fixed observation width. -/
noncomputable section
open Real MeasureTheory Metric Filter
namespace Quantitative.Code

variable {x δ T : ℝ}

def Observation (m : ℕ) (x δ T : ℝ) : Prop :=
  ∀ a b : Space m, ‖a-b‖^2 ≤ T →
    (x-T)^(m+2) * unitVol m / 2 ≤ volume.real
      (annulusAt x δ a ∩ annulusAt x δ b)

theorem observation (ht : 1 ≤ T) (hx : T+1 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1) :
    ∀ᶠ m : ℕ in atTop, Observation m x δ T := by
  have hx₀ : 0 < x := by linarith
  let c := δ/(8*x)
  have hc : 0 < c := by unfold c; positivity
  have hcx : c*x = δ/8 := by unfold c; field_simp
  have hc' : c ≤ 1 := by unfold c; rw [div_le_iff₀ (by positivity)]; linarith
  let e := c*δ/8
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/8 := by unfold e; nlinarith
  have hq : 0 ≤ 1-e/x := sub_nonneg.mpr ((div_le_one hx₀).mpr (by linarith))
  have hq' : 1-e/x < 1 := sub_lt_self _ (by positivity)
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with m hm
  intro a b hab
  let o := (1/2:ℝ) • (a+b)
  let s := (1/2:ℝ) • (a-b)
  let R := x-‖s‖^2-δ/2
  have hs : ‖s‖^2 ≤ T/4 := by
    unfold s
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_pow]
    linarith
  have hr : x-T ≤ R := by unfold R; linarith
  have hr' : R ≤ x := by unfold R; linarith [sq_nonneg ‖s‖]
  have hr₀ : 0 ≤ R := by linarith
  have hr₁ : 0 ≤ R-e := by linarith
  have hi : R-e ≤ (1-e/x)*R := by
    have h₀ := mul_le_mul_of_nonneg_left hr' (div_pos he hx₀).le
    rw [div_mul_cancel₀ _ hx₀.ne'] at h₀
    linarith
  have hp : (R-e)^(m+2) ≤ R^(m+2)/4 := by
    refine (pow_le_pow_left₀ hr₁ hi (m+2)).trans ?_
    rw [mul_pow]
    have h₁ := pow_le_pow_of_le_one hq hq'.le (show m ≤ m+2 by omega)
    linarith only [mul_le_mul_of_nonneg_right (h₁.trans hm.le)
      (pow_nonneg hr₀ (m+2))]
  have hf := lens_volume (m := m) hc hc' hd o s
    (by nlinarith : c*‖s‖^2 ≤ δ/8) (show R = x-‖s‖^2-δ/2 from rfl) hr₁ hp
  rw [show o+s = a by unfold o s; module,show o-s = b by unfold o s; module] at hf
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hr _) (unitVol_pos m).le)
    (by norm_num)) hf

end Quantitative.Code
#print axioms Quantitative.Code.observation

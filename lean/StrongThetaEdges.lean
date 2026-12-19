import StrongThetaCurve

/-! From the spherical estimates and scalar inequalities on H,Z to the
hypotheses of the maximum principle, uniformly over all cubic cells. -/
noncomputable section
open Real Set Quantitative.FourPoint Quantitative.Angle
namespace Quantitative.Rectangle

def unit (p : Cell) := (p.dim/2:ℝ)*1e-6

variable {H Z : ℂ → ℂ} {p : Cell} {ε : ℝ} {w : ℂ}

theorem Curve.coarse (h : Curve H Z) (hne : p.sites.Nonempty) (hw : w ∈ box)
    (ht : (Z w).re^(p.dim/2:ℝ)*((p.gaussianSum (Z w).re).re-1) ≤ exp (p.dim*(1e-6*ε/2))) :
    ‖wave p H Z w‖ ≤ exp (unit p*(500000*(-w.im)^2/w.re^2+ε)) := by
  have hp := h.pos w hw
  have hc := mul_le_mul_of_nonneg_left (p.gaussian_off hp hne)
    (rpow_nonneg hp.le (p.dim/2:ℝ))
  have hl := mul_le_mul_of_nonneg_left (hc.trans ht)
    (exp_pos ((p.dim/2:ℝ)*((H w).re-log (Z w).re))).le
  rw [rpow_def_of_pos hp,← mul_assoc,← exp_add,← exp_add,
    show (p.dim/2:ℝ)*((H w).re-log (Z w).re)+log (Z w).re*(p.dim/2:ℝ) =
      (p.dim/2:ℝ)*(H w).re by ring] at hl
  rw [wave_abs]
  refine hl.trans (exp_le_exp.mpr ?_)
  unfold unit
  have hh := mul_le_mul_of_nonneg_left (h.loss w hw) (show (0:ℝ) ≤ p.dim/2 by positivity)
  exact (add_le_add hh le_rfl).trans_eq (by ring)

theorem Curve.total_loss (h : Curve H Z) (hw : w ∈ bottom) :
    max (shiftCost (H w).re (split w (Z w)) +
      max (-rate (exp (-0.25))) (cost w (Z w))) (H w).re ≤
      1e-6 * (-max (A w.re) (B w.re)) := by
  have hD : max (A w.re) (B w.re) ≤ 675 := by
    unfold A B line
    apply max_le <;> linarith [hw.1.1.1]
  rw [max_le_iff,add_max,max_le_iff]
  refine ⟨⟨by linarith only [hD,h.tail w hw],h.retained w hw⟩,?_⟩
  have hs := log_le_log (h.pos w hw.1) (h.small w hw)
  rw [log_exp] at hs
  have hl := h.loss w hw.1
  have hm : 0 < w.re := by linarith [hw.1.1.1]
  rw [hw.2] at hl
  have ha : (-(-1/2:ℝ))^2/(2*w.re^2) ≤ 0.1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hw.1.1.1]
  linarith only [hD,hs,hl,ha]

theorem Curve.edges {g : ℝ → ℝ} (hk : Code.KLRate) (hg : Remainder g)
    (hs : SphereRates g) (h : Curve H Z) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ p : Cell, n ≤ p.dim → p.sites.Nonempty → EdgeBounds (wave p H Z) (unit p) ε := by
  obtain ⟨l,b,hl,hb,hr⟩ := h.interval
  obtain ⟨n₁,h₁⟩ := real_theta hg hs (show 0 < 1e-6*ε/2 by positivity) hl hb
  have he : exp 0.25 ≤ 2 := by
    apply (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.25) (by norm_num)).trans
    norm_num
  have he₁ : exp (-0.25) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have he₂ : 1 < exp 0.25 := one_lt_exp_iff.mpr (by norm_num)
  obtain ⟨n₂,h₂⟩ := cancellation_bound hk hg hs (show 0 < 1e-6*ε by positivity) hl
    (show 0 < 1-exp (-0.25) by linarith) (by linarith [exp_pos (-0.25)])
    (show 0 < exp 0.25-1 by linarith) (by linarith)
    (params_compact h.dZ h.pos _ _) h.adm
  rw [sub_sub_cancel,add_sub_cancel] at h₂
  refine ⟨n₁+n₂,fun p hd hne => ⟨h.diff p,fun w hw =>
    h.coarse hne hw (h₁ p (by omega) hne _ (hr w hw).1 (hr w hw).2),?_⟩⟩
  intro w hw hy
  have hdw : w ∈ bottom := ⟨hw,hy⟩
  have ht := h₂ p (by omega) hne (split w (Z w)) (ratio w) (tau w (Z w))
    (max (-rate (exp (-0.25))) (cost w (Z w))) (H w).re
    (by rw [split_re]; exact (hr w hw).1) (by rw [split_re]; exact h.small _ hdw)
    (by linarith [(ratio_bounds hw).1]) (by rw [split_re]; exact alpha_pos hw (h.pos w hw))
    (h.time w hdw) (by
      rw [split_re]
      intro y hyl hyu
      exact ⟨(w,y),⟨hdw,hyl,hyu⟩,rfl⟩)
    (le_max_left _ _) ((neg_le_neg tail_order).trans (le_max_left _ _))
    (by rw [split_re]; exact le_max_right _ _)
  rw [split_identity] at ht
  rw [wave_abs]
  refine ht.trans (exp_le_exp.mpr ?_)
  unfold unit
  have hh := mul_le_mul_of_nonneg_left (h.total_loss hdw) (show (0:ℝ) ≤ p.dim/2 by positivity)
  linarith only [hh]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.Curve.edges

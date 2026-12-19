import StrongQBound

/-! Compactification of the exterior rays. The function G equals Hc
after inversion and is continuous on the entire closed unit disk. -/
noncomputable section
open Real Set Filter Topology Metric
open Complex (I)
open scoped ComplexConjugate
namespace Quantitative.Central.Exterior

def G (t : ℂ) := t * E t / R

theorem G_cont : ContinuousOn G {t | ‖t‖ ≤ 1} :=
  (continuousOn_id.mul E_cont).div_const _

theorem G_invert {v : ℂ} (hv : R ≤ ‖v‖) (hy : v.im < 0) : G (R/v) = Hc v := by
  have hn := norm_pos_iff.mp (R_pos.trans_le hv)
  rw [G,E_invert hv hy,← mul_assoc,div_mul_cancel₀ _ hn,mul_div_cancel_left₀ _ R_ne]

theorem ζ_real {t : ℂ} (ht : ‖t‖ ≤ 1) (hi : t.im = 0) : conj (ζ t) = ζ t := by
  have hp := Complex.conj_eq_iff_im.mpr (show (p t).im = 0 by rw [p_im,hi]; simp)
  have ha := Complex.arg_lt_pi_iff.mpr (.inl (p_real ht))
  have hu : conj (u t) = u t := by
    have hh := Complex.conj_cpow (p t) (α:ℂ) ha.ne
    rw [hp,Complex.conj_ofReal] at hh
    exact hh.symm
  rw [ζ,map_div₀,Complex.conj_ofReal]
  congr 1
  unfold d
  split <;> simp [hu]

theorem G_real {t : ℂ} (ht : ‖t‖ ≤ 1) (hi : t.im = 0) : (G t).re = 0 := by
  by_cases hn : t = 0
  · simp [G,hn]
  have hh : conj (G t) = -G t := by
    rw [G,E_eq ht hn,cubic]
    simp only [map_div₀,map_mul,map_sub,map_pow,Complex.conj_ofReal,Complex.conj_I,
      Complex.conj_eq_iff_im.mpr hi,ζ_real ht hi,map_ofNat]
    ring
  have he := congrArg Complex.re hh
  rw [Complex.conj_re,Complex.neg_re] at he
  linarith

theorem inverted_distance {v : ℂ} (hv : R ≤ |v.re|) :
    dist ((R:ℂ)/v) ((R:ℂ)/↑v.re) ≤ |v.im| := by
  have hr := R_pos.trans_le hv
  have hw := hv.trans (Complex.abs_re_le_norm v)
  have hn := norm_pos_iff.mp (R_pos.trans_le hw)
  have hx : (v.re:ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mp hr)
  have he : (R:ℂ)/v - R/↑v.re = (R/v)*((↑v.re-v)/↑v.re) := by
    field_simp
  have hh : ‖(↑v.re:ℂ)-v‖ = |v.im| := by
    rw [show (↑v.re:ℂ)-v = -(↑v.im*I) by linear_combination (Complex.re_add_im v),
      norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [dist_eq_norm,he,norm_mul,norm_div (↑v.re-v) _,hh,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) (inverted_size hw)).trans ?_
  exact div_le_self (abs_nonneg _) ((show 1 ≤ R by norm_num [R]).trans hv)

theorem ray_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ v : ℂ, R ≤ |v.re| → v.im < 0 → |v.im| < δ → |(Hc v).re| ≤ ε := by
  have hc : IsCompact {t : ℂ | ‖t‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous G_cont) ε he
  refine ⟨δ,hd,?_⟩
  intro v hv hy hs
  have hw := hv.trans (Complex.abs_re_le_norm v)
  have hx : R ≤ ‖(v.re:ℂ)‖ := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hi : ((R:ℂ)/↑v.re).im = 0 := by rw [Complex.div_ofReal_im,Complex.ofReal_im,zero_div]
  have hh := hu _ (inverted_size hw) _ (inverted_size hx) ((inverted_distance hv).trans_lt hs)
  rw [dist_eq_norm,G_invert hw hy] at hh
  have hr := (Complex.abs_re_le_norm _).trans hh.le
  rwa [Complex.sub_re,G_real (inverted_size hx) hi,sub_zero] at hr

end Quantitative.Central.Exterior
#print axioms Quantitative.Central.Exterior.ray_uniform

import StrongQBound

noncomputable section
open Real Set
open scoped ComplexConjugate
open Complex (I)
namespace Quantitative.Central

theorem W_reflect {v : ℂ} (hy : v.im ≠ 0 ∨ |v.re| < R) :
    W (-conj v) = (conj (W v))⁻¹ := by
  have he : ratio (-conj v) = conj ((ratio v)⁻¹) := by
    simp [ratio,sub_eq_add_neg,inv_div]
  have hh : (ratio v).arg ≠ π := by
    have hs := (ratio_domain hy).2
    exact (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hs).imp_left
      le_of_lt)).ne
  have hi : ((ratio v)⁻¹).arg ≠ π := by
    rw [Complex.arg_inv,ite_eq_right hh]
    linarith [Complex.neg_pi_lt_arg (ratio v)]
  rw [W,W,he,Complex.conj_cpow _ _ hi,Complex.conj_ofReal,Complex.inv_cpow _ _ hh,
    map_inv₀,map_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,Complex.exp_neg,mul_inv,inv_inv]

theorem zeta_reflect {v : ℂ} (hy : v.im ≠ 0 ∨ |v.re| < R) :
    zeta (-conj v) = -conj (zeta v) := by
  have he : -conj v ≠ R := by
    have hh : (-conj v).im ≠ 0 ∨ |(-conj v).re| < R := by simpa using hy
    exact (sub_ne_zero.mp (ratio_domain hh).1).symm
  have hv := (sub_ne_zero.mp (ratio_domain hy).1).symm
  have hn := Complex.slitPlane_ne_zero (ratio_domain hy).2
  have hw : conj (W v) ≠ 0 := by
    rw [W_exp hn,← Complex.exp_conj]
    exact Complex.exp_ne_zero _
  rw [zeta,zeta,ite_eq_right he,ite_eq_right hv,W_reflect hy,map_div₀,map_mul,
    Complex.conj_ofReal,map_add,map_sub,map_one]
  conv_rhs =>
    rw [← div_div_div_cancel_right₀ hw (↑(α*R)*(conj (W v)+1)) (conj (W v)-1),
      mul_div_assoc,add_div,sub_div,div_self hw,one_div,add_comm (1:ℂ)]
  rw [show (conj (W v))⁻¹-1 = -(1-(conj (W v))⁻¹) by ring,div_neg_eq_neg_div]

theorem Q_reflect {v : ℂ} (hy : v.im ≠ 0 ∨ |v.re| < R) :
    Q (-conj v) = conj (Q v) := by
  simp only [Q,correction,Φ,cubic,zeta_reflect hy,map_mul,map_sub,map_one,map_ofNat,
    map_div₀,Complex.conj_ofReal,map_pow,Complex.conj_I]
  ring

theorem offset_reflect (σ : ℝ) (w : ℂ) : offset σ (-conj w) = -conj (offset σ w) := by
  simp [offset]
  ring

theorem P_reflect {U : ℂ → ℂ} (hu : ∀ s : ℝ, U (↑(-s:ℝ)) = conj (U s))
    {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    perturbed U Q σ (↑(-s:ℝ)) = conj (perturbed U Q σ s) := by
  have he : offset σ (↑(-s:ℝ)) = -conj (offset σ s) := by simpa using offset_reflect σ s
  have h₀ : Q (-I*σ) = conj (Q (-I*σ)) := by
    have hh := Q_reflect (v := -I*σ) (.inl (by simp [hσ.ne']))
    simpa using hh
  have hh : (offset σ s).im ≠ 0 := by simp [offset,Complex.div_ofReal_im,hσ.ne']
  have hu₀ : U 0 = conj (U 0) := by simpa using hu 0
  rw [perturbed,hu s,he,Q_reflect (.inl hh)]
  simp only [perturbed,map_add,map_sub,map_mul,map_pow,
    Complex.conj_ofReal,Complex.conj_I,← hu₀,← h₀,Complex.ofReal_neg]
  ring

end Quantitative.Central
#print axioms Quantitative.Central.P_reflect

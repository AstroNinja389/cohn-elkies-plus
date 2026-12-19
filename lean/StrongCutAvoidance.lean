import StrongCircularArc

/-! Move the arc horizontally while fixing its two endpoints.
At the height of the cuts the new real part lies strictly between
the two branch points. -/
noncomputable section
open Real Set
namespace Quantitative.Central

def move (σ : ℝ) (v : ℂ) : ℂ :=
  Path.xy ((1-2*min σ v.im)*v.re) v.im

def moved (σ : ℝ) (v : ℂ) : ℂ := scale*move σ v

def legal (σ : ℝ) : Set ℂ :=
  {z ∈ strip | z.im ≠ scale*σ ∨ |z.re| < scale*R}

theorem R_pos : 0 < R := by norm_num [R]

theorem legal_domain (σ : ℝ) : Path.Domain (legal σ) where
  isOpen := strip_domain.isOpen.inter ((isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt Complex.continuous_re.abs continuous_const))
  horizontal := by
    rintro z ⟨hz,he⟩ x hx
    refine ⟨strip_domain.horizontal z hz x hx,?_⟩
    rw [Path.xy_im,Path.xy_re]
    refine he.imp_right fun h => lt_of_le_of_lt ?_ h
    have hh := Path.between hx
    simp only [sub_zero] at hh
    exact (sq_le_sq.mp hh)
  vertical := by
    intro z hz y hy
    refine ⟨strip_domain.vertical z hz.1 y hy,.inr ?_⟩
    rw [Path.xy_re,abs_zero]
    exact mul_pos scale_pos R_pos

theorem moved_cont : Continuous (fun p : ℝ × ℂ => moved p.1 p.2) := by
  unfold moved move Path.xy
  fun_prop

theorem moved_real {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) :
    moved σ s = ↑(scale*s) := by
  simp [moved,move,Path.xy,min_eq_right hσ]

theorem moved_zero {v : ℂ} (hv : 0 ≤ v.im) :
    moved 0 v = scale*v := by
  simp [moved,move,min_eq_left hv]

theorem avoids {σ c : ℝ} (hp : 0 < σ) (hs : σ ≤ 1/4) (hc : c ≤ 2.243)
    {v : ℂ} (hy : v.im = σ) (he : ‖v‖^2 = R^2+2*c*v.im) :
    |(move σ v).re| < R := by
  rw [move,Path.xy_re,hy,min_self]
  rw [← abs_of_pos R_pos,← sq_lt_sq,mul_pow]
  have h₁ : v.re^2 ≤ R^2+2*c*σ := by
    rw [Complex.sq_norm,Complex.normSq_apply,hy] at he
    linarith only [he,sq_nonneg σ]
  have h₂ : (1-2*σ)^2 ≤ 1-3*σ := by nlinarith
  have h₃ : v.re^2 ≤ R^2+2*2.243*σ := by nlinarith
  refine (mul_le_mul h₂ h₃ (sq_nonneg _) (by linarith)).trans_lt ?_
  unfold R
  nlinarith

theorem moved_legal {σ c : ℝ} (hp : 0 < σ) (hs : σ ≤ 1/4) (hc : 0 ≤ c) (hu : c ≤ 2.243)
    {v : ℂ} (hv : v ∈ arc c) : moved σ v ∈ legal σ := by
  obtain ⟨hy,he,hn⟩ := arc_geom hc hu hv
  have hi : (moved σ v).im = scale*v.im := by
    rw [moved,Complex.im_ofReal_mul,move,Path.xy_im]
  refine ⟨?_,or_iff_not_imp_left.mpr ?_⟩
  · change |(moved σ v).im| < 2
    rw [hi,abs_of_nonneg (mul_nonneg scale_pos.le hy)]
    exact (mul_le_mul scale_bounds.2 ((le_abs_self _).trans ((Complex.abs_im_le_norm v).trans hn))
      hy (by norm_num)).trans_lt (by norm_num)
  intro h
  have h₁ := mul_left_cancel₀ scale_pos.ne' (hi.symm.trans (not_not.mp h))
  rw [moved,Complex.re_ofReal_mul,abs_mul,abs_of_pos scale_pos]
  exact mul_lt_mul_of_pos_left (avoids hp hs hu h₁ he) scale_pos

end Quantitative.Central
#print axioms Quantitative.Central.legal_domain
#print axioms Quantitative.Central.moved_legal

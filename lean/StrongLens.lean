import StrongCodeLimit

/-! Two translated annuli contain most of a ball at their midpoint.
Two smaller balls cover all exceptional points. -/
noncomputable section
open Real MeasureTheory Metric
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def annulusAt (x δ : ℝ) (a : V) :=
  {z : V | x-δ ≤ ‖a-z‖^2 ∧ ‖a-z‖^2 ≤ x}

variable {x δ c R : ℝ}

theorem lens_inner (hc : 0 < c) (hu : c ≤ 1) (hd : 0 < δ)
    (z s : V) (hs : c*‖s‖^2 ≤ δ/8)
    (hr : R = x-‖s‖^2-δ/2) (hz : ‖z‖^2 ≤ R)
    (ha : R-c*δ/8 ≤ ‖z-c • s‖^2) (hb : R-c*δ/8 ≤ ‖z+c • s‖^2) :
    x-δ ≤ ‖z+s‖^2 ∧ ‖z+s‖^2 ≤ x := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow] at ha
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow] at hb
  have hh : c^2*‖s‖^2 ≤ c*δ/8 := by linarith only [mul_le_mul_of_nonneg_left hs hc.le]
  have h₁ : -δ/4 ≤ 2*⟪z,s⟫ := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hb,hz,hh]
  have h₂ : 2*⟪z,s⟫ ≤ δ/4 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [ha,hz,hh]
  have h₃ : R-δ/4 ≤ ‖z‖^2 := by
    linarith only [ha,hb,hh,mul_le_mul_of_nonneg_right hu hd.le]
  rw [norm_add_sq_real]
  constructor <;> linarith only [h₁,h₂,h₃,hz,hr,hd]

theorem lens_cover (hc : 0 < c) (hu : c ≤ 1) (hd : 0 < δ)
    (o s : V) (hs : c*‖s‖^2 ≤ δ/8)
    (hr : R = x-‖s‖^2-δ/2) (hr₀ : 0 ≤ R) :
    closedBall o (√R) ⊆
      (annulusAt x δ (o+s) ∩ annulusAt x δ (o-s)) ∪
      (closedBall (o-c • s) (√(R-c*δ/8)) ∪ closedBall (o+c • s) (√(R-c*δ/8))) := by
  intro y hy
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
  have hz := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [sq_sqrt hr₀] at hz
  apply or_iff_not_imp_right.mpr
  intro h
  have hp (a : V) (ha : y ∉ closedBall a (√(R-c*δ/8))) : R-c*δ/8 ≤ ‖a-y‖^2 := by
    rw [mem_closedBall,dist_comm,dist_eq_norm,not_le] at ha
    exact (Real.sqrt_le_iff.mp ha.le).2
  have ha := hp _ (fun h₀ => h (Or.inl h₀))
  have hb := hp _ (fun h₀ => h (Or.inr h₀))
  rw [sub_right_comm] at ha
  rw [add_sub_right_comm] at hb
  constructor
  · change x-δ ≤ ‖o+s-y‖^2 ∧ ‖o+s-y‖^2 ≤ x
    rw [add_sub_right_comm]
    exact lens_inner hc hu hd _ _ hs hr hz ha hb
  · have hh := lens_inner hc hu hd (o-y) (-s) (by rwa [norm_neg]) (by rwa [norm_neg])
      hz (by simpa [smul_neg] using hb) (by simpa [smul_neg,sub_eq_add_neg] using ha)
    change x-δ ≤ ‖o-s-y‖^2 ∧ ‖o-s-y‖^2 ≤ x
    rw [sub_right_comm]
    simpa [sub_eq_add_neg] using hh

end Quantitative.Code
#print axioms Quantitative.Code.lens_inner
#print axioms Quantitative.Code.lens_cover

import StrongBalance

/-! Local Gram-matrix version of Proposition 1. The hypotheses on the
target matrix only prescribe its diagonal and the equal pair lengths.
The candidate families themselves need no exact norm equalities. -/
noncomputable section
open Real Quantitative.Angle Quantitative.FourPoint
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem balance_of_equal {a b c d : V} {x Z H : ℝ} (hx : 0 < x)
    (ha : ‖a‖^2 = x) (hb : ‖b‖^2 = x) (hc : ‖c‖^2 = x) (hd : ‖d‖^2 = x)
    (hab : ‖a+b‖^2 = 4*Z) (hcd : ‖c+d‖^2 = 4*Z)
    (he : ‖a+b-(c+d)‖^2 = 4*H) :
    Balanced ((1/2:ℝ) • (a+b)) ((1/2:ℝ) • (a-b)) c d (x-Z) Z H := by
  let u := (1/2:ℝ) • (a+b)
  have hu : ‖u‖^2 = Z := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_pow,hab]
    ring
  have h₂ : (2:ℝ) • u = a+b := by unfold u; module
  have her : ‖c+d-(2:ℝ) • u‖^2 = 4*H := by rw [h₂,norm_sub_rev,he]
  refine ⟨hu,?_,?_,by linarith, by linarith,?_,her,?_,by linarith⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_pow,norm_sub_sq_real]
    rw [norm_add_sq_real] at hab
    linarith
  · rw [real_inner_smul_left, real_inner_smul_right,inner_add_left,inner_sub_right,
      inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_comm a b, ha,hb]
    ring
  · rw [norm_sub_sq_real]
    rw [norm_add_sq_real] at hcd
    linarith
  · rw [norm_sub_sq_real,hcd,real_inner_smul_right,inner_add_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num),mul_pow,hu] at her
    change ⟪c,u⟫ + ⟪d,u⟫ = _
    linarith

theorem four_centers {F g : ℝ → ℝ}
    (hF : ∀ t, 0 ≤ t → ShellRate t (F t))
    (hg : Remainder g) (hs : SphereRates g)
    {r w M : ℝ} (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (hM : 1/(2*w) ≤ M) (hA : Alternative F r w M)
    (v : Fin 4 → V) {x Z H : ℝ} (hx : 0 < x)
    (hv : ∀ i, ‖v i‖^2 = x)
    (h₁ : ‖v 0+v 1‖^2 = 4*Z) (h₂ : ‖v 2+v 3‖^2 = 4*Z)
    (h₃ : ‖v 0+v 1-(v 2+v 3)‖^2 = 4*H)
    {η : ℝ} (hη : 0 < η) :
    Counts (matrix v)
      (model w r (x-Z) Z + M*H + 4.4*exp (-8*reference r w) + η) := by
  have h := balance_of_equal hx (hv 0) (hv 1) (hv 2) (hv 3) h₁ h₂ h₃
  have he : four ((1/2:ℝ) • (v 0+v 1)) ((1/2:ℝ) • (v 0-v 1)) (v 2) (v 3) = v := by
    funext i
    fin_cases i
    · change (1/2:ℝ) • (v 0+v 1) + (1/2:ℝ) • (v 0-v 1) = v 0
      module
    · change (1/2:ℝ) • (v 0+v 1) - (1/2:ℝ) • (v 0-v 1) = v 1
      module
    · rfl
    · rfl
  have hh := h.order (fun _ _ _ _ ho => ordered_count hF hg hs hr hr' hw hM hA ho hη)
  rw [he] at hh
  exact hh

end Quantitative.Code
#print axioms Quantitative.Code.balance_of_equal
#print axioms Quantitative.Code.four_centers

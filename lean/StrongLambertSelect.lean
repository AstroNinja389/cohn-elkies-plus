import StrongLambertRadius

noncomputable section
open Real Set
namespace Quantitative.Lambert

theorem V_cont : ContinuousOn V (Icc 0 0.0184) := by
  apply continuousOn_tsum (f := fun i x => vTerm x i) _
    (V_sum (by norm_num : (0:ℝ) ≤ 0.0184) (by norm_num))
  · intro j x hx
    have hu : x < 1 := by linarith [hx.2]
    have hp : (0.0184:ℝ)^(j+1) < 1 :=
      (power_le (by norm_num) (by norm_num) j).trans_lt (by norm_num)
    have hh := pow_le_pow_left₀ hx.1 hx.2 (j+1)
    rw [Real.norm_eq_abs,abs_of_nonneg (vTerm_nn hx.1 hu j)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hh (by positivity))
      (by linarith) (by linarith)
  intro j
  unfold vTerm
  exact ContinuousOn.div (f := fun x : ℝ => (j+1:ℝ)*x^(j+1)) (g := fun x => 1-x^(j+1)) (by fun_prop) (by fun_prop) fun x hx =>
    (sub_pos.mpr ((power_le hx.1 (by linarith [hx.2]) j).trans_lt
      (by linarith [hx.2]))).ne'

theorem V_small (j : ℕ) (hj : 0 < j) : ContinuousOn (fun P => V (small P^j)) (Ici 2) := by
  apply V_cont.comp (f := fun P => small P^j) (by unfold small; fun_prop)
  intro P hP
  have hh := small_range hP
  have he := small_pos P
  exact ⟨by positivity,(pow_le_of_le_one he.le (by linarith) hj.ne').trans hh⟩

theorem X_cont : ContinuousOn X (Ici 2) := by
  have h₁ : ContinuousOn (fun P => V (small P)) (Ici 2) := by simpa using V_small 1 one_pos
  have h₂ := V_small 2 (by decide)
  have h₄ := V_small 4 (by decide)
  unfold X radius
  apply ContinuousOn.div (f := fun P : ℝ => P * numerator P) (g := fun P => 4 * denominator P)
  · unfold numerator top
    fun_prop
  · unfold denominator bot
    fun_prop
  intro P hP
  exact (mul_pos (by norm_num) (denominator_bounds hP).1).ne'

theorem Endpoint.hit {T L c : ℝ} (he : Endpoint T L c) {y : ℝ} (hy : L ≤ y) :
    ∃ P : ℝ, T ≤ P ∧ X P = y ∧ G P ≤ c*exp (-8*y) := by
  let R := max T (5*y)
  have hT : T ≤ R := le_max_left _ _
  have hh : y ≤ X R := le_trans (by linarith [show 5*y ≤ R from le_max_right _ _])
    (radius_lower (he.start.trans hT))
  obtain ⟨P,hP,hx⟩ := intermediate_value_Icc hT (X_cont.mono
    (fun _ hw => he.start.trans hw.1)) (show y ∈ Icc (X T) (X R) from
      ⟨he.below.le.trans hy,hh⟩)
  exact ⟨P,hP.1,hx,by rw [← hx]; exact he.rate hP.1⟩

end Quantitative.Lambert
#print axioms Quantitative.Lambert.X_cont
#print axioms Quantitative.Lambert.Endpoint.hit

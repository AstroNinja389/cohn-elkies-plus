import StrongLocalSaddle
import StrongLineEstimate

/-! A local saddle and Gaussian decay away from it give a uniform
lower bound. The constants are independent of dimension and frequency. -/
noncomputable section
open Real MeasureTheory Filter Quantitative.FourPoint Quantitative.Central
namespace Quantitative.Saddle

def wave (d : ℕ) (f : ℝ → ℂ) (s : ℝ) := Complex.exp (↑(d/2:ℝ)*f s)

theorem wave_abs (d : ℕ) (f : ℝ → ℂ) (s : ℝ) :
    ‖wave d f s‖ = exp ((d/2:ℝ)*(f s).re) := by
  rw [wave,Complex.norm_exp,Complex.re_ofReal_mul]

theorem wave_integrable {d : ℕ} (hd : 0 < d) {f : ℝ → ℂ} {A b : ℝ} (hb : 0 < b)
    (hf : Continuous f) (hi : ∀ s, (f s).re-A ≤ -b*s^2) : Integrable (wave d f) := by
  have hh : Continuous (wave d f) := by unfold wave; fun_prop
  refine ((integrable_exp_neg_mul_sq (show 0 < (d/2:ℝ)*b by positivity)).const_mul
    (exp ((d/2:ℝ)*A))).mono' hh.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [wave_abs,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (hi s) (show (0:ℝ) ≤ d/2 by positivity)]

theorem tail_change {R b : ℝ} (hr : 0 < R) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (f g : ℝ → ℂ) (A : ℝ),
      Integrable (wave d f) → Integrable (wave d g) →
      (∀ s, |s| ≤ R → f s = g s) →
      (∀ s, R < |s| → (f s).re-A ≤ -b*s^2 ∧ (g s).re-A ≤ -b*s^2) →
      (∫ s, wave d f s).re ≤ (∫ s, wave d g s).re+exp ((d/2:ℝ)*(A-b*R^2/4)) := by
  obtain ⟨n,hn⟩ := absorbed_integral (show 0 < b/2 by positivity)
    (show 0 < b*R^2/8 by positivity)
  filter_upwards [eventually_ge_atTop n,const_absorb 2 (show 0 < b*R^2/16 by positivity)]
    with d hd hh
  intro f g A hf hg he hi
  have hu := hn d hd (A-3*b*R^2/8) (fun s => wave d f s-wave d g s)
  have hc : ‖∫ s, wave d f s-wave d g s‖ ≤ exp ((d/2:ℝ)*(A-b*R^2/4)) := by
    refine le_trans (hu ?_) (le_of_eq ?_)
    · intro s
      rcases le_or_gt |s| R with h | h
      · simp only [wave,he s h,sub_self,norm_zero]
        exact (exp_pos _).le
      refine (norm_sub_le _ _).trans ?_
      rw [wave_abs,wave_abs]
      have ht (x : ℝ) (hx : x-A ≤ -b*s^2) :
          exp ((d/2:ℝ)*x) ≤ exp ((d/2:ℝ)*(A-b*s^2)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      refine (add_le_add (ht _ (hi s h).1) (ht _ (hi s h).2)).trans ?_
      rw [← two_mul]
      refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      have hs : R^2 ≤ s^2 := by simpa using pow_le_pow_left₀ hr.le h.le 2
      linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d:ℝ)*b)]
    congr 1
    ring
  rw [integral_sub hf hg] at hc
  have he := (Complex.re_le_norm _).trans hc
  rw [Complex.sub_re] at he
  linarith

theorem uniform_error {a b C ε η : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ (f : ℝ → ℂ) (A Y : ℝ), Shape f A a b C →
      (∫ s, wave d f s).re ≤ Y + exp ((d/2:ℝ)*(A-η)) →
      exp ((d/2:ℝ)*(A-ε)) ≤ Y := by
  have ht : Tendsto (fun d : ℕ => √(d / 2 : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  let e := min ε η
  have he : 0 < e := lt_min hε hη
  filter_upwards [ht.eventually (uniform ha hb hC (show 0 < e/2 by positivity)),
    const_absorb 2 (show 0 < e/4 by positivity)] with d hs hd
  intro f A Y hf hy
  have hh := hs f A hf
  rw [Real.sq_sqrt (by positivity)] at hh
  have hl : 2*exp ((d/2:ℝ)*(A-e)) ≤ (∫ s, wave d f s).re := by
    refine (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans (le_trans (le_of_eq ?_) hh)
    rw [← exp_add]
    congr 1
    ring
  have hu (x : ℝ) (hx : e ≤ x) : exp ((d/2:ℝ)*(A-x)) ≤ exp ((d/2:ℝ)*(A-e)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith only [hl,hy,hu ε (min_le_left _ _),hu η (min_le_right _ _)]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.tail_change
#print axioms Quantitative.Saddle.uniform_error

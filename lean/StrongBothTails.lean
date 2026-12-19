import StrongGeometricTail
import StrongTestPhysical

noncomputable section
open Real MeasureTheory Filter Quantitative.Central
namespace Quantitative.Tail

theorem test_rates {δ : ℝ} (hd : 0 < δ) :
    Rates (test δ) (1+4*δ) (peak (1+4*δ)) (0.176*δ) (farCost δ) := by
  have he (T s : ℝ) : cost (test δ) T s = peak (T*u s) - δ*s^2 := by
    rw [cost,show test δ (dual s) = test δ s from congrFun (self_dual δ) (s:ℂ),test_re,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro T ht s
    rw [he]
    exact tangent_tail hd ht s
  intro T ht s
  rw [he]
  exact far (by linarith) hd s

theorem main_rates {P : ℂ → ℂ} {τ b A : ℝ} (ht : 0 < τ) (hb : 0 < b)
    (hp : ∀ s : ℝ, (P (Path.xy s (-2))).re ≤ A-b*s^2) :
    Rates P τ A b (A+farCost b) := by
  have he (s : ℝ) : (P (dual s)).re ≤ A-b*s^2 := by
    have hh := hp (-s)
    rwa [neg_sq,show Path.xy (-s) (-2) = dual s by unfold Path.xy dual; push_cast; ring] at hh
  refine ⟨ht,hb,?_,?_⟩
  · intro T hT s
    unfold cost
    linarith only [peak_nonpos (mul_pos (ht.trans_le hT) (u_pos s)),he s]
  intro T hT s
  unfold cost farCost
  linarith only [he s,far (ht.trans_le hT) hb s]

def floor (d : ℕ) (A : ℝ) := normalizer d * exp ((d/2:ℝ)*A)

theorem floor_pos (d : ℕ) (A : ℝ) : 0 < floor d A := by
  unfold floor normalizer
  positivity

theorem floor_mono (d : ℕ) {A B : ℝ} (h : A ≤ B) : floor d A ≤ floor d B := by
  unfold floor normalizer
  gcongr

theorem floor_compare {A B c : ℝ} (h : A < B) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, floor d A ≤ c * floor d B := by
  filter_upwards [FourPoint.const_absorb (1/c) (show 0 < (B-A)/2 by linarith)] with d hd
  rw [div_le_iff₀ hc] at hd
  refine (le_mul_of_one_le_right (floor_pos d A).le hd).trans_eq ?_
  unfold floor
  rw [← mul_assoc,mul_assoc (normalizer d),← exp_add]
  rw [show (d/2:ℝ)*A+d*((B-A)/2) = (d/2:ℝ)*B by ring]
  ring

theorem pay_main : ∀ᶠ d : ℕ in atTop,
    floor d (-8e-10) ≤ budget d/2 * floor d (-5e-10) := by
  filter_upwards [floor_compare (show (-8e-10:ℝ) < -7e-10 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num)] with d hd
  refine hd.trans_eq ?_
  unfold budget floor
  rw [show (d/2:ℝ)*(-7e-10) = -2e-10*(d/2:ℝ)+(d/2:ℝ)*(-5e-10) by ring,exp_add]
  ring

end Quantitative.Tail
#print axioms Quantitative.Tail.test_rates
#print axioms Quantitative.Tail.main_rates
#print axioms Quantitative.Tail.floor_compare
#print axioms Quantitative.Tail.pay_main

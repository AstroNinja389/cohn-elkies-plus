import StrongEnvelope

noncomputable section
open Real
namespace Quantitative.Angle

variable {F : ℝ → ℝ} {Y B C H M : ℝ}

theorem strip_compare (hY : 0 < Y) :
    L Y + 0.020 ≤ log (2*Y)/2 ∧ log (2*Y)/2 ≤ L Y + 0.1 := by
  have h₀ : 1.04 ≤ log π := by
    refine le_trans ?_ ((log_lower_at (show (1:ℝ) ≤ 3 by norm_num)).trans
      (log_le_log (by norm_num) pi_gt_three.le))
    norm_num
  have h₁ : log π ≤ 1.2 := by
    rw [log_le_iff_le_exp pi_pos,show (1.2:ℝ) = 1+0.2 by norm_num,exp_add]
    refine pi_lt_d6.le.trans (le_trans ?_ (mul_le_mul exp_one_gt_d9.le
      (add_one_le_exp 0.2) (by norm_num) (exp_pos _).le))
    norm_num
  unfold L
  rw [log_mul (by norm_num) hY.ne',log_div (by positivity) pi_pos.ne',
    log_mul (by norm_num) (by positivity),log_exp]
  constructor <;> linarith

theorem Envelope.strip (h : Envelope F) (hb : 0.5 < B) : F B ≤ log (2*B)/2 := by
  have hp : 0 < B := by linarith
  rcases le_total 0.62 B with ht | ht
  · exact (h.mid B ht).trans (strip_compare hp).1
  have hh := log_minor (show 0 < 2*B by positivity) one_pos
  rw [log_one] at hh
  have he : 2*B-1 ≤ 2*(1-1/(2*B)) := by
    have hi : 1/(2*B) ≤ 1-(2*B-1)/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith only [h.line B hb ht,hb,he,hh]

theorem costH (hm : 2 ≤ M) (hh : 0 < H) : log (8*H)/2 - M*H ≤ -0.15 := by
  have he := log_le_sub_one_of_pos (show 0 < 4*H by positivity)
  rw [show 8*H=2*(4*H) by ring,log_mul (by norm_num) (by positivity)]
  linarith only [he,log_two_lt_d9,mul_le_mul_of_nonneg_right hm hh.le]

theorem last_large (h : Envelope F) (hm : 2 ≤ M) (hb : 0 ≤ B)
    (hc : 0.5 < C) (hh : C ≤ 4*H) (hp : B*C ≤ 4*H*Y) :
    F B + F C - M*H ≤ 0 ∨
      (0 < Y ∧ F B + F C - M*H ≤ L Y - 0.023 ∧
        F B + F C - M*H ≤ log (2*Y)/2) := by
  have hH : 0 < H := by linarith
  have hC : 0 < C := by linarith
  rcases le_or_gt B 0.5 with ht | ht
  · left
    have h₁ := log_le_log (show 0 < 2*C by positivity) (show 2*C ≤ 8*H by linarith)
    linarith only [h.small B hb ht,h.strip hc,costH hm hH,h₁]
  have hB : 0 < B := by linarith
  have hy : 0 < Y := pos_of_mul_pos_right ((mul_pos hB hC).trans_le hp) (by positivity)
  have he := log_le_log (show 0 < 2*B*(2*C) by positivity)
    (show 2*B*(2*C) ≤ 8*H*(2*Y) by linarith)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity : 8*H ≠ 0)
    (by positivity)] at he
  have hh' : F B + F C - M*H ≤ log (2*Y)/2 - 0.15 := by
    linarith only [he,h.strip ht,h.strip hc,costH hm hH]
  exact Or.inr ⟨hy,by linarith [(strip_compare hy).2],by linarith⟩

theorem last_bound (h : Envelope F) (hm : 2 ≤ M) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hH : 0 ≤ H) (hby : B ≤ Y+H)
    (hh : C ≤ 4*H) (hp : B*C ≤ 4*H*Y) :
    F B + F C - M*H ≤ log (2*max Y 0.5)/2 := by
  let t := max Y 0.5
  have ht : 0.5 ≤ t := le_max_right _ _
  have ht' : Y ≤ t := le_max_left _ _
  have ht₀ : 0 < t := by linarith
  have he : 0 ≤ log (2*t) := log_nonneg (by linarith)
  change _ ≤ log (2*t)/2
  rcases le_or_gt C 0.5 with hc' | hc'
  · have hm' := mul_le_mul_of_nonneg_right hm hH
    have hf := h.small C hc hc'
    rcases le_or_gt B 0.5 with hb' | hb'
    · linarith [h.small B hb hb']
    have hB : 0 < B := by linarith
    have h₁ := log_minor ht₀ hB
    have h₂ : B/t ≤ 1+2*H := by rw [div_le_iff₀ ht₀]; nlinarith
    have h₃ := h.strip hb'
    rw [log_mul (by norm_num) hB.ne'] at h₃
    rw [log_mul (by norm_num) ht₀.ne']
    linarith
  · rcases last_large h hm hb hc' hh hp with h₁ | ⟨hy,_,h₁⟩
    · linarith
    exact h₁.trans (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (by linarith)) (by norm_num))

end Quantitative.Angle
#print axioms Quantitative.Angle.Envelope.strip
#print axioms Quantitative.Angle.last_large
#print axioms Quantitative.Angle.last_bound

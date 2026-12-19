import StrongEarlyValue
import StrongTestRadius

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem rises {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivWithinAt f a (Ioi 0) 0) (ha : 0 < a) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, f 0 < f y := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  have hp : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  filter_upwards [hp,hd.eventually (lt_mem_nhds ha)] with y hy hh
  rwa [slope_def_field,sub_zero,lt_div_iff₀ hy,zero_mul,sub_pos] at hh

theorem value_zero {δ : ℝ} (hd : 0 < δ) :
    value (test δ) (radius δ) 0 = peak (1+4*δ) := by
  rw [value_eq (by norm_num),radius_zero,axisH_zero,axisZ_zero,shift_identity (by positivity),
    peak,show 2*(1+4*δ)/π*(π/2) = 1+4*δ by field_simp]
  ring

theorem value_diff {δ : ℝ} (hd : 0 < δ) {T : ℝ → ℝ} {D : ℝ}
    (ht : HasDerivWithinAt T D (Ioi 0) 0) (h₀ : T 0 = 1+4*δ) :
    HasDerivWithinAt (value (test δ) T) (D/(1+4*δ)-D) (Ioi 0) 0 := by
  have hp : 0 < T 0 := by rw [h₀]; positivity
  have hl := ((ht.log hp.ne').const_add 1).sub_const (log (π/2))
  have hi := (hasDerivAt_id' (0:ℝ)).hasDerivWithinAt (s := Ioi 0)
  have he := ((hl.add axisH_deriv.hasDerivWithinAt).add
    ((hi.const_mul δ).mul (hi.sub_const 2))).sub
    (((ht.const_mul 2).div_const π).mul
      (axisZ_deriv (y := 0) (by norm_num)).hasDerivWithinAt)
  have hh (y : ℝ) (hy : |y| < 2) (hx : 0 < T y) :
      value (test δ) T y = 1+log (T y)-log (π/2)+axisH y+
        δ*y*(y-2)-(2*T y/π)*axisZ y := by
    rw [value_eq hy,← shift_identity hx,add_sub_cancel_right]
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, |y| < 2 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds
      (by norm_num : |(0:ℝ)| < 2))).filter_mono nhdsWithin_le_nhds
  have hq := he.congr_of_eventuallyEq (f₁ := value (test δ) T)
    (by filter_upwards [hev,ht.continuousWithinAt.eventually (lt_mem_nhds hp)] with y hy hx
        exact hh y hy hx)
    (hh 0 (by norm_num) hp)
  convert hq using 1
  simp only [axisZ_zero,speed_zero,h₀]
  field_simp
  ring

theorem test_gain {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, radius δ y < 1+4*δ ∧
      peak (1+4*δ) < value (test δ) (radius δ) y := by
  have hn : δ*(-4+π^2/3) < 0 := mul_neg_of_pos_of_neg hd
    (by linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2])
  have hg := value_diff hd (radius_diff δ) (radius_zero δ)
  have hh : 0 < δ*(-4+π^2/3)/(1+4*δ)-δ*(-4+π^2/3) := by
    rw [sub_pos,lt_div_iff₀ (by positivity)]
    linarith only [mul_neg_of_neg_of_pos hn hd]
  filter_upwards [rises hg hh,rises (radius_diff δ).neg (neg_pos.mpr hn)] with y hy hx
  rw [value_zero hd] at hy
  simp only [Pi.neg_apply,neg_lt_neg_iff,radius_zero] at hx
  exact ⟨hx,hy⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.test_gain

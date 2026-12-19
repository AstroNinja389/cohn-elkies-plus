import StrongCentralCurve
import StrongCurve

/-! A single tangent bound for the tails of both families.
Here T is squared radius in units of d/π². -/
noncomputable section
open Real
namespace Quantitative.Tail

def u (s : ℝ) := 2*(curve s).re/π
def peak (v : ℝ) := 1+log v-v

theorem u_pos (s : ℝ) : 0 < u s := div_pos (mul_pos two_pos (curve_pos s)) pi_pos

theorem peak_nonpos {v : ℝ} (hv : 0 < v) : peak v ≤ 0 := by
  unfold peak
  linarith only [log_le_sub_one_of_pos hv]

theorem tangent {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    peak v ≤ peak a+(1-a)*(v/a-1) := by
  have he := log_le_sub_one_of_pos (div_pos hv ha)
  rw [log_div hv.ne' ha.ne'] at he
  unfold peak
  linarith only [he,show a*(v/a)=v by field_simp]

theorem tangent_tail {T δ : ℝ} (hδ : 0 < δ) (ht : 1+4*δ ≤ T) (s : ℝ) :
    peak (T*u s) - δ*s^2 ≤ peak (1+4*δ)-0.176*δ*s^2 := by
  have ha : 0 < 1+4*δ := by positivity
  have hv := u_pos s
  have hh : u s ≤ T*u s/(1+4*δ) := by
    rw [le_div_iff₀ ha,mul_comm]
    exact mul_le_mul_of_nonneg_right ht hv.le
  have hu : 1-u s ≤ 0.206*s^2 := Central.curve_cubic s
  have he := mul_le_mul_of_nonneg_left (show 1-T*u s/(1+4*δ) ≤ 0.206*s^2 by linarith)
    hδ.le
  linarith only [he,tangent (mul_pos (ha.trans_le ht) hv) ha]

theorem radial_log {b : ℝ} (hb : 0 < b) (s : ℝ) :
    -log (u s) ≤ log (π/b) + b*(1+s^2)-1 := by
  have hi := (curve_re_bounds s).2
  have he : (u s)⁻¹ ≤ π/b * (b*(1+s^2)) := by
    rw [inv_le_iff_one_le_mul₀ (u_pos _)]
    unfold u
    field_simp
    linarith
  have hh := log_le_log (inv_pos.mpr (u_pos s)) he
  rw [log_inv,log_mul (by positivity) (by positivity)] at hh
  linarith only [hh,log_le_sub_one_of_pos (show 0 < b*(1+s^2) by positivity)]

theorem far {T b : ℝ} (ht : 0 < T) (hb : 0 < b) (s : ℝ) :
    peak (T*u s) - b*s^2 ≤ 2+log (π/b)+b-log T := by
  have hv := u_pos s
  have hh := log_le_sub_one_of_pos (show 0 < T*u s/2 by positivity)
  rw [log_div (by positivity) (by norm_num),log_mul ht.ne' hv.ne'] at hh
  rw [peak,log_mul ht.ne' hv.ne']
  linarith only [hh,radial_log hb s,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end Quantitative.Tail
#print axioms Quantitative.Tail.tangent_tail
#print axioms Quantitative.Tail.far

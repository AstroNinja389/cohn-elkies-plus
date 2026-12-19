import StrongAxisSlope
import StrongTestGain

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem radius_cont (δ : ℝ) : ContinuousOn (radius δ) (Icc 0 2) := by
  refine continuousOn_const.mul (axisR_cont.add (ContinuousOn.div ?_ dz_cont ?_))
  · exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  intro y hy
  exact ne_of_lt ((dz_bound hy).trans_lt (by norm_num))

theorem radius_two {δ : ℝ} (hd : 0 < δ) : radius δ 2 ≤ 0 := by
  have hn := dz_bound (y := 2) (by norm_num)
  rw [radius,axisR_two,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonneg_of_nonpos (by positivity) (show dz 2 ≤ 0 by linarith))

theorem radius_cut {δ : ℝ} (hu : δ ≤ 1e-10) : radius δ 0.002 ≤ threshold := by
  have hh := (abs_le.mp (r_axis (y := 0.002) (by norm_num) (by norm_num))).2
  have hn := (speed_near (y := 0.002) (by norm_num)).2
  have ht : 2*δ*(0.002-1)/speed 0.002 ≤ 3e-10 := by
    rw [div_le_iff_of_neg (by linarith : speed 0.002 < 0)]
    linarith
  have hx : axisR 0.002 + 2*δ*(0.002-1)/speed 0.002 ≤ 2/π-5e-7 := by
    unfold axisR
    linarith only [ht,hh,pi_gt_d6]
  rw [radius_local (by norm_num),threshold]
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ π/2)).trans ?_
  rw [mul_sub,show π/2*(2/π) = 1 by field_simp]
  linarith [pi_gt_d6]

end Quantitative.Saddle
#print axioms Quantitative.Saddle.radius_cont
#print axioms Quantitative.Saddle.radius_cut
#print axioms Quantitative.Saddle.radius_two

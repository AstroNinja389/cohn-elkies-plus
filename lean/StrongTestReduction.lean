import StrongTestCut

noncomputable section
open Real Set Filter Topology Quantitative.Central Quantitative.Tail
namespace Quantitative.Saddle

theorem value_cont {δ y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (ht : 0 < radius δ y) :
    ContinuousAt (value (test δ) (radius δ)) y := by
  have hr := (radius_cont δ).continuousAt
    (Icc_mem_nhds hy.1 hy.2)
  have hs : |y| < 2 := by rw [abs_of_pos hy.1]; exact hy.2
  have hh : ContinuousAt axisH y := Complex.continuous_re.continuousAt.comp
    ((H_deriv (axis_strip hs)).continuousAt.comp axis_cont.continuousAt)
  have hz := (axisZ_deriv hs).continuousAt
  have hu : ContinuousAt (fun x => 2*radius δ x/π) y :=
    (continuousAt_const.mul hr).div_const _
  have hn : 2*radius δ y/π ≠ 0 := by positivity
  have hw : ContinuousAt (fun x => weightShift (radius δ x)) y :=
    continuousAt_const.add (hu.log hn)
  have hp : ContinuousAt (fun x : ℝ => δ*x*(x-2)) y := by fun_prop
  refine (((hw.add hh).add hp).sub (hu.mul hz)).congr ?_
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with x hx
  exact (value_eq hx).symm

theorem test_data {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1e-10) {p : Bounds}
    (hs : ∀ y ∈ Icc (0:ℝ) 2, 0 ≤ radius δ y →
      Peak p (phase (test δ) (radius δ y) (-y)) (phase (test δ) (radius δ y) (-y) 0).re) :
    TestData δ threshold p (radius δ) := by
  have he : threshold < 1+4*δ := by unfold threshold; linarith
  exact ⟨hd,threshold_pos,he,lt_of_lt_of_le (by norm_num)
    (peak_lower he.le (by linarith)),radius_cont δ,radius_zero δ,radius_two hd,radius_cut hu,
    hs,early_value hd hu _,fun _ hy ht => value_cont hy ht,test_gain hd⟩

end Quantitative.Saddle
#print axioms Quantitative.Saddle.test_data

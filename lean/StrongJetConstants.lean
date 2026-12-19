import StrongJetPanel
import StrongBoxChecks

noncomputable section
open Real Quantitative.Central Quantitative.Rectangle Quantitative.FourPoint
namespace Quantitative.Model
open Jet

theorem j1 (z : ℝ) : (exact 1).Tracks z 1 := by simpa using exact_ok 1 z
theorem j2 (z : ℝ) : (exact 2).Tracks z 2 := by simpa using exact_ok 2 z
theorem j3 (z : ℝ) : (exact 3).Tracks z 3 := by simpa using exact_ok 3 z
theorem j4 (z : ℝ) : (exact 4).Tracks z 4 := by simpa using exact_ok 4 z
theorem j8 (z : ℝ) : (exact 8).Tracks z 8 := by simpa using exact_ok 8 z
theorem j16 (z : ℝ) : (exact 16).Tracks z 16 := by simpa using exact_ok 16 z
theorem j104 (z : ℝ) : (exact 104).Tracks z 104 := by simpa using exact_ok 104 z
theorem j500 (z : ℝ) : (exact 500).Tracks z 500 := by simpa using exact_ok 500 z
theorem j607 (z : ℝ) : (exact 607).Tracks z 607 := by simpa using exact_ok 607 z
theorem j2495 (z : ℝ) : (exact 2495).Tracks z 2495 := by simpa using exact_ok 2495 z
theorem jr1 (z : ℝ) : (rational 1 1000000).Tracks z 1e-6 := by
  convert rational_ok z 1 (by decide : (0:ℤ) < 1000000) using 1
  norm_num
theorem jr44 (z : ℝ) : (rational 44 10).Tracks z 4.4 := by
  convert rational_ok z 44 (by decide : (0:ℤ) < 10) using 1
  norm_num
theorem jr75 (z : ℝ) : (rational 75 100).Tracks z 0.75 := by
  convert rational_ok z 75 (by decide : (0:ℤ) < 100) using 1
  norm_num
theorem jr14 (z : ℝ) : (rational 14 100).Tracks z 0.14 := by
  convert rational_ok z 14 (by decide : (0:ℤ) < 100) using 1
  norm_num
theorem jr16 (z : ℝ) : (rational 16 10).Tracks z 1.6 := by
  convert rational_ok z 16 (by decide : (0:ℤ) < 10) using 1
  norm_num

theorem pi_ok (z : ℝ) : piJ.Tracks z π := by
  intro _
  norm_num [piJ,raw,poly,B,abs_le]
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]

theorem sine_ok (z : ℝ) : sineJ.Tracks z (√2/2) := by
  intro _
  norm_num [sineJ,raw,poly,B,abs_le]
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he := sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

theorem u_ok (z : ℝ) : sineJ.Tracks z (u (1/2)) := by
  rw [u,K,show π/2*(1/2) = π/4 by ring,sin_pi_div_four]
  exact sine_ok z

theorem v_ok (z : ℝ) : sineJ.Tracks z (v (1/2)) := by
  rw [v,K,show π/2*(1/2) = π/4 by ring,cos_pi_div_four]
  exact sine_ok z

theorem K_ok {z : ℝ} (hz : |z| ≤ 1) : KJ.Tracks z K := (pi_ok z).div (j2 z) hz
theorem half_ok {z : ℝ} (hz : |z| ≤ 1) : halfJ.Tracks z (1/2) := (j1 z).div (j2 z) hz

end Quantitative.Model
#print axioms Quantitative.Model.sine_ok
#print axioms Quantitative.Model.K_ok

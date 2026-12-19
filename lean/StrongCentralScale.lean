import StrongArcLoss

noncomputable section
open Real
namespace Quantitative.Central

def C := π^2/96
def q := 2*C
def J : ℝ := 1.006e-7
def scale := √(J/C)
def height := J*scale
def β : ℝ := 5e-10
def γ : ℝ := 1e-17

theorem C_bounds : 0.102808 ≤ C ∧ C ≤ 0.102809 := by
  unfold C
  have hp := Real.pi_gt_d6
  have hq := Real.pi_lt_d6
  constructor <;> nlinarith

theorem q_bounds : 0 ≤ q ∧ q ≤ 0.206 := by
  unfold q
  constructor <;> linarith [C_bounds.1,C_bounds.2]

theorem scale_bounds : 0.000989 ≤ scale ∧ scale ≤ 0.000990 := by
  have hc : 0 < C := by linarith [C_bounds.1]
  have hj : 0 < J := by norm_num [J]
  unfold scale
  rw [le_sqrt (by norm_num) (by positivity),sqrt_le_iff,le_div_iff₀ hc,div_le_iff₀ hc]
  unfold J
  exact ⟨by linarith [C_bounds.2],by norm_num,by linarith [C_bounds.1]⟩

theorem scale_pos : 0 < scale := by linarith [scale_bounds.1]

theorem height_eq : C*scale^3 = height := by
  have hc : 0 < C := by linarith [C_bounds.1]
  have hj : 0 < J := by norm_num [J]
  rw [height,pow_succ,← mul_assoc,scale,sq_sqrt (by positivity),mul_div_cancel₀ _ hc.ne']

theorem height_bounds : 9.951e-11 ≤ height ∧ height ≤ 9.952e-11 := by
  have he : height^2*C = J^3 := by
    have hc : 0 < C := by linarith [C_bounds.1]
    have hj : 0 < J := by norm_num [J]
    rw [height,mul_pow,scale,sq_sqrt (by positivity)]
    field_simp
  have hp : 0 < height := by unfold height J; have := scale_pos; positivity
  have hl := mul_le_mul_of_nonneg_left C_bounds.1 (sq_nonneg height)
  have hu := mul_le_mul_of_nonneg_left C_bounds.2 (sq_nonneg height)
  unfold J at he
  constructor <;> nlinarith

end Quantitative.Central
#print axioms Quantitative.Central.scale_bounds
#print axioms Quantitative.Central.height_eq
#print axioms Quantitative.Central.height_bounds

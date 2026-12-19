import StrongLambertEndpoint

noncomputable section
open Real Set
namespace Quantitative.Lambert

theorem small_0 : small 2 ≤ 0.018316 := by
  apply small_test (d := 0) 4 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem start_0 : Endpoint 2 0.61 4.1 := by
  apply endpoint_test (by norm_num) small_0 <;> norm_num [bound,lead,rest,q]

theorem small_1 : small 3.2 ≤ 0.001662 := by
  apply small_test (d := 0.4) 6 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem start_1 : Endpoint 3.2 0.83 2.3 := by
  apply endpoint_test (by norm_num) small_1 <;> norm_num [bound,lead,rest,q]

theorem small_2 : small 4.04 ≤ 0.0003097 := by
  apply small_test (d := 0.08) 8 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem start_2 : Endpoint 4.04 1.02 2.08 := by
  apply endpoint_test (by norm_num) small_2 <;> norm_num [bound,lead,rest,q]

theorem small_range {P : ℝ} (hp : 2 ≤ P) : small P ≤ 0.0184 := by
  have he : small P ≤ small 2 := exp_le_exp.mpr (by linarith)
  linarith [small_0]

end Quantitative.Lambert
#print axioms Quantitative.Lambert.start_0
#print axioms Quantitative.Lambert.start_1
#print axioms Quantitative.Lambert.start_2

import StrongLambertDegree

noncomputable section
open Real Finset Filter Topology
namespace Quantitative.Lambert

def edge (a : ℝ) := 2*√(a*(1+a))/(1+2*a)

theorem speed_degree {t : ℝ} (ht : 0 < t) : edge (degree t) = speed t := by
  have hp := degree_pos ht
  have hh := cosh_pos t
  have hn := node_degree ht
  have hs : (1+2*degree t)^2 = 1+4*node t := by rw [← hn]; ring
  have he : 4*node t*cosh t^2 = 1+4*node t := by
    rw [node,cosh_sq]
    field_simp
  unfold edge speed
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),hn]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

end Quantitative.Lambert
#print axioms Quantitative.Lambert.speed_degree

import StrongZonalAtoms

noncomputable section
open Real Finset
open scoped ContDiff
namespace Quantitative.Zonal
variable {n : ℕ}

namespace Form
variable (p q : Form n) (x y z : Vec n)

theorem sub_grad : (p.sub q).gradDot x y z = p.gradDot x y z-q.gradDot x y z := by
  simp [sub,gradDot,sub_mul,sum_sub_distrib]

theorem scale_grad (a : ℝ) : (scale a p).gradDot x y z = a*p.gradDot x y z := by
  simp [scale,gradDot,mul_sum,mul_assoc]

theorem mul_grad : (p.mul q).gradDot x y z =
    p.gradDot x y z*q.val x y+p.val x y*q.gradDot x y z := by
  simp only [gradDot,mul,sum_mul,mul_sum,add_mul,sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem sub_trace : (p.sub q).trace x y = p.trace x y-q.trace x y := by
  simp [trace,sub,sum_sub_distrib]

theorem scale_trace (a : ℝ) : (scale a p).trace x y = a*p.trace x y := by
  simp [trace,scale,mul_sum]

theorem inner_grad : (innerF n).gradDot x y z = prod y z := rfl
theorem radii_grad : (radii n).gradDot x y z = 2*prod x z*len y := by
  simp only [gradDot,radii,prod,mul_sum,sum_mul]
  apply sum_congr rfl
  intros
  ring

theorem inner_trace : ((innerF n).mul p).trace x y =
    n*p.val x y+p.gradDot y x y+p.gradDot x y x+prod x y*p.trace x y := by
  simp only [trace,mul,innerF,gradDot,sum_add_distrib,one_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  simp only [add_assoc,mul_comm]

theorem radii_trace : ((radii n).mul p).trace x y =
    4*prod x y*p.val x y+2*len y*p.gradDot y x x+2*len x*p.gradDot x y y+
      len x*len y*p.trace x y := by
  simp only [trace,mul,radii,gradDot,prod,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

end Form
end Quantitative.Zonal
#print axioms Quantitative.Zonal.Form.radii_trace
#print axioms Quantitative.Zonal.Form.inner_trace

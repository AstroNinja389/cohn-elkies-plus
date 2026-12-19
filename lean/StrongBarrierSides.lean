import StrongBarrierAnalytic

noncomputable section
open Real Set
open scoped Complex
namespace Quantitative.Rectangle

def line (u v s : ℝ) := u-v*s
def exponent (u v s y : ℝ) := fromEdges s y - 2*y*line u v s
def modifier (u v : ℝ) (z : ℂ) :=
  comparison z - Complex.I*(2*u*z-v*z^2)

theorem modifier_re {z : ℂ} (hz : z ∈ box) (u v : ℝ) :
    (modifier u v z).re = exponent u v z.re (-z.im) := by
  rw [modifier,Complex.sub_re,comparison_re hz]
  unfold exponent line
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.sub_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,pow_two]
  ring

theorem modifier_diff {z : ℂ} (hz : z ∈ box) (u v : ℝ) :
    DifferentiableAt ℂ (modifier u v) z := by
  exact (comparison_diff hz).sub (by fun_prop)

variable {s y u v : ℝ}

theorem left_nn (hs : 3.64 ≤ s) (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    0 ≤ barrier 9435 675 (exp (-6.283*(s-3.64))) y :=
  barrier_pos (by norm_num) (by norm_num) (exp_pos _).le (exp_le_one_iff.mpr (by linarith)) hy hu

theorem right_nn (hs : s ≤ 6.25) (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    0 ≤ barrier 3200 0 (exp (-6.283*(6.25-s))) y :=
  barrier_pos (by norm_num) le_rfl (exp_pos _).le (exp_le_one_iff.mpr (by linarith)) hy hu

theorem edges_nn (hs : s ∈ Icc 3.64 6.25) (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    0 ≤ fromEdges s y :=
  add_nonneg (left_nn hs.1 hy hu) (right_nn hs.2 hy hu)

theorem edge_left (ht : line u v 3.64 ≤ 675) (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    500000*y^2/3.64^2 ≤ exponent u v 3.64 y := by
  have ht' : 500000*y^2/3.64^2 ≤ 9435*(2*y)^2 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [sq_nonneg y]
  refine ht'.trans ?_
  unfold exponent fromEdges
  rw [sub_self,mul_zero,exp_zero]
  linarith only [barrier_edge (show (0:ℝ) ≤ 9435 by norm_num) (by norm_num : (0:ℝ) ≤ 675) hy hu,
    right_nn (by norm_num : (3.64:ℝ) ≤ 6.25) hy hu,mul_le_mul_of_nonneg_left ht hy]

theorem edge_right (ht : line u v 6.25 ≤ 0) (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    500000*y^2/6.25^2 ≤ exponent u v 6.25 y := by
  rw [show 500000*y^2/6.25^2 = 3200*(2*y)^2 by ring]
  unfold exponent fromEdges
  rw [sub_self,mul_zero,exp_zero]
  linarith only [barrier_edge (show (0:ℝ) ≤ 3200 by norm_num) le_rfl hy hu,
    left_nn (by norm_num : (3.64:ℝ) ≤ 6.25) hy hu,mul_le_mul_of_nonneg_left ht hy]

end Quantitative.Rectangle
#print axioms Quantitative.Rectangle.modifier_re
#print axioms Quantitative.Rectangle.modifier_diff
#print axioms Quantitative.Rectangle.edge_left
#print axioms Quantitative.Rectangle.edge_right

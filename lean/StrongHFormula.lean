import StrongClosedStrip

noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

theorem tanh_deriv {x : ℂ} (hx : |x.im| < π/2) :
    HasDerivAt Complex.tanh (1/(Complex.cosh x)^2) x := by
  have hc : Complex.cosh x ≠ 0 := fun h => by simpa [h] using cosh_pos hx
  have hh := (Complex.hasDerivAt_sinh x).fun_div (Complex.hasDerivAt_cosh x) hc
  simp only [← Complex.tanh_eq_sinh_div_cosh,← pow_two,Complex.cosh_sq_sub_sinh_sq] at hh
  exact hh

def h (w : ℂ) := 1-I*w/2

theorem H_formula {w : ℂ} (hw : w ∈ strip) (hn : w ≠ 0) :
    deriv H w = 2*k*h w / Complex.sinh (2*(k*w))-1/w := by
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast k_pos.ne'
  have hu := kw_im hw
  have hc : Complex.cosh (k*w) ≠ 0 := fun h => by simpa [h] using cosh_pos hu
  have hs := sinh_ne hu (mul_ne_zero hk hn)
  have he : HasDerivAt (fun z : ℂ => k*z) (k:ℂ) w := by
    simpa using (hasDerivAt_id' w).const_mul (k:ℂ)
  have ht := (tanh_deriv hu).comp w he
  have hd := (((hasDerivAt_const w (2:ℂ)).fun_div (hasDerivAt_id' w) hn).sub_const I).fun_mul ht
  have hz : Z =ᶠ[𝓝 w] (fun z : ℂ => (2/z-I)*Complex.tanh (k*z)) := by
    filter_upwards [eventually_ne_nhds hn] with z h using Z_explicit h
  have hr : r w = w*Complex.cosh (k*w)/(2*Complex.sinh (k*w)) := by
    rw [r,F,ite_eq_right (mul_ne_zero hk hn),Complex.ofReal_div,Complex.ofReal_ofNat]
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have h₁ : (k:ℂ) = π/4 := by unfold k; push_cast; rfl
    field_simp
    linear_combination 4*h₁
  rw [(H_deriv hw).deriv,(hd.congr_of_eventuallyEq hz).deriv,hr]
  simp only [Function.comp_apply,Complex.tanh_eq_sinh_div_cosh]
  rw [two_mul ((k:ℂ)*w),Complex.sinh_add,mul_comm (Complex.cosh _) (Complex.sinh _),
    ← two_mul]
  unfold h
  generalize Complex.cosh (k*w) = b at hc ⊢
  generalize Complex.sinh (k*w) = a at hs ⊢
  field_simp [hc,hs]
  ring

end Quantitative.Central
#print axioms Quantitative.Central.H_formula

import StrongZPoles

noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def shift (w : ℂ) := w*I/4
def height (n : ℕ) : ℝ := 4*(n+1)
def rTerm (w : ℂ) (n : ℕ) : ℂ := w^2/(w^2+(height n:ℂ)^2)

theorem shift_mem {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    shift (line y s) ∈ Complex.integerComplement := by
  rintro ⟨n,hn⟩
  have he := congrArg Complex.re hn
  simp [shift,line_eq,axis_im] at he
  have h₀ : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith [hy.1])
  have h₁ : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith [hy.2])
  omega

theorem cot_product {w : ℂ} (hn : w ≠ 0) :
    shift w*(π*Complex.cot (π*shift w)) = F (k*w) := by
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast k_pos.ne'
  rw [← mul_assoc,mul_comm (shift w),show (π:ℂ)*shift w = (k*w)*I by
    unfold shift k; push_cast; ring,Complex.cot,Complex.cos_mul_I,Complex.sin_mul_I,
    F,ite_eq_right (mul_ne_zero hk hn),← mul_div_assoc,
    mul_right_comm ((k:ℂ)*w),mul_div_mul_right _ _ Complex.I_ne_zero]

theorem rTerm_eq {w : ℂ} (hw : shift w ∈ Complex.integerComplement) (n : ℕ) :
    shift w*cotTerm (shift w) n = 2*rTerm w n := by
  have he : (shift w+(n+1))*(shift w-(n+1)) = -(w^2+(height n:ℂ)^2)/16 := by
    unfold shift height
    push_cast
    linear_combination w^2/16 * Complex.I_sq
  rw [cotTerm_identity hw,he,rTerm,div_div_eq_mul_div,div_neg]
  unfold shift
  ring_nf
  simp [Complex.I_sq]

theorem r_limit {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 2) (s : ℝ) :
    Tendsto (fun n => (↑(2/π:ℝ):ℂ) + ↑(4/π:ℝ) *
      ∑ j ∈ Finset.range n, rTerm (line y s) j) atTop (𝓝 (r (line y s))) := by
  let w := line y s
  have hw : shift w ∈ Complex.integerComplement := shift_mem hy s
  have hn : w ≠ 0 := fun h => hw ⟨0,by simp [h,shift]⟩
  have hx : shift w ≠ 0 := fun h => hw ⟨0,by simp [h]⟩
  have ht := ((tendsto_logDeriv_euler_cot_sub hw).const_mul (shift w)).const_mul (↑(2/π:ℝ):ℂ)
  have he := ht.const_add (↑(2/π:ℝ):ℂ)
  rw [mul_sub,cot_product hn,mul_one_div,div_self hx] at he
  simp_rw [Finset.mul_sum,rTerm_eq hw,← Finset.mul_sum] at he
  rw [show (↑(2/π:ℝ):ℂ) + ↑(2/π:ℝ)*(F (k*w)-1) = r w by unfold r; ring] at he
  simpa only [← mul_assoc,show (↑(2/π:ℝ):ℂ)*2 = ↑(4/π:ℝ) by push_cast; ring] using he

end Quantitative.Saddle
#print axioms Quantitative.Saddle.r_limit

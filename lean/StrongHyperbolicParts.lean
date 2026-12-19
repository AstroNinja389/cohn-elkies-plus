import StrongOpenStrip

noncomputable section
open Real
open Complex (I)
open scoped ComplexConjugate
namespace Quantitative.Central

def denominator (x : ℂ) := 2*Complex.normSq (Complex.cosh x)

theorem denom_pos {x : ℂ} (hx : |x.im| < π/2) : 0 < denominator x := by
  have hn : Complex.cosh x ≠ 0 := fun h => by simpa [h] using cosh_pos hx
  exact mul_pos two_pos (Complex.normSq_pos.mpr hn)

theorem tanh_parts {x : ℂ} (hx : |x.im| < π/2) :
    (Complex.tanh x).re = sinh (2*x.re)/denominator x ∧
    (Complex.tanh x).im = sin (2*x.im)/denominator x := by
  have hn : Complex.cosh x ≠ 0 := fun h => by simpa [h] using cosh_pos hx
  have hc : conj (Complex.cosh x) ≠ 0 := by simpa using hn
  have he : (↑(sinh (2*x.re)):ℂ) + ↑(sin (2*x.im))*I =
      2*Complex.sinh x*conj (Complex.cosh x) := by
    rw [Complex.ofReal_sinh,Complex.ofReal_sin,← Complex.sinh_mul_I,← Complex.add_conj,
      ← Complex.sub_conj,Complex.sinh_add,Complex.sinh_sub,Complex.cosh_conj]
    ring
  have ht : Complex.tanh x = ((↑(sinh (2*x.re)):ℂ)+↑(sin (2*x.im))*I)/↑(denominator x) := by
    rw [Complex.tanh_eq_sinh_div_cosh,he,denominator,Complex.ofReal_mul,← Complex.mul_conj,
      Complex.ofReal_ofNat]
    field_simp
  rw [ht,Complex.div_ofReal_re,Complex.div_ofReal_im]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,zero_add,and_self]

theorem denom_eq (x : ℂ) : denominator x = cosh (2*x.re)+cos (2*x.im) := by
  apply Complex.ofReal_injective
  rw [denominator,Complex.ofReal_mul,← Complex.mul_conj,Complex.ofReal_ofNat,Complex.ofReal_add,
    Complex.ofReal_cosh,Complex.ofReal_cos,← Complex.cosh_mul_I,← Complex.add_conj,
    ← Complex.sub_conj,Complex.cosh_add,Complex.cosh_sub,Complex.cosh_conj]
  ring

theorem real_Z {w : ℂ} (hw : w ∈ strip) (hn : w ≠ 0) :
    (Z w).re = (2*w.re*sinh (2*(k*w.re)) +
      (2*w.im+Complex.normSq w)*sin (2*(k*w.im))) /
      (Complex.normSq w*denominator (k*w)) := by
  obtain ⟨hr,hi⟩ := tanh_parts (kw_im hw)
  have hd := denom_pos (kw_im hw)
  have hp := Complex.normSq_pos.mpr hn
  rw [Z_explicit hn,Complex.mul_re,hr,hi,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im]
  norm_num
  field_simp
  ring

end Quantitative.Central
#print axioms Quantitative.Central.tanh_parts
#print axioms Quantitative.Central.denom_eq
#print axioms Quantitative.Central.real_Z

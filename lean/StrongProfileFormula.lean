import StrongFourierFamily
import StrongWindows
import StrongTailTangent

noncomputable section
open Real MeasureTheory Quantitative.Central
namespace Quantitative.Tail

def shape (d : ℕ) (r : ℝ) := π^2*r^2/d
def normalizer (d : ℕ) := exp ((d/2:ℝ)*(log (d/(2*π))-1))
def cost (P : ℂ → ℂ) (T s : ℝ) := peak (T*u s) + (P (dual s)).re
def weighted (P : ℂ → ℂ) (d : ℕ) (r s : ℝ) :=
  (↑(r^d:ℝ):ℂ)*packet (P ∘ dual) d (r^2) s

variable {P : ℂ → ℂ} {d : ℕ} {r : ℝ}

theorem shape_pos (hd : 0 < d) (hr : 0 < r) : 0 < shape d r := by
  unfold shape; positivity

theorem profile_identity (hP : Potential P) (hd : 0 < d) (r : ℝ) :
    profile (family P) d r = (∫ s, weighted P d r s).re := by
  unfold weighted
  rw [profile,hP.fourier hd (sq_nonneg _),integral_const_mul,Complex.re_ofReal_mul]

theorem log_term (hd : 0 < d) (hr : 0 < r) (s : ℝ) :
    log (shape d r*u s) = log (2*π) + 2*log r + log (curve s).re-log d := by
  have he : shape d r*u s = 2*π*r^2*(curve s).re/d := by
    unfold shape u
    field_simp
  rw [he,log_div (by have := curve_pos s; positivity) (by positivity),
    log_mul (by positivity) (curve_pos s).ne',log_mul (by positivity) (by positivity),
    log_pow]
  norm_num

theorem weighted_norm (P : ℂ → ℂ) (hd : 0 < d) (hr : 0 < r) (s : ℝ) :
    ‖weighted P d r s‖ = normalizer d * exp ((d/2:ℝ)*cost P (shape d r) s) := by
  have he : r^d = exp ((d:ℝ)*log r) := by rw [Real.exp_natCast_mul,exp_log hr]
  have hu : (d/2:ℝ)*(shape d r*u s) = π*(curve s).re*r^2 := by
    unfold shape u
    field_simp
  rw [weighted,norm_mul,Complex.norm_of_nonneg (by positivity),he,packet,Complex.norm_exp,
    Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re,Complex.re_mul_ofReal,
    Complex.re_ofReal_mul,(upper_eq (real_strip s)).2,(upper_eq (real_strip s)).1,
    Z_line,H_line,Function.comp_apply,normalizer,← exp_add,← exp_add,cost,peak,
    log_term hd hr,log_div (by positivity) (by positivity)]
  congr 1
  linarith only [hu]

end Quantitative.Tail
#print axioms Quantitative.Tail.profile_identity
#print axioms Quantitative.Tail.weighted_norm

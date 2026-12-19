import StrongStripBound
import StrongLineShift

noncomputable section
open Real Set MeasureTheory
namespace Quantitative.Central

structure Potential (P : ℂ → ℂ) : Prop where
  diff : ∀ w ∈ wall, DifferentiableAt ℂ P w
  growth : ∃ K b : ℝ, 0 < b ∧ ∀ w ∈ wall, (P w).re ≤ K - b*w.re^2

def family (P : ℂ → ℂ) : Weight :=
  fun d s => Complex.exp (↑(d/2:ℝ)*(H s+P s))

def packet (P : ℂ → ℂ) (d : ℕ) (x : ℝ) (w : ℂ) :=
  Complex.exp (↑(d/2:ℝ)*(fullH w+P w)-π*fullZ w*x)

theorem real_wall (s : ℝ) : (s:ℂ) ∈ wall := by norm_num [wall]

theorem real_packet (P : ℂ → ℂ) (d : ℕ) (x s : ℝ) :
    packet P d x s = family P d s * Complex.exp (-π*curve s*x) := by
  obtain ⟨hz,hh⟩ := upper_eq (real_strip s)
  rw [packet,hz,hh,Z_line,sub_eq_add_neg,Complex.exp_add,family,neg_mul,neg_mul]

@[simp] theorem weight_packet (P : ℂ → ℂ) (d : ℕ) (s : ℝ) :
    packet P d 0 s = family P d s := by simp [real_packet]

variable {P : ℂ → ℂ} {d : ℕ} {x : ℝ}

theorem Potential.reflect (hP : Potential P) : Potential (P ∘ dual) where
  diff w hw := (hP.diff _ (dual_wall hw)).comp w (dual_deriv w).differentiableAt
  growth := by
    obtain ⟨K,b,hb,h⟩ := hP.growth
    refine ⟨K,b,hb,?_⟩
    intro w hw
    simpa only [Function.comp_apply,dual_re,neg_sq] using h _ (dual_wall hw)

theorem Potential.decay (hP : Potential P) (hd : 0 < d) (hx : 0 ≤ x) :
    Decays (packet P d x) := by
  constructor
  · intro w hw
    obtain ⟨hz,hh,_⟩ := full_diff hw
    exact (((hh.add (hP.diff w hw)).const_mul _).sub ((hz.const_mul _).mul_const _)).cexp
  obtain ⟨K,b,hb,h⟩ := hP.growth
  obtain ⟨L,hl⟩ := H_bounded
  refine ⟨exp ((d/2:ℝ)*(L+K)),(d/2:ℝ)*b,(exp_pos _).le,by positivity,?_⟩
  intro w hw
  rw [packet,Complex.norm_exp,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_mul_ofReal,
    Complex.re_ofReal_mul,Complex.add_re,← exp_add,exp_le_exp]
  have hu := mul_le_mul_of_nonneg_left (add_le_add (hl _ hw) (h _ hw))
    (show (0:ℝ) ≤ d/2 by positivity)
  have he := mul_nonneg (mul_nonneg pi_pos.le (full_diff hw).2.2.le) hx
  linarith only [hu,he]

theorem Potential.gaussian (hP : Potential P) (hd : 0 < d) :
    GaussianWeight (family P) d := by
  have hh := hP.decay hd (show (0:ℝ) ≤ 0 by norm_num)
  obtain ⟨M,b,hM,hb,hm⟩ := hh.bound
  refine ⟨?_,M,b,hM,hb,fun s => ?_⟩
  · have hc := hh.row_cont (t := 0) (by norm_num)
    unfold row at hc
    simp only [Path.xy,Complex.ofReal_zero,zero_mul,add_zero,weight_packet] at hc
    exact hc.measurable
  simpa only [weight_packet,Complex.ofReal_re] using hm _ (real_wall s)

end Quantitative.Central
#print axioms Quantitative.Central.Potential.decay
#print axioms Quantitative.Central.Potential.gaussian

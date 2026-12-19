import StrongStripKernel
import StrongIntervalDerivative

noncomputable section
open Real Set Filter Topology MeasureTheory
open Complex (I)
namespace Quantitative.Central.Kernel

def D (z : ℂ) := I*κ/2 * wave z / (wave z-1)^2

theorem k_deriv {z : ℂ} (h : admissible z) : HasDerivAt k (D z) z := by
  have he : HasDerivAt wave (wave z*κ) z := by
    simpa only [mul_one] using! ((hasDerivAt_id' z).const_mul (κ:ℂ)).cexp
  have hd := ((he.add_const 1).fun_div (he.sub_const 1)
    (sub_ne_zero.mpr (wave_ne h))).const_mul (-I/4)
  convert hd using 1 <;> try rfl
  unfold D
  ring

theorem D_cont {z : ℂ} (h : admissible z) : ContinuousAt D z := by
  have hn := sub_ne_zero.mpr (wave_ne h)
  have hc : Continuous wave := by unfold wave; fun_prop
  unfold D
  fun_prop (disch := exact pow_ne_zero _ hn)

theorem D_norm {z : ℂ} (h : admissible z) : ‖D z‖ = κ/(4*gap z) := by
  rw [D,norm_div,norm_mul,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos κ_pos,show ‖(2:ℂ)‖ = 2 by norm_num,norm_pow,Complex.sq_norm,
    den_eq,wave_norm]
  have hg := (gap_pos h).ne'
  have he := (exp_pos (κ*z.re)).ne'
  field_simp
  ring

def shift (w : ℂ) (t : ℝ) := w-t-I*τ
def regular (w : ℂ) := ∀ t ∈ Icc a b, admissible (shift w t) ∧ admissible (shift w (-t))

theorem shift_re (w : ℂ) (t : ℝ) : (shift w t).re = w.re-t := by simp [shift]
theorem shift_im (w : ℂ) (t : ℝ) : (shift w t).im = w.im-τ := by simp [shift]

theorem regular_wall {w : ℂ} (h : w ∈ wall) : regular w := by
  have hh (t : ℝ) : admissible (shift w t) := by
    right
    rw [shift_im]
    unfold τ
    constructor <;> linarith [h.1,h.2]
  exact fun _ _ => ⟨hh _,hh _⟩

theorem regular_center {w : ℂ} (h : |w.re| < 1) : regular w := by
  intro t ht
  have hh : 4.645 ≤ t := ht.1
  constructor <;> left <;> rw [shift_re] <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

theorem adm_open : IsOpen {z | admissible z} :=
  (isOpen_ne_fun Complex.continuous_re (continuous_const (y := (0:ℝ)))).union
    ((isOpen_lt (continuous_const (y := (-4:ℝ))) Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im (continuous_const (y := (0:ℝ)))))

theorem h_shift (t : ℝ) (w : ℂ) : HasDerivAt (fun z => shift z t) 1 w :=
  ((hasDerivAt_id' w).sub_const (t:ℂ)).sub_const (I*τ)

def both (f : ℂ → ℂ) (w : ℂ) (t : ℝ) := f (shift w t)+f (shift w (-t))

theorem both_cont {f : ℂ → ℂ} (hf : ∀ z, admissible z → ContinuousAt f z)
    {w : ℂ} {t : ℝ} (h : admissible (shift w t) ∧ admissible (shift w (-t))) :
    ContinuousAt (Function.uncurry (both f)) (w,t) :=
  by
    have hc : Continuous (fun p : ℂ × ℝ => shift p.1 p.2) := by unfold shift; fun_prop
    have hd : Continuous (fun p : ℂ × ℝ => shift p.1 (-p.2)) := by unfold shift; fun_prop
    have hh := (hf _ h.1).comp (x := (w,t)) (f := fun p : ℂ × ℝ => shift p.1 p.2) hc.continuousAt
    have hq := (hf _ h.2).comp (x := (w,t)) (f := fun p : ℂ × ℝ => shift p.1 (-p.2)) hd.continuousAt
    exact hh.add hq

theorem both_deriv {w : ℂ} {t : ℝ} (h : admissible (shift w t) ∧ admissible (shift w (-t))) :
    HasDerivAt (fun z => both k z t) (both D w t) w := by
  have hh (x : ℝ) (hx : admissible (shift w x)) :
      HasDerivAt (fun z => k (shift z x)) (D (shift w x)) w := by
    simpa only [mul_one] using! (k_deriv hx).comp w (h_shift x w)
  exact (hh t h.1).add (hh (-t) h.2)

end Quantitative.Central.Kernel
#print axioms Quantitative.Central.Kernel.D_norm
#print axioms Quantitative.Central.Kernel.both_deriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import StrongVerticalTest

/-! Pair the terms of the cotangent expansion around the half integer. -/
noncomputable section
open Real Set Filter Topology Quantitative.Central
open Complex (I)
namespace Quantitative.Saddle

def pair (x : ℂ) (n : ℕ) := 1/(x+n) + 1/(x-(n+1))

theorem paired_limit {x : ℂ} (hx : x ∈ Complex.integerComplement) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, pair x j) atTop
      (𝓝 ((π:ℂ)*Complex.cot (π*x))) := by
  let f (n : ℕ) := 1/(x+n)
  have hc : Tendsto (fun n : ℕ => x+n) atTop (Bornology.cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    refine tendsto_atTop_mono (f := fun n : ℕ => ‖(n:ℂ)‖ + -‖x‖) ?_
      (tendsto_atTop_add_const_right _ _ (tendsto_norm_atTop_iff_cobounded.mpr
        tendsto_natCast_atTop_cobounded))
    intro n
    linarith only [norm_sub_norm_le (n:ℂ) (-x),norm_neg x,
      show ‖(n:ℂ) - -x‖ = ‖x+n‖ by rw [sub_neg_eq_add,add_comm]]
  have ht : Tendsto f atTop (𝓝 0) := by simpa [f,one_div,Function.comp_def] using
    (tendsto_inv₀_cobounded.comp hc)
  have he (n : ℕ) : ∑ j ∈ Finset.range n, pair x j =
      ∑ j ∈ Finset.range n, cotTerm x j - (f n-f 0) := by
    rw [← Finset.sum_range_sub,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pair,cotTerm,f,Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [he]
  simpa [f] using (tendsto_logDeriv_euler_cot_sub hx).sub (ht.sub_const (f 0))

def halfShift (w : ℂ) := 1/2+w*I/4

theorem half_mem {w : ℂ} (hw : w ∈ strip) : halfShift w ∈ Complex.integerComplement := by
  rintro ⟨n,hn⟩
  have he := congrArg Complex.re hn
  simp [halfShift] at he
  have hl := abs_lt.mp (show |w.im| < 2 from hw)
  have h₀ : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have h₁ : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega

theorem cot_shift (w : ℂ) : Complex.cot (π*halfShift w) = -(Complex.tanh (k*w)*I) := by
  rw [show (π:ℂ)*halfShift w = π/2 + (k*w)*I by unfold halfShift k; push_cast; ring,
    ← Complex.tan_mul_I,Complex.cot,Complex.cos_add,Complex.sin_add,
    Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.tan_eq_sin_div_cos]
  ring

end Quantitative.Saddle
#print axioms Quantitative.Saddle.paired_limit
#print axioms Quantitative.Saddle.cot_shift

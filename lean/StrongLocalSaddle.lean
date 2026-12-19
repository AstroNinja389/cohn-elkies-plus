import StrongSaddle

/-! Extend a local saddle by a quadratic tail. No lower bound on
the actual phase away from the saddle is needed. -/
noncomputable section
open Real Set
namespace Quantitative.Saddle

structure Local (f : ℝ → ℂ) (A a b C R : ℝ) : Prop where
  cont : ContinuousOn f (Icc (-R) R)
  lo : ∀ s, |s| ≤ R → -a*s^2 ≤ (f s).re-A
  hi : ∀ s, |s| ≤ R → (f s).re-A ≤ -b*s^2
  osc : ∀ s, |s| ≤ R → |(f s).im| ≤ C*|s|^3

def clip (R s : ℝ) := max (-R) (min R s)
def extend (f : ℝ → ℂ) (b R s : ℝ) := f (clip R s) - ↑(b*(s^2-clip R s^2):ℝ)

variable {f : ℝ → ℂ} {A a b C R : ℝ}

theorem clip_mem (h : 0 ≤ R) (s : ℝ) : clip R s ∈ Icc (-R) R :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {s : ℝ} (h : |s| ≤ R) : clip R s = s := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [clip,min_eq_right hu,max_eq_right hl]

theorem clip_le (h : 0 ≤ R) (s : ℝ) : |clip R s| ≤ |s| := by
  rcases le_total |s| R with h' | h'
  · rw [clip_eq h']
  exact (abs_le.mpr (clip_mem h _)).trans h'

theorem extend_eq {s : ℝ} (h : |s| ≤ R) : extend f b R s = f s := by
  simp [extend,clip_eq h]

theorem Local.shape (hf : Local f A a b C R) (hr : 0 ≤ R) (hc : 0 ≤ C) :
    Shape (extend f b R) A (max a b) b C where
  cont := by
    have hh := hf.cont.comp_continuous (show Continuous (clip R) by unfold clip; fun_prop)
      (clip_mem hr)
    unfold extend
    exact hh.sub (by unfold clip; fun_prop)
  lo s := by
    have hs := hf.lo _ (abs_le.mpr (clip_mem hr s))
    rw [extend,Complex.sub_re,Complex.ofReal_re]
    have hn : 0 ≤ s^2-clip R s^2 := sub_nonneg.mpr (sq_le_sq.mpr (clip_le hr s))
    linarith only [hs,mul_le_mul_of_nonneg_right (le_max_left a b) (sq_nonneg (clip R s)),
      mul_le_mul_of_nonneg_right (le_max_right a b) hn]
  hi s := by
    rw [extend,Complex.sub_re,Complex.ofReal_re]
    linarith only [hf.hi _ (abs_le.mpr (clip_mem hr s))]
  osc s := by
    rw [extend,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact (hf.osc _ (abs_le.mpr (clip_mem hr s))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (clip_le hr s) _) hc)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.Local.shape

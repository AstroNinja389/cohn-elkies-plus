import StrongLatitude

/-! Uniform conditional estimates for the finite polynomial.
Only the factor ε from the length of the good interval is lost. -/
noncomputable section
open Real Set
namespace Quantitative.Code

structure Cutoff (m n : ℕ) (s ε : ℝ) : Prop where
  low : 0 ≤ s
  high : s < 1
  pos : 0 < ε
  small : 5*ε ≤ 1
  power : 10*m*ε ≤ 1
  degree : 1 ≤ n * (ε*((1-s^2)*ε))

variable {s ε t u : ℝ} {m n : ℕ}

theorem cutoff_exists (m : ℕ) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ n : ℕ, Cutoff m n s (1/(10*(m+1))) := by
  let ε : ℝ := 1/(10*(m+1))
  have hp : 0 < 1-s^2 := by nlinarith
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(ε*((1-s^2)*ε)))
  refine ⟨n, hs, hs', he, ?_, ?_, ((div_lt_iff₀ (by positivity)).mp hn).le⟩
  · field_simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · field_simp
    linarith

theorem Cutoff.lower (h : Cutoff m n s ε) (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : u ≤ 1) :
    ∃ b : ℝ, 0 ≤ b ∧ b+ε ≤ 1-ε ∧ ∀ z ∈ Icc b (b+ε),
      1/2 ≤ (1-(min s t)^2)^m * (1-z^2)^m * trunc m n (latitude t u z) := by
  let a := min s t
  have ha := le_min h.low ht
  have hat : a ≤ t := min_le_right _ _
  have hs : a ≤ s := min_le_left _ _
  have he := h.pos
  have he' := h.small
  obtain ⟨b,hb,hb',hgood⟩ := good_interval ha (hat.trans htu) hu he he'
  refine ⟨b,hb,hb',?_⟩
  intro z hz
  have hz₀ : 0 ≤ z := hb.trans hz.1
  have hz₁ : z ≤ 1-ε := hz.2.trans hb'
  have hz₂ : ε ≤ 1-z^2 := by nlinarith
  have ha₁ : 0 ≤ 1-s^2 := by nlinarith [h.low,h.high]
  have ha₂ : 1-s^2 ≤ 1-a^2 := by nlinarith
  have hX := mul_le_mul ha₂ hz₂ he.le (ha₁.trans ha₂)
  have hq := (latitude_range (t := t) (u := u) (z := z) ⟨by linarith, htu.trans hu⟩
    ⟨by linarith,hu⟩ ⟨by linarith, by linarith⟩).2
  obtain ⟨hl,hl'⟩ := latitude_mono ha hat htu hu (show z ∈ Icc (0:ℝ) 1 from
    ⟨hz₀,by linarith⟩)
  rw [← mul_pow]
  apply trunc_lower _ _ hq he he' h.power ((mul_nonneg ha₁ he.le).trans hX)
  · exact h.degree.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hX he.le) (Nat.cast_nonneg n))
  · have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz₂ he.le)
      (ha₁.trans ha₂)
    linarith only [hg, hgood z hz, pow_le_pow_left₀ hl hl' 2]

theorem conditional_upper (m n : ℕ) {z : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    (1-t^2)^m * (1-z^2)^m * trunc m n (latitude t u z) ≤ 1 := by
  rw [← mul_pow]
  exact trunc_upper _ _ (by rw [← side_sq ht, ← side_sq hz]; positivity)
    (latitude_range ht hu hz).1

end Quantitative.Code
#print axioms Quantitative.Code.cutoff_exists
#print axioms Quantitative.Code.Cutoff.lower
#print axioms Quantitative.Code.conditional_upper

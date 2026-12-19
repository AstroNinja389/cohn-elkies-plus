import StrongOrbitRational

noncomputable section
open Real Finset Polynomial MetricCodes.Spherical.HigherHierarchy
namespace Quantitative.Orbit

variable {N : ℕ} {a : Fin (N+1) → ℝ} {b : Fin N → ℝ}

theorem distinct (h : Interlacing a b) (j : Fin N) (i : Fin (N+1)) :
    quadraticCoordinate (b j) ≠ quadraticCoordinate (a i) := by
  intro he
  have he' : b j = a i := quadraticCoordinate_strictMonoOn.injOn
    (h.stabilizer_pos j).le (h.ambient_nonneg i) he
  rcases le_or_gt i j.castSucc with hi|hi
  · exact ((h.2 j).1.trans_le (h.strictAnti_ambient.antitone hi)).ne he'
  · have hh : j.succ ≤ i := hi
    have := (h.strictAnti_ambient.antitone hh).trans_lt (h.2 j).2
    exact this.ne he'.symm

theorem weights (h : Interlacing a b) (r : Fin (N+1) → ℝ)
    (hz : ∀ j, ∑ i, r i / (quadraticCoordinate (b j) - quadraticCoordinate (a i)) = 0)
    (i : Fin (N+1)) :
    r i = (∑ l, r l) * lagrangeWeight a b i := by
  have hm : StrictAnti b := by
    intro i j hij
    have hi : i.succ ≤ j.castSucc := hij
    exact (h.2 j).1.trans_le ((h.strictAnti_ambient.antitone hi).trans (h.2 i).2.le)
  have hy : Function.Injective (fun j => quadraticCoordinate (b j)) :=
    fun j k hjk => hm.injective (quadraticCoordinate_strictMonoOn.injOn
      (h.stabilizer_pos j).le (h.stabilizer_pos k).le hjk)
  have hp := partial_fraction (fun i => quadraticCoordinate (a i)) r _ hy (distinct h) hz
  change _ = _ * stabilizerPolynomial b at hp
  have he := congrArg (eval (quadraticCoordinate (a i))) hp
  rw [eval_finsetSum,sum_eq_single i] at he
  · rw [eval_mul,eval_C,eval_mul,eval_C,stabilizerPolynomial_eval a b i] at he
    have hd : eval (quadraticCoordinate (a i)) (den (fun j => quadraticCoordinate (a j)) i) =
        lagrangeDenominator a i := by
      simp [lagrangeDenominator_eq_prod_erase,den,eval_prod]
    rw [hd] at he
    rw [lagrangeWeight,← mul_div_assoc,eq_div_iff (h.lagrangeDenominator_ne_zero i)]
    exact he
  · intro l _ hl
    rw [eval_mul,den,eval_prod,prod_eq_zero (mem_erase.mpr ⟨hl.symm,mem_univ i⟩) (by simp),mul_zero]
  · simp

end Quantitative.Orbit
#print axioms Quantitative.Orbit.weights

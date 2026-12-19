import StrongBlocks

/-! A finite-dimensional four-point bound for two independently weighted
groups of centers. The row and column phases can absorb the imaginary
part of the localizing Gaussian. -/
noncomputable section
open Real GaussianAmplification
namespace Quantitative.FourPoint

variable {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Diff (ι : Type*) := Tuple 1 ι

def difference (X : ι → V) (z : Diff ι) := X (z 0).1 - X (z 0).2

theorem pair_atom (p : Law ι) {A : ℝ} (ha : ∀ i, p.w i ≤ A) (z : Diff ι) :
    (p.pairs 1).w z ≤ A ^ 2 := by
  simp only [Law.pairs, Fin.prod_univ_one, sq]
  exact mul_le_mul (ha _) (ha _) (p.nonneg _) ((p.nonneg (z 0).1).trans (ha _))

def corr (p : Law ι) (q : Law κ) (X : ι → V) (Y : κ → V) (a : ι → ℝ)
    (b : κ → ℝ) (t : ℝ) : ℂ :=
  mean p (fun i => mean q (fun j => phase (a i + b j - fourierPair t (X i) (Y j))))

theorem differencing (p : Law ι) (q : Law κ) (X : ι → V) (Y : κ → V)
    (a : ι → ℝ) (b : κ → ℝ) (t : ℝ) :
    ‖corr p q X Y a b t‖ ^ 4 ≤
      ‖cross t (difference X) (difference Y) (p.pairs 1).w (q.pairs 1).w‖ := by
  have h := amplification_phase p q a b (fourierPair t) X Y 1
  refine h.trans_eq ?_
  simp only [signedSum, Fin.sum_univ_one, difference, mean, cross, Finset.mul_sum,
    mul_assoc, phase, fourierPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, GaussianCS.phase]

def quad (X : ι → V) (p : Law ι) (u t : ℝ) :=
  GaussianCS.energy (GaussianCS.width u t) (difference X)
    (GaussianCS.reweight u (difference X) (p.pairs 1).w)

omit [InnerProductSpace ℝ V] in
theorem quad_nonneg (X : ι → V) (p : Law ι) (u t : ℝ) : 0 ≤ quad X p u t := by
  have hp (i : Diff ι) : 0 ≤ GaussianCS.reweight u (difference X) (p.pairs 1).w i :=
    mul_nonneg ((p.pairs 1).nonneg i) (exp_pos _).le
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp i) (hp j)) (exp_pos _).le

variable [FiniteDimensional ℝ V]

theorem four_point (p : Law ι) (q : Law κ) (X : ι → V) (Y : κ → V)
    (a : ι → ℝ) (b : κ → ℝ) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    ‖corr p q X Y a b t‖ ^ 8 ≤
      (GaussianCS.width u t / t) ^ Module.finrank ℝ V * quad X p u t * quad Y q u t := by
  rw [show (8 : ℕ) = 4*2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (differencing p q X Y a b t) 2).trans
    (cross_sq hu ht _ _ _ _)

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

/-- Atoms have original masses in [L,A] and total mass m. The counting
hypothesis is proportional to the number of centers in this group. -/
theorem weighted_quad (X : ι → V) (p : Law ι) (j : Diff ι → J)
    (k : Diff ι × Diff ι → K) {u t m A L W : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hm : 0 < m) (hL : 0 < L) (hW : 0 ≤ W)
    (ha : ∀ i, m * p.w i ≤ A) (hl : ∀ i, L ≤ m * p.w i)
    (hc : ClassBound j k (difference X) u (GaussianCS.width u t) (Fintype.card ι * W)) :
    m ^ 8 * quad X p u t ≤ m ^ 5 *
      ((Fintype.card J : ℝ) ^ 2 * Fintype.card K * A ^ 4 * W / L) := by
  have hn : (Fintype.card ι : ℝ) * L ≤ m := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    rwa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum,
      p.total, mul_one] at hh
  have ha' (i : ι) : p.w i ≤ A / m := (le_div_iff₀ hm).mpr
    (by rw [mul_comm]; exact ha i)
  have hQ : 0 < GaussianCS.width u t := by unfold GaussianCS.width; positivity
  have bound := energy_of_classes j k (difference X) (p.pairs 1).w hQ
    (show 0 ≤ (Fintype.card ι : ℝ) * W by positivity) (p.pairs 1).nonneg (pair_atom p ha') hc
  refine (mul_le_mul_of_nonneg_left bound (show 0 ≤ m ^ 8 by positivity)).trans ?_
  calc
    _ = (Fintype.card ι : ℝ) * L * (m ^ 4 *
        ((Fintype.card J : ℝ) ^ 2 * Fintype.card K * A ^ 4 * W / L)) := by
      field_simp
    _ ≤ m * (m ^ 4 * ((Fintype.card J : ℝ) ^ 2 * Fintype.card K * A ^ 4 * W / L)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

#print axioms differencing
#print axioms four_point
#print axioms weighted_quad
end Quantitative.FourPoint

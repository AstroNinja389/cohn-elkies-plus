import StrongSubdivision

/-! Conversion to the exponent of §4. In terms of the mesh node y,
the actual squared radius in units of the minimum distance is πy/(4a).
Thus 3L(x) + 8I = penalty a y. -/
noncomputable section
open Real
namespace Quantitative.FourPoint

def penalty (a y : ℝ) := 4 * rate y + (3 / 2) * (1 + log (y/(2*a)))
def allowance (d : ℕ) (a F : ℝ) := exp (d * F) / scale d a ^ 8
def target (d : ℕ) (a c : ℝ) := exp ((d / 2 : ℝ) * c) / scale d a ^ 2

theorem scale_exp (d : ℕ) {a : ℝ} (ha : 0 < a) :
    scale d a = exp (log (2*a) * (d / 2 : ℝ)) :=
  Real.rpow_def_of_pos (by positivity) _

theorem penalty_identity (M : Mesh) (d : ℕ) {a : ℝ} (ha : 0 < a)
    (j : M.Label) :
    disc d a (M.node j) ^ 5 * (M.hi d j ^ 4 / M.lo d j) =
      allowance d a (5 / (2 * M.N) - penalty a (M.node j)) := by
  unfold disc Mesh.hi Mesh.lo allowance penalty rate
  rw [scale_exp d ha, Real.log_div (M.node_pos j).ne' (by positivity)]
  simp only [← exp_sub, ← exp_add, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem tail_criterion (d : ℕ) {a y c : ℝ} (hc : -rate y ≤ c) :
    disc d a y * (1 / scale d a) ≤ target d a c := by
  unfold disc target
  rw [div_mul_div_comm, mul_one, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [exp_le_exp, neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem gap_criterion (d : ℕ) {a q F c : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hc : log q / 4 + F / 2 ≤ c) :
    q ^ d * allowance d a F * allowance d a F ≤ target d a c ^ 8 := by
  unfold allowance target
  rw [← Real.exp_log hq]
  simp only [scale_exp d ha, ← exp_sub, ← exp_natCast_mul, ← exp_add, exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) d)]

theorem factor_norm (d : ℕ) {z : ℂ} (ha : 0 < z.re) :
    scale d z.re ^ 2 * ‖factor d z‖ =
      (z.re ^ 2 / ‖z‖) ^ (d / 2 : ℝ) := by
  have hn : z ≠ 0 := by intro h; rw [h] at ha; simp at ha
  have hp := norm_pos_iff.mpr hn
  unfold factor scale
  rw [show (d : ℂ)/2 = ↑((d : ℝ)/2) by push_cast; rfl, Complex.norm_cpow_real,
    norm_div, norm_mul, norm_one, Complex.norm_ofNat, sq,
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring


/-- Only geometric data on one thin spherical layer are needed. The
cardinality estimate is per center. The powers l² k account for both
partitions without hiding any factor in an asymptotic error. -/
def Geometry (M : Mesh) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d : ℕ) (u t a F : ℝ) : Prop :=
  ∀ c : M.Label, c.2.val < M.N → ∀ {ι : Type} [Fintype ι] (X : ι → V),
    (∀ i j, i ≠ j → 2 * radius d ≤ dist (X i) (X j)) →
    (∀ i, |scaledSq d a (X i) 0 - M.node c| ≤ 1 / (M.N : ℝ)) →
    ∃ (l k : ℕ) (j : Diff ι → Fin l) (g : Diff ι × Diff ι → Fin k) (W : ℝ),
      0 ≤ W ∧ ClassBound j g (difference X) u (GaussianCS.width u t) (Fintype.card ι * W) ∧
        (l : ℝ)^2 * k * W ≤ exp (d * (F + penalty a (M.node c) - 5 / (2*M.N)))

theorem geometry_counts {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M : Mesh} {d : ℕ} {u t a F : ℝ} (ha : 0 < a)
    (h : Geometry M V d u t a F) :
    M.Counts V d u t a (allowance d a F) := by
  intro c hc ι _ X hsep hlen
  obtain ⟨l,k,j,g,W,hw,hc',hcost⟩ := h c hc X hsep hlen
  refine ⟨⟨l,k,j,g,W,hw,hc',?_⟩⟩
  have hp := scale_pos d ha
  have hb : 0 < disc d a (M.node c) ^ 5 * (M.hi d c ^ 4 / M.lo d c) := by
    unfold disc Mesh.hi Mesh.lo
    positivity
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hcost hb.le)
    (le_of_eq ?_))
  · ring
  · rw [penalty_identity M d ha, allowance, allowance, ← mul_div_assoc, ← exp_add]
    congr 2
    ring

theorem theta_estimate (M : Mesh) (p : Cell) {z : ℂ} {u t F c S : ℝ}
    (ha : 0 < z.re) (hu : 0 < u) (ht : 0 < t) (hne : p.sites.Nonempty)
    (h : Geometry M (Space p.dim) p.dim u t z.re F)
    (hl : -rate (1-M.left) ≤ c) (hr : -rate (1+M.right) ≤ c)
    (hg : log (GaussianCS.width u t / t) / 4 + F / 2 ≤ c)
    (hS : 1 ≤ S)
    (hθ : ∀ y, 1-M.left ≤ y → y ≤ 1+M.right →
      (z.re/y) ^ (p.dim / 2 : ℝ) * (p.gaussianSum (↑(z.re/y))).re ≤ S) :
    (z.re ^ 2 / ‖z‖) ^ (p.dim / 2 : ℝ) * ‖p.gaussianSum (z - Complex.I*t)‖ ≤
      2 * exp ((p.dim / 2 : ℝ) * c) * (2 * ((M.N:ℝ)+1))^2 * S := by
  have hp := scale_pos p.dim ha
  have hQ : 0 < GaussianCS.width u t / t := by unfold GaussianCS.width; positivity
  have htail : ∀ y, y = 1-M.left ∨ y = 1+M.right →
      disc p.dim z.re y * (1 / scale p.dim z.re) ≤ target p.dim z.re c := by
    rintro y (rfl | rfl)
    · exact tail_criterion _ hl
    · exact tail_criterion _ hr
  have he := M.periodic p ha hu ht hne (geometry_counts ha h) htail
    (by unfold target; positivity) (gap_criterion p.dim ha hQ hg) hS hθ
  rw [← factor_norm p.dim ha, mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  unfold target
  field_simp

#print axioms geometry_counts
#print axioms theta_estimate
#print axioms penalty_identity
#print axioms gap_criterion
#print axioms factor_norm
end Quantitative.FourPoint

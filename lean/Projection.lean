import Gram
import Ordering
import Mathlib.Tactic.FieldSimp

/-! The final three sites in the exact orthogonal model of “Projecting off the target”.
The target after removing earlier sites need not equal the three sites plus the
original error. Both vectors have the same inner products with the three sites. -/

open Finset Submodule
open scoped RealInnerProductSpace

namespace GaussianPacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} {P : ℝ}

/-- Remove the component parallel to w. -/
noncomputable def projectedSite (x w : E) : E :=
  x - (⟪x, w⟫ / ‖w‖ ^ 2) • w

private lemma projected_site_formula (x w : E) (hw : 0 < ‖w‖ ^ 2) :
    ⟪projectedSite x w, w⟫ = 0 ∧
      ‖projectedSite x w‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, w⟫ ^ 2 / ‖w‖ ^ 2 := by
  have ho : ⟪projectedSite x w, w⟫ = 0 := by
    rw [projectedSite, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hw.ne', sub_self]
  refine ⟨ho, ?_⟩
  rw [← real_inner_self_eq_norm_sq, projectedSite, inner_sub_right, inner_smul_right]
  change ⟪projectedSite x w, x⟫ - _ * ⟪projectedSite x w, w⟫ = _
  rw [ho, mul_zero, sub_zero, projectedSite, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm w x]
  ring

/-- The squared radii are the squared norms of the two residual vectors. The
last inequality combines the cost of using one radius with the omitted site. -/
def FinalPairEstimate (P : ℝ) (a b z e w : E) : Prop :=
  let A := P^2 - (P^2 + ⟪a, e⟫)^2 / ‖w‖^2
  let B := P^2 - (P^2 + ⟪b, e⟫)^2 / ‖w‖^2
  let C := Real.log (max A B / Real.sqrt (A * B))
  2 * P^2 ≤ ‖w‖^2 ∧
    ‖projectedSite a w‖^2 = A ∧ ‖projectedSite b w‖^2 = B ∧
    0 < A ∧ 0 < B ∧ 0 < ‖z + e‖ ∧ C ≤ -⟪z, e⟫ / P^2 ∧
    C + Real.log (‖z + e‖ / P) ≤ ‖e‖^2 / (2 * P^2)

private lemma omitted_site_cost {z e : E} (hp : 0 < P) (hz : ‖z‖ = P)
    (hv : -⟪z, e⟫ ≤ P^2 / 8) :
    0 < ‖z + e‖ ∧
    -⟪z, e⟫ / P^2 + Real.log (‖z + e‖ / P) ≤ ‖e‖^2 / (2 * P^2) := by
  have heq : ‖z + e‖^2 = P^2 + 2 * ⟪z, e⟫ + ‖e‖^2 := by
    rw [norm_add_sq_real, hz]
  have hn : 0 < ‖z + e‖ := by
    by_contra! h
    have hzero := le_antisymm h (norm_nonneg _)
    rw [hzero, zero_pow (by decide : 2 ≠ 0)] at heq
    linarith [sq_pos_of_pos hp, sq_nonneg ‖e‖]
  refine ⟨hn, ?_⟩
  have h := Real.log_le_sub_one_of_pos (pow_pos (div_pos hn hp) 2)
  rw [Real.log_pow, div_pow, heq] at h
  norm_num at h
  have he : (P^2 + 2 * ⟪z, e⟫ + ‖e‖^2) / P^2 - 1 + 2 * (-⟪z, e⟫ / P^2) =
      2 * (‖e‖^2 / (2 * P^2)) := by
    field_simp
    ring
  linarith

private lemma final_pair_of_inner {a b z e w : E} (hk : 32 ≤ k) (hp : 0 < P)
    (ha : ‖a‖ = P) (hb : ‖b‖ = P) (hz : ‖z‖ = P)
    (hab : ⟪a, b⟫ = 0) (haz : ⟪a, z⟫ = 0) (hbz : ⟪b, z⟫ = 0)
    (hv : -⟪z, e⟫ ≤ P^2 / 8)
    (hi : ⟪z, e⟫ ≤ ⟪a, e⟫ ∧ ⟪a, e⟫ ≤ -⟪z, e⟫)
    (hj : ⟪z, e⟫ ≤ ⟪b, e⟫ ∧ ⟪b, e⟫ ≤ -⟪z, e⟫)
    (hgap : |⟪a, e⟫ - ⟪b, e⟫| ≤ 8 * (-⟪z, e⟫) / k)
    (hwa : ⟪a, w⟫ = P^2 + ⟪a, e⟫) (hwb : ⟪b, w⟫ = P^2 + ⟪b, e⟫)
    (hwz : ⟪z, w⟫ = P^2 + ⟪z, e⟫) :
    FinalPairEstimate P a b z e w := by
  have hD : 2 * P^2 ≤ ‖w‖^2 := by
    have ht := sq_nonneg ‖a + b + z - w‖
    rw [norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real] at ht
    simp only [inner_add_left, ha, hb, hz, hab, haz, hbz, hwa, hwb, hwz] at ht
    linarith [hi.1, hj.1, sq_nonneg P]
  have hw : 0 < ‖w‖^2 := by linarith [sq_pos_of_pos hp]
  have hA := (projected_site_formula a w hw).2
  have hB := (projected_site_formula b w hw).2
  rw [ha, hwa] at hA
  rw [hb, hwb] at hB
  obtain ⟨ha', hb', hc⟩ := projected_radius_cost hk hp hD hv
    (di := ⟪a, e⟫) (dj := ⟪b, e⟫) (by simpa using hi) (by simpa using hj) hgap
  obtain ⟨hn, hcost⟩ := omitted_site_cost hp hz hv
  exact ⟨hD, hA, hB, ha', hb', hn, hc, (add_le_add_left hc _).trans hcost⟩

/-- The first k − 3 sites, without choosing an order on the prefix. -/
def earlierSpan (x : Fin k → E) (i j z : Fin k) : Submodule ℝ E :=
  span ℝ (Set.range fun l : {l : Fin k // l ≠ i ∧ l ≠ j ∧ l ≠ z} => x l.val)

private lemma orthogonal_to_earlier {x : Fin k → E} {i j z q : Fin k}
    (ho : ∀ l m, l ≠ m → ⟪x l, x m⟫ = 0) (hq : q = i ∨ q = j ∨ q = z) :
    x q ∈ (earlierSpan x i j z)ᗮ := by
  have hs : earlierSpan x i j z ≤ (span ℝ {x q})ᗮ := by
    apply span_le.mpr
    rintro _ ⟨l, rfl⟩
    refine mem_orthogonal_singleton_iff_inner_right.mpr (ho q l.val ?_)
    intro h
    rcases hq with hq | hq | hq
    · exact l.property.1 (h.symm.trans hq)
    · exact l.property.2.1 (h.symm.trans hq)
    · exact l.property.2.2 (h.symm.trans hq)
  exact (mem_orthogonal' _ _).mpr
    (fun _ hu => mem_orthogonal_singleton_iff_inner_right.mp (hs hu))

/-- Orthogonal projection onto the complement of S, specified by its two
defining properties. This is also the form used by the Gram determinant lemma. -/
def IsSiteResidual (S : Submodule ℝ E) (x r : E) : Prop := x - r ∈ S ∧ r ∈ Sᗮ

private lemma residual_after_target {S : Submodule ℝ E} {x W w : E}
    (hx : x ∈ Sᗮ) (hw : IsSiteResidual S W w) (hn : 0 < ‖w‖^2) :
    IsSiteResidual (S ⊔ span ℝ {W}) x (projectedSite x w) := by
  let T := S ⊔ span ℝ {W}
  have hW : W ∈ T := (show span ℝ {W} ≤ T from le_sup_right) (mem_span_singleton_self W)
  have hwT : w ∈ T := by
    simpa using T.sub_mem hW ((show S ≤ T from le_sup_left) hw.1)
  have hr : projectedSite x w ∈ Sᗮ := Sᗮ.sub_mem hx (Sᗮ.smul_mem _ hw.2)
  constructor
  · rw [projectedSite, sub_sub_cancel]
    exact T.smul_mem _ hwT
  · rw [← inf_orthogonal, Submodule.mem_inf, mem_orthogonal_singleton_iff_inner_left]
    have h := inner_left_of_mem_orthogonal hw.1 hr
    rw [inner_sub_right, (projected_site_formula x w hn).1, sub_zero] at h
    exact ⟨hr, h⟩

/-- Exact orthogonal model with the small displacement cutoff in the paper.
The same three sites work with the unprojected error and with the actual
projected target w. The two final residuals remove both W and all earlier sites. -/
theorem final_three_projection (x : Fin k → E) (W e : E) (hk : 32 ≤ k) (hP : 2 ≤ P)
    (hx : ∀ l, ‖x l‖ = P) (ho : ∀ l m, l ≠ m → ⟪x l, x m⟫ = 0)
    (hW : W = (∑ l, x l) + e) (hlen : ‖W‖ = ‖∑ l, x l‖) (he : ‖e‖ ≤ 1 / P^2) :
    ∃ z i j : Fin k, i ≠ z ∧ j ≠ z ∧ i ≠ j ∧
      (∀ l, ⟪x z, e⟫ ≤ ⟪x l, e⟫) ∧ ⟪x z, e⟫ ≤ 0 ∧
      ⟪x i, e⟫ ≤ -⟪x z, e⟫ ∧ ⟪x j, e⟫ ≤ -⟪x z, e⟫ ∧
      |⟪x i, e⟫ - ⟪x j, e⟫| ≤ 8 * (-⟪x z, e⟫) / k ∧
      FinalPairEstimate P (x i) (x j) (x z) e (x i + x j + x z + e) ∧
      ∃ w : E, IsSiteResidual (earlierSpan x i j z) W w ∧
        IsSiteResidual (earlierSpan x i j z ⊔ span ℝ {W}) (x i) (projectedSite (x i) w) ∧
        IsSiteResidual (earlierSpan x i j z ⊔ span ℝ {W}) (x j) (projectedSite (x j) w) ∧
        FinalPairEstimate P (x i) (x j) (x z) e w := by
  have hp : 0 < P := by linarith
  have hsum : ∑ l, ⟪x l, e⟫ ≤ 0 := by
    have h := displacement_identity x W e hW
    rw [sum_inner, hlen, sub_self] at h
    linarith [sq_nonneg ‖e‖]
  obtain ⟨z, i, j, hiz, hjz, hij, hmin, hz, hi, hj, hgap⟩ :=
    ordering_last_three (by omega : 8 ≤ k) (fun l => ⟪x l, e⟫) hsum
  refine ⟨z, i, j, hiz, hjz, hij, hmin, hz, hi, hj, hgap, ?_⟩
  have hv : -⟪x z, e⟫ ≤ P^2 / 8 := by
    have he' : ‖e‖ ≤ P / 8 := by
      apply he.trans
      rw [div_le_iff₀ (sq_pos_of_pos hp)]
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 3]
    have h := (neg_le_abs _).trans (abs_real_inner_le_norm (x z) e)
    rw [hx] at h
    linarith [mul_le_mul_of_nonneg_left he' hp.le]
  have bound := fun {w : E} => final_pair_of_inner (w := w) hk hp (hx i) (hx j) (hx z)
    (ho i j hij) (ho i z hiz) (ho j z hjz) hv ⟨hmin i, hi⟩ ⟨hmin j, hj⟩ hgap
  constructor
  · apply bound <;>
      simp only [inner_add_right, ho i j hij, ho i z hiz, ho j z hjz, ho j i hij.symm,
        ho z i hiz.symm, ho z j hjz.symm, real_inner_self_eq_norm_sq, hx, add_zero, zero_add]
  let S := earlierSpan x i j z
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let w := W - S.starProjection W
  have hw : IsSiteResidual S W w := by
    refine ⟨?_, sub_starProjection_mem_orthogonal W⟩
    rw [show w = W - S.starProjection W from rfl, sub_sub_cancel]
    exact S.starProjection_apply_mem W
  have hinner : ∀ l, x l ∈ Sᗮ → ⟪x l, w⟫ = P^2 + ⟪x l, e⟫ := by
    intro l hl
    have ht := inner_left_of_mem_orthogonal hw.1 hl
    rw [inner_sub_right, sub_eq_zero] at ht
    rw [← ht, hW, inner_add_right, inner_sum, sum_eq_single l, real_inner_self_eq_norm_sq, hx]
    · exact fun m _ hml => ho l m hml.symm
    · simp
  have hxi : x i ∈ Sᗮ := orthogonal_to_earlier ho (.inl rfl)
  have hxj : x j ∈ Sᗮ := orthogonal_to_earlier ho (.inr (.inl rfl))
  have hxz : x z ∈ Sᗮ := orthogonal_to_earlier ho (.inr (.inr rfl))
  have hpair := bound (hinner i hxi) (hinner j hxj) (hinner z hxz)
  have hn : 0 < ‖w‖^2 := by linarith [hpair.1, sq_pos_of_pos hp]
  exact ⟨w, hw, residual_after_target hxi hw hn, residual_after_target hxj hw hn, hpair⟩

#print axioms final_three_projection

end GaussianPacking

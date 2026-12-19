import StrongTranslateCount

/-! The mean Euclidean neighbor bound in §2. The threshold t
denotes squared distance and can vary in a fixed bounded range. -/
noncomputable section
open Real MeasureTheory Filter Topology Quantitative.Angle
namespace Quantitative.Code

variable {g : ℝ → ℝ} {η T x t : ℝ} {m : ℕ}

theorem large_radius (h : Remainder g) (ht : 1 ≤ T) (he : 0 < η) :
    ∃ x : ℝ, T+1 ≤ x ∧ g x ≤ η/4 ∧ log x-log (x-T) ≤ η/2 := by
  let x := T+1+4*T/η
  have ht₀ : 0 < T := by linarith
  have hx : T+1 ≤ x := le_add_of_nonneg_right (by positivity)
  have he' : 4*T ≤ (x-T)*η := by
    unfold x
    field_simp
    linarith
  have hx₀ : 0 < x := by linarith
  have hh : 0 < x-T := by linarith
  refine ⟨x,hx,(h.low x (by linarith)).trans ?_,?_⟩
  · rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have hi := mul_le_mul_of_nonneg_left (add_one_le_exp (8*x)) he.le
    nlinarith
  · have hl := log_minor hh hx₀
    have hu : x/(x-T) ≤ 1+η/2 := by
      rw [div_le_iff₀ hh]
      linarith
    linarith

theorem volume_cost {N U B : ℝ} (hu : 0 < U) (hn : 0 ≤ N)
    (hx : T < x) (ht : 1 ≤ T) (hl : log x-log (x-T) ≤ η/2)
    (h : B * ((x-T)^(m+2) * U/2) ≤ N*(x^(m+2)*U)*exp (dim m * (L t+3*η/4))) :
    B ≤ 2*N*exp (dim m * (L t+η)) := by
  have hx₀ : 0 < x := by linarith
  have hy := sub_pos.mpr hx
  have hp (a : ℝ) (ha : 0 < a) : a^(m+2) = exp (dim m * (log a/2)) := by
    rw [show dim m * (log a/2) = ((m+2:ℕ):ℝ)*log a by unfold dim; push_cast; ring,
      exp_natCast_mul,exp_log ha]
  have hi : x^(m+2)*exp (dim m * (L t+3*η/4)) ≤
      (x-T)^(m+2)*exp (dim m * (L t+η)) := by
    rw [hp x hx₀,hp _ hy,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hl (dim_pos m).le]
  apply le_of_mul_le_mul_right _ (show 0 < (x-T)^(m+2)*U/2 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hi (mul_nonneg hn hu.le)]

def PairRate (m : ℕ) (T η : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (v : I → Space m),
    (∀ i j, i ≠ j → 1 ≤ ‖v i-v j‖^2) → ∀ t : ℝ, 1 ≤ t → t ≤ T →
    ((closePairs v t).card : ℝ) ≤ 2*Fintype.card I*exp (dim m*(L t+η))

theorem mean_pairs (hg : Remainder g) (hs : SphereRates g)
    (ht : 1 ≤ T) (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, PairRate m T η := by
  obtain ⟨x,hx,hg',hl⟩ := large_radius hg ht he
  have hx₀ : 1/2 < x := by linarith
  have h₀ : cutoffAt x < 1 := sub_lt_self _ (by exact div_pos one_pos (by linarith))
  have h₁ : 0 ≤ cutoffAt x := sub_nonneg.mpr
    ((div_le_one (by linarith : 0 < 2*x)).mpr (by linarith))
  obtain ⟨A,hA,h₂⟩ := list_rate (hs x hx₀) h₀ h₁ (show 0 < η/4 by positivity)
  have hn : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hd : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1 ∧ δ < η/4 ∧ Allow x A δ :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1).and
      ((gt_mem_nhds (show (0:ℝ) < η/4 by positivity) : ∀ᶠ δ : ℝ in 𝓝 0, δ < η/4).and (allow_eventually hx₀ hA))
  obtain ⟨δ,hδ,hu,hδ',ha⟩ := (hn.and (hd.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [h₂,observation ht hx hδ hu.le] with m hm ho
  intro I _ v hv t ht' hu'
  have hh := translate_count v hv ha hx₀ hδ hA hm ht' (by linarith) hu' ho
  apply volume_cost (unitVol_pos m) (Nat.cast_nonneg _) (by linarith) ht hl
  refine hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (dim_pos _).le)) ?_)
  · unfold L
    linarith
  · have h₃ := unitVol_pos m
    have h₄ : 0 < x := by linarith
    positivity

end Quantitative.Code
#print axioms Quantitative.Code.large_radius
#print axioms Quantitative.Code.volume_cost
#print axioms Quantitative.Code.mean_pairs

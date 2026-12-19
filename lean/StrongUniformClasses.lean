import StrongSamples

/-! Uniform finite partitions. The indicated rate can be evaluated
at any member of a class, even in odd original dimension after padding. -/
noncomputable section
open Real Filter Topology Quantitative.Angle Quantitative.FourPoint
namespace Quantitative.Code

theorem label_loss (C A : ℝ) (hc : 0 ≤ C) (ha : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ T d : ℝ, T ≤ A → d ≤ dim m → dim m ≤ d+1 →
      C * exp (dim m * (T+η/2)) ≤ exp (d * (T+η)) := by
  filter_upwards [absorb (C*exp (A+η)) (show 0 < η/2 by positivity)] with m hm
  intro T d ht hd hd'
  have hh : C*exp (A+η) ≤ exp (dim m*(η/2)) := by
    refine le_trans ?_ hm
    exact le_mul_of_one_le_right (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  apply le_of_mul_le_mul_right _ (exp_pos (A+η))
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add_left ht η) (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_right (show dim m-d ≤ 1 by linarith) (add_nonneg ha hη.le)]

def PartitionBound (m : ℕ) (d η ε : ℝ) (p : Parameters) : Prop :=
  ∀ {ι : Type} [Fintype ι] (X : ι → Space m),
    (∀ i j, i ≠ j → 1 ≤ ‖X i-X j‖^2) →
    (∀ i, |‖X i‖^2 - p.1| ≤ ε) →
    ∃ (l k : ℕ) (j : Diff ι → Fin l) (g : Pairs ι → Fin k),
      0 < l ∧ 0 < k ∧ ∀ i e, ∀ b ∈ gramClass j g i e,
        ((l : ℝ)^2 * k) * (gramClass j g i e).card ≤
          Fintype.card ι * exp (d * (target (sample p X b) + η))

theorem uniform_classes {g : ℝ → ℝ} (hk : KLRate) (hg : Remainder g) (hs : SphereRates g)
    {η : ℝ} (hη : 0 < η) {P : Set Parameters} (hc : IsCompact P)
    (ha : ∀ p ∈ P, admissible p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      ∀ p ∈ P, ∀ d : ℝ, d ≤ dim m → dim m ≤ d+1 → PartitionBound m d η ε p := by
  classical
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (f := fun p => p.1) continuous_fst.continuousOn
  let R := |B|+1
  have hr : 1 ≤ R := by unfold R; linarith [abs_nonneg B]
  let K := P ×ˢ Metric.closedBall (0 : Quad) R
  have hK : IsCompact K := hc.prod (isCompact_closedBall _ _)
  have ht : ContinuousOn target K := fun q hq => (target_cont (ha _ hq.1)).continuousWithinAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn ht
  obtain ⟨s,δ,hd,h₁,h₂⟩ := compact_cover hk hg hs (show 0 < η/2 by positivity) hc ha R
  obtain ⟨l,hl,h₃⟩ := length_cover ((2*R)^2) (show 0 < δ/5 by positivity)
  let k := Fintype.card ↥s + 1
  refine ⟨min 1 (δ/5),by positivity,?_⟩
  filter_upwards [h₂,label_loss ((l:ℝ)^2*k) |A| (by positivity) (abs_nonneg _) hη]
    with m hm hn
  intro p hp d hd₁ hd₂ ι _ X hx hy
  have hX (i : ι) : ‖X i‖ ≤ R := by
    have hu := (abs_le.mp ((hy i).trans (min_le_left _ _))).2
    have hv : p.1 ≤ |B| := (le_abs_self _).trans ((hB p hp).trans (le_abs_self B))
    have hh : ‖X i‖^2 ≤ R := by unfold R; linarith
    nlinarith
  obtain ⟨j,hj⟩ := h₃ (fun a => ‖difference X a‖^2) (length_bound hX)
  have hmem (b : Pairs ι) : sample p X b ∈ K :=
    ⟨hp,sample_bound (by linarith) hX b⟩
  obtain ⟨f,hf⟩ := label_cover s (sample p X) (fun b => h₁ _ (hmem b))
  refine ⟨l,k,j,f,hl,Nat.succ_pos _,?_⟩
  intro i e b hb
  obtain ⟨U,hu,hU⟩ := hf b
  have hw (a) (h : a ∈ gramClass j f i e) : sample p X a ∈ U :=
    hU a ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp hb).2.symm)
  have he (a) (h : a ∈ gramClass j f i e) : mismatch (sample p X a) ≤ δ := by
    have hi := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    have hlen := (Finset.mem_filter.mp hi.1).2.trans (Finset.mem_filter.mp hi.2).2.symm
    exact sample_close (fun u => (hy u).trans (min_le_right _ _)) a (hj _ _ hlen)
  have hq := sample_count (@hm U hu) hx _ hw he hb
  have ht' : target (sample p X b) ≤ |A| :=
    (le_abs_self _).trans ((hA _ (hmem b)).trans (le_abs_self A))
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (l:ℝ)^2*k)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hn _ d ht' hd₁ hd₂) (Nat.cast_nonneg _)

end Quantitative.Code
#print axioms Quantitative.Code.label_loss
#print axioms Quantitative.Code.uniform_classes

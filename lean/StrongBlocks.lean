import StrongBilinear

/-! Gaussian energy of labelled differences. Only pairs whose differences
have the same radius label have to be counted. A second label records
the Gram class of four centers. -/
noncomputable section
open Real MeasureTheory Finset GaussianCS
namespace Quantitative.FourPoint
variable {ι J K V : Type*} [Fintype ι] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def block (j : ι → J) (c : J) := univ.filter (fun i => j i = c)

def pairs (j : ι → J) (c : J) := block j c ×ˢ block j c

def gramClass (j : ι → J) (k : ι × ι → K) (c : J) (e : K) :=
  (pairs j c).filter (fun z => k z = e)

def cost (u Q : ℝ) (X : ι → V) (z : ι × ι) :=
  exp (π * u * (‖X z.1‖^2 + ‖X z.2‖^2) - π * Q * ‖X z.1 - X z.2‖^2)

/-- Only cardinalities of classes and lengths of their members enter. -/
def ClassBound (j : ι → J) (k : ι × ι → K) (X : ι → V) (u Q W : ℝ) :=
  ∀ c e, ∀ z ∈ gramClass j k c e,
    (gramClass j k c e).card * cost u Q X z ≤ W

omit [InnerProductSpace ℝ V] [Fintype J] in
theorem block_sum (j : ι → J) (k : ι × ι → K) (X : ι → V) (μ : ι → ℝ)
    {A W u Q : ℝ} (hW : 0 ≤ W) (hp : ∀ i, 0 ≤ μ i) (ha : ∀ i, μ i ≤ A)
    (h : ClassBound j k X u Q W) (c : J) :
    ∑ i ∈ block j c, ∑ l ∈ block j c,
      reweight u X μ i * reweight u X μ l * exp (-π*Q*‖X i-X l‖^2) ≤
      Fintype.card K * (A ^ 2 * W) := by
  let f (z : ι × ι) := μ z.1 * μ z.2 * cost u Q X z
  have he (i l : ι) :
      reweight u X μ i * reweight u X μ l * exp (-π*Q*‖X i-X l‖^2) = f (i,l) := by
    unfold f cost reweight
    simp only
    rw [mul_mul_mul_comm (μ i), mul_assoc, ← exp_add, ← exp_add]
    congr 2
    ring
  have bound (e : K) : ∑ z ∈ gramClass j k c e, f z ≤ A ^ 2 * W := by
    let s := gramClass j k c e
    by_cases hs : s.Nonempty
    · obtain ⟨z,hz,hmax⟩ := s.exists_max_image (cost u Q X) hs
      calc
        _ ≤ ∑ _y ∈ s, A ^ 2 * cost u Q X z := by
          refine sum_le_sum fun y hy => ?_
          unfold f
          rw [sq]
          exact mul_le_mul (mul_le_mul (ha _) (ha _) (hp _) ((hp y.1).trans (ha _)))
            (hmax y hy) (exp_pos _).le (mul_self_nonneg _)
        _ = A ^ 2 * (s.card * cost u Q X z) := by rw [sum_const, nsmul_eq_mul, mul_left_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h c e z hz) (sq_nonneg _)
    · change ∑ z ∈ s, f z ≤ _
      rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
      positivity
  simp_rw [he]
  rw [← sum_product']
  change ∑ z ∈ pairs j c, f z ≤ _
  rw [← sum_fiberwise (pairs j c) k f]
  exact (sum_le_sum (s := univ) (fun e _ => bound e)).trans_eq (by
    rw [sum_const, card_univ, nsmul_eq_mul])

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
omit [InnerProductSpace ℂ H] in
theorem block_norm (j : ι → J) (f : ι → H) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ c, ‖∑ i ∈ block j c, f i‖ ^ 2 ≤ B) :
    ‖∑ i, f i‖ ^ 2 ≤ (Fintype.card J : ℝ) ^ 2 * B := by
  have ht : ‖∑ i, f i‖ ≤ (Fintype.card J : ℝ) * √B := by
    rw [← sum_fiberwise univ j f]
    exact (norm_sum_le _ _).trans ((sum_le_sum
      (fun c _ => Real.le_sqrt_of_sq_le (h c))).trans_eq (by
        rw [sum_const, nsmul_eq_mul, card_univ]))
  simpa only [mul_pow, Real.sq_sqrt hb] using pow_le_pow_left₀ (norm_nonneg _) ht 2

omit [InnerProductSpace ℝ V] [Fintype ι] in
theorem partial_norm {C Q : ℝ} (X : ι → V) (μ : ι → ℝ) (f : ι → H)
    (h : ∀ i l, inner ℂ (f i) (f l) = ↑(C * exp (-π * Q * ‖X i - X l‖ ^ 2)))
    (s : Finset ι) :
    ‖∑ i ∈ s, (μ i : ℂ) • f i‖ ^ 2 =
      C * ∑ i ∈ s, ∑ l ∈ s, μ i * μ l * exp (-π * Q * ‖X i - X l‖ ^ 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i ∈ s, (μ i : ℂ) • f i)).symm.trans ?_
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, Complex.conj_ofReal, inner_smul_right,
    h, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  ring
end

variable [FiniteDimensional ℝ V]

theorem energy_of_classes (j : ι → J) (k : ι × ι → K) (X : ι → V) (μ : ι → ℝ)
    {A W u Q : ℝ} (hQ : 0 < Q) (hW : 0 ≤ W) (hp : ∀ i, 0 ≤ μ i) (ha : ∀ i, μ i ≤ A)
    (h : ClassBound j k X u Q W) :
    energy Q X (reweight u X μ) ≤
      (Fintype.card J : ℝ) ^ 2 * (Fintype.card K * (A ^ 2 * W)) := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let q := 1 / (2 * Q)
  have hq : 0 < q := by unfold q; positivity
  let C := (1 / (2*q)) ^ (Module.finrank ℝ V / 2 : ℝ)
  have hc : 0 < C := by unfold C; positivity
  let f := fun i => feature hq (0 : V) (X i)
  have hm (i l : ι) : inner ℂ (f i) (f l) = ↑(C * exp (-π*Q*‖X i-X l‖^2)) := by
    have hh := modulate_gram hq (X i) (X l)
    rw [show 1 / (2*q) = Q by unfold q; field_simp] at hh
    unfold C
    rw [show 1 / (2*q) = Q by unfold q; field_simp]
    exact hh
  let ν := reweight u X μ
  apply le_of_mul_le_mul_left _ hc
  rw [← norm_sq X ν f hm, mul_left_comm C]
  refine block_norm j _ (by positivity) ?_
  intro c
  rw [partial_norm X ν f hm]
  exact mul_le_mul_of_nonneg_left (block_sum j k X μ hW hp ha h c) hc.le

#print axioms block_sum
#print axioms energy_of_classes
end Quantitative.FourPoint

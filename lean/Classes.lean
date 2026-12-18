import Obstruction
import Exceptional

/-! From local cardinalities to Gaussian energy. Class labels may depend
on the target. Only near tuples in the same class are counted together. -/

open Finset GaussianAmplification Real ShortClosing
noncomputable section
namespace PackingFinite

variable {ι J α V : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    [Fintype α] [NormedAddCommGroup V]

def near (x : ι → V) (good : ι → Prop) [DecidablePred good] (r : ℝ) (i : ι) : Finset ι :=
  univ.filter (fun j => good j ∧ ‖x i - x j‖ ^ 2 ≤ r)

def cell (x : ι → V) (good : ι → Prop) [DecidablePred good]
    (r : ℝ) (label : ι → ι → J) (i : ι) (c : J) : Finset ι :=
  (near x good r i).filter (fun j => label i j = c)

/-- A bounds the mass of an individual tuple. For each occupied class
it suffices to bound the cardinality using its nearest sample. -/
def CellEstimate (x : ι → V) (good : ι → Prop) [DecidablePred good]
    (label : ι → ι → J) (r q A W : ℝ) : Prop :=
  ∀ i, good i → ∀ c, ∀ j ∈ cell x good r label i c,
    (cell x good r label i c).card * (A * exp (-π*q*‖x i - x j‖ ^ 2)) ≤ W

theorem energy_of_cells (x : ι → V) (good : ι → Prop) [DecidablePred good]
    (μ : ι → ℝ) (label : ι → ι → J) {r q A W : ℝ}
    (hq : 0 ≤ q) (hw : 0 ≤ W) (hμ : ∀ i, 0 ≤ μ i)
    (hsmall : ∀ i, μ i ≤ A) (hbad : ∀ i, ¬good i → μ i = 0)
    (hmass : ∑ i, μ i ≤ 1)
    (hcount : CellEstimate x good label r q A W) :
    GaussianCS.energy q x μ ≤ Fintype.card J * W + exp (-π*q*r) := by
  classical
  have hA : ∀ i, good i → ∑ j, μ j * exp (-π*q*‖x i - x j‖^2) ≤
      Fintype.card J * W + exp (-π*q*r) := by
    intro i hi
    let f := fun j => μ j * exp (-π*q*‖x i - x j‖ ^ 2)
    have hcell (c : J) : ∑ j ∈ cell x good r label i c, f j ≤ W := by
      let s := cell x good r label i c
      by_cases h : s.Nonempty
      · obtain ⟨j, hj, hjmax⟩ := s.exists_max_image f h
        have hf : f j ≤ A * exp (-π*q*‖x i - x j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hsmall j) (exp_pos _).le
        calc
          _ ≤ ∑ _z ∈ s, A * exp (-π*q*‖x i - x j‖ ^ 2) :=
            sum_le_sum fun z hz => (hjmax z hz).trans hf
          _ ≤ W := by rw [sum_const, nsmul_eq_mul]; exact hcount i hi c j hj
      · change ∑ j ∈ s, f j ≤ W
        rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
        exact hw
    have hnear : ∑ j ∈ near x good r i, f j ≤ Fintype.card J * W := by
      rw [← sum_fiberwise (near x good r i) (label i) f]
      exact (sum_le_sum (s := univ) (fun c _ => hcell c)).trans_eq (by
        rw [sum_const, card_univ, nsmul_eq_mul])
    have hfar : ∑ j ∈ (near x good r i)ᶜ, f j ≤ exp (-π*q*r) := by
      calc
        _ ≤ ∑ j ∈ (near x good r i)ᶜ, μ j * exp (-π*q*r) := by
          refine sum_le_sum fun j hj => ?_
          by_cases hg : good j
          · have hlt : r < ‖x i - x j‖^2 := by
              by_contra! hle
              exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _, hg, hle⟩)
            exact mul_le_mul_of_nonneg_left
              (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlt.le
                (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg pi_pos.le hq)))) (hμ j)
          · simp [f, hbad j hg]
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (exp_pos _).le
            ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hμ j)).trans hmass)
    exact (sum_add_sum_compl (near x good r i) f).symm.le.trans (add_le_add hnear hfar)
  unfold GaussianCS.energy
  calc
    _ ≤ ∑ i, μ i * (Fintype.card J * W + exp (-π*q*r)) := by
      refine sum_le_sum fun i _ => ?_
      simp only [mul_assoc (μ i)]
      rw [← mul_sum]
      by_cases hi : good i
      · exact mul_le_mul_of_nonneg_left (hA i hi) (hμ i)
      · simp [hbad i hi]
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) hmass


/-- With squared cutoff n/(π²X²), X=P², the entire distant part is bounded
by one class budget. This uses no assumption on the number of classes. -/
theorem far_cost {X k C t n B : ℝ} (hX : 300 ≤ X)
    (hK : exp (2*X) ≤ k) (hK' : k ≤ 2*exp (2*X))
    (ht : 1/2 ≤ t) (hC : 0 ≤ C) (hn : 0 ≤ n) (hB : 0 ≤ B) :
    exp (-π * GaussianCS.width (u X k) t * (n / (π^2 * X^2))) ≤
      exp (n * countRate X k C + B) := by
  have hx : 0 < X := by linarith
  have hk := lt_of_lt_of_le (exp_pos _) hK
  have he : 0 ≤ err C X k := by unfold err; positivity
  have heq : -π * GaussianCS.width (u X k) t * (n / (π^2 * X^2)) =
      -n * (Q X k t / (π * X^2)) := by
    change -π * Q X k t * _ = _
    field_simp
  rw [Real.exp_le_exp, heq]
  unfold countRate
  linarith [mul_le_mul_of_nonneg_left (tail hX hK hK' ht).le hn, mul_nonneg hn he]

theorem tuple_bound {m : ℕ} (p : Law α) (good : Tuple m α → Prop) [DecidablePred good]
    {A : ℝ} (hA : 0 ≤ A) (hatom : ∀ x, p.w x ≤ A) :
    (∀ Y, 0 ≤ retained p good Y) ∧
    (∀ Y, retained p good Y ≤ A ^ (2*m)) ∧ (∑ Y, retained p good Y ≤ 1) := by
  have hb (Y : Tuple m α) : (p.pairs m).w Y ≤ A ^ (2*m) := by
    rw [pow_mul]
    calc
      _ ≤ ∏ _ : Fin m, A^2 := by
        change (∏ i : Fin m, p.w (Y i).1 * p.w (Y i).2) ≤ ∏ _ : Fin m, A^2
        refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (p.nonneg (Y i).1) (p.nonneg (Y i).2))
          (fun i _ => ?_)
        rw [sq]
        exact mul_le_mul (hatom _) (hatom _) (p.nonneg _) hA
      _ = _ := by simp
  refine ⟨fun Y => ?_, fun Y => ?_, ?_⟩
  · unfold retained
    split
    · exact (p.pairs m).nonneg _
    · exact le_rfl
  · unfold retained
    split
    · exact hb _
    · positivity
  · refine (sum_le_sum (s := univ) (g := (p.pairs m).w) fun Y _ => ?_).trans_eq (p.pairs m).total
    unfold retained
    split
    · exact le_rfl
    · exact (p.pairs m).nonneg _

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Only the per-class bound is required. One additional unit covers all
far tuples, independently of the number of classes. -/
theorem cancellation_of_cells {m : ℕ} (p : Law α) (v : α → V)
    (bad : α → α → Prop) [DecidableRel bad] (label : Tuple m α → Tuple m α → J)
    {X k b t C D B A : ℝ} (hk : k = 2 * (m : ℝ))
    (hX : 300 ≤ X) (hC : 0 ≤ C) (hCX : 600*C ≤ X)
    (hK : exp (2*X) ≤ k) (hK' : k ≤ 2 * exp (2*X))
    (hb : 0 < b) (h : b = tanh (2*X*b))
    (ht : 1/2 ≤ t) (ht' : t ≤ b + exp (-(4*X))/4)
    (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hatom : ∀ i, p.w i ≤ A)
    (hs : ∀ Y : Tuple m α, goodTuple bad Y → ‖signedSum v Y‖ ^ 2 ≤
      Module.finrank ℝ V / (4 * π * u X k) + D)
    (hcount : CellEstimate (atSum v (goodTuple bad)) (goodTuple bad) label
      (Module.finrank ℝ V / (π^2 * X^2)) (GaussianCS.width (u X k) t)
      (A ^ (2*m)) (exp (Module.finrank ℝ V * countRate X k C + B))) :
    ‖mean p (fun x => mean p (fun y => phase (π * t * ‖v x - v y‖ ^ 2)))‖ ^ ((2*m)^2) ≤
      2 * k^2 * exceptionalProb p bad + (Fintype.card J + 1 : ℝ) *
      exp (B + 2 * π * u X k * D - Module.finrank ℝ V * (exp (-(4*X))/8)) := by
  let n : ℝ := Module.finrank ℝ V
  let L : ℝ := Fintype.card J + 1
  have hL : 0 < L := by unfold L; positivity
  have hn : 0 ≤ n := by unfold n; positivity
  let good : Tuple m α → Prop := goodTuple bad
  have hx : 0 < X := by linarith
  have hk0 : 0 < k := lt_of_lt_of_le (exp_pos _) hK
  have ht0 : 0 < t := by linarith
  have hu : 0 < u X k := by unfold u; positivity
  have hq : 0 ≤ GaussianCS.width (u X k) t := by unfold GaussianCS.width; positivity

  obtain ⟨hμ,hsmall,hmass⟩ := tuple_bound p good hA hatom
  have hbad (Y : Tuple m α) (hy : ¬good Y) : retained p good Y = 0 := by simp [retained,hy]
  have hfar := far_cost hX hK hK' ht hC hn hB
  have henergy : GaussianCS.energy (GaussianCS.width (u X k) t)
      (atSum v good) (retained p good) ≤ exp (n*countRate X k C + (B + log L)) := by
    have h1 := energy_of_cells (atSum v good) good (retained p good) label
      hq (exp_pos (n*countRate X k C + B)).le hμ hsmall hbad hmass hcount
    refine h1.trans ?_
    rw [← add_assoc, Real.exp_add _ (log L), Real.exp_log hL]
    exact (add_le_add le_rfl hfar).trans_eq (by unfold L; ring)
  have hcan := cancellation_of_count p v good hk (by linarith : 4 ≤ X) hC hCX hK hK' hb h ht ht' hD hs henergy
  refine hcan.trans (add_le_add ?_ ?_)
  · have hlost := lost_goodTuple_le p bad m
    rw [hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlost (by norm_num)
  · rw [show B + log L + 2 * π * u X k * D - (Module.finrank ℝ V : ℝ) * (exp (-(4*X))/8) =
       log L + (B + 2 * π * u X k * D - (Module.finrank ℝ V : ℝ) * (exp (-(4*X))/8)) by ring,
       Real.exp_add,Real.exp_log hL]

#print axioms cancellation_of_cells
#print axioms energy_of_cells
#print axioms far_cost
#print axioms tuple_bound
end PackingFinite

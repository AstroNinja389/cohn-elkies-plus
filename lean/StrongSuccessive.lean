import StrongShellRate

/-! Successively choose centers. Each step uses the same fixed linear
combination of earlier centers even at a singular limiting Gram matrix. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Finset
namespace Quantitative.Code

structure Residual (k : Fin 4) (u : Coeff4) : Prop where
  lead : u k = 1
  later : ∀ i, k < i → u i = 0

def Fixed {V χ : Type} (v : χ → Fin 4 → V) (k : ℕ) :=
  ∀ i j l, (l : Fin 4).val < k → v i l = v j l

variable {V χ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {k : Fin 4} {u : Coeff4}

theorem Residual.difference (h : Residual k u) {v w : Fin 4 → V}
    (hv : ∀ i, i.val < k.val → v i = w i) :
    linear4 v u - linear4 w u = v k - w k := by
  unfold linear4
  rw [← sum_sub_distrib, sum_eq_single k]
  · rw [h.lead,one_smul,one_smul]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h₁ | h₁
    · rw [hv j h₁,sub_self]
    · rw [h.later j h₁,zero_smul,zero_smul,sub_self]
  · simp

variable {m : ℕ} {x δ T : ℝ} {v : χ → Fin 4 → Space m}

theorem distinct_bound [Fintype χ] (hu : Residual k u) (hv : Legal v)
    (hfix : Fixed v k.val) (hd : 0 < δ)
    (hG : ∀ i, |form (matrix (v i)) u u - x| ≤ δ)
    (hs : ShellBound m x δ T) :
    (distinctSites v k : ℝ) ≤ exp (dim m*T) := by
  classical
  let s := Finset.univ.image fun i => v i k
  have hex (p : ↥s) : ∃ i, v i k = p.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp p.property
    exact ⟨i,hi⟩
  let g (p : ↥s) := (hex p).choose
  have hg (p : ↥s) : v (g p) k = p.val := (hex p).choose_spec
  change (s.card : ℝ) ≤ _
  rw [← Fintype.card_coe]
  apply hs (fun p => linear4 (v (g p)) u)
  constructor
  · intro p
    simpa only [form_matrix,real_inner_self_eq_norm_sq] using hG (g p)
  · intro p q hpq
    rw [hu.difference (hfix (g p) (g q))]
    exact (sub_le_self 1 hd.le).trans (hv.sep _ _ k (by
      rw [hg,hg]; exact fun he => hpq (Subtype.ext he)))

def Tail (m : ℕ) (s : Set Gram4) (k : ℕ) (T : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (v : I → Fin 4 → Space m),
    Legal v → (∀ i, matrix (v i) ∈ s) → Fixed v k →
      (Fintype.card I : ℝ) ≤ exp (dim m*T)

theorem tail_end (m : ℕ) (s : Set Gram4) : Tail m s 4 0 := by
  intro I _ v hv _ hfix
  have hi : Subsingleton I := ⟨fun i j => hv.inj (funext fun k => hfix i j k k.isLt)⟩
  rw [mul_zero,exp_zero]
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr hi

theorem tail_split [Fintype χ] {s : Set Gram4}
    (ht : Tail m s (k.val+1) T) (hv : Legal v) (hG : ∀ i, matrix (v i) ∈ s)
    (hfix : Fixed v k.val) :
    (Fintype.card χ : ℝ) ≤ distinctSites v k * exp (dim m*T) := by
  classical
  let f (i : χ) := v i k
  let S := Finset.univ.image f
  have he := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (f := f) (t := S) (fun i hi => mem_image_of_mem f hi)
  rw [card_univ] at he
  change _ ≤ (S.card : ℝ) * _
  rw [he,Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  let I := Finset.univ.filter fun i => f i = c
  have hI : Legal (fun i : ↥I => v i) :=
    ⟨fun _ _ h => Subtype.ext (hv.inj h), fun i j l => hv.sep i j l⟩
  have hc (i : ↥I) : v i k = c := (Finset.mem_filter.mp i.property).2
  have hJ : Fixed (fun i : ↥I => v i) (k.val+1) := by
    intro i j l hl
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with heq | hlt
    · rw [Fin.ext heq]
      exact (hc i).trans (hc j).symm
    · exact hfix i j l hlt
  have hh := ht _ hI (fun i => hG i) hJ
  simpa only [Fintype.card_coe] using hh

theorem extend_tail {s : Set Gram4} {U : ℝ}
    (ht : Tail m s (k.val+1) T) (hu : Residual k u) (hd : 0 < δ)
    (hG : ∀ g ∈ s, |form g u u - x| ≤ δ) (hs : ShellBound m x δ U) :
    Tail m s k.val (U+T) := by
  intro I _ v hv hg hfix
  rw [mul_add,exp_add]
  exact (tail_split ht hv hg hfix).trans (mul_le_mul_of_nonneg_right
    (distinct_bound hu hv hfix hd (fun i => hG _ (hg i)) hs) (exp_pos _).le)

end Quantitative.Code
#print axioms Quantitative.Code.distinct_bound
#print axioms Quantitative.Code.tail_end
#print axioms Quantitative.Code.tail_split
#print axioms Quantitative.Code.extend_tail

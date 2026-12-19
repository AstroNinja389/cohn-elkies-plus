import StrongRate
import StrongPeriodic

/-! Reduction to counts for single thin groups of separated points.
Only interior labels use a cardinality estimate. -/
noncomputable section
open Real Finset
namespace Quantitative.FourPoint
namespace Mesh

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

/-- The remaining counting input. W is the upper bound per center for
the cardinality of a Gram class times the Gaussian cost of any member. -/
structure Count (M : Mesh) (d : ℕ) (u t a E : ℝ) (c : M.Label)
    {ι : Type} [Fintype ι] (X : ι → V) where
  bands : ℕ
  classes : ℕ
  j : Diff ι → Fin bands
  k : Diff ι × Diff ι → Fin classes
  W : ℝ
  pos : 0 ≤ W
  estimate : ClassBound j k (difference X) u (GaussianCS.width u t) (Fintype.card ι * W)
  budget : disc d a (M.node c) ^ 5 *
    ((bands : ℝ)^2 * classes * M.hi d c ^ 4 * W / M.lo d c) ≤ E

def Counts (M : Mesh) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d : ℕ) (u t a E : ℝ) : Prop :=
  ∀ c : M.Label, c.2.val < M.N → ∀ {ι : Type} [Fintype ι] (Y : ι → V),
    (∀ i l, i ≠ l → 2 * radius d ≤ dist (Y i) (Y l)) →
    (∀ i, |scaledSq d a (Y i) 0 - M.node c| ≤ 1 / (M.N : ℝ)) →
    Nonempty (M.Count d u t a E c Y)

variable {ι : Type} [Fintype ι] (M : Mesh) (X : ι → V)
    {d : ℕ} {u t a E R : ℝ}

def index (d : ℕ) (a : ℝ) (s : V) (i : ι) := M.label (scaledSq d a (X i) s)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem in_node (s : V) (c : M.Label) (i : block (M.index X d a s) c) :
    M.Fits (scaledSq d a (X i) s) c := by
  have he : M.label (scaledSq d a (X i) s) = c := (mem_filter.mp i.property).2
  exact (congrArg (M.Fits (scaledSq d a (X i) s)) he).mp (M.fits _)

omit [FiniteDimensional ℝ V] in
theorem interior (hd : 0 < d) (hsep : ∀ i l, i ≠ l → 2 * radius d ≤ dist (X i) (X l))
    (h : M.Counts V d u t a E) (s : V) (c : M.Label) (hc : c.2.val < M.N) :
    ∃ B, Nonempty (GroupBound
      (fun i : block (M.index X d a s) c => X i - s)
      (fun i => weight a (X i) s) u t B) ∧ disc d a (M.node c)^5 * B ≤ E := by
  let I := block (M.index X d a s) c
  let Y := fun i : I => X i - s
  have hs (i l : I) (hil : i ≠ l) : 2 * radius d ≤ dist (Y i) (Y l) := by
    unfold Y
    rw [dist_sub_right]
    exact hsep _ _ (fun he => hil (Subtype.ext he))
  have hr (i : I) : |scaledSq d a (Y i) 0 - M.node c| ≤ 1 / (M.N : ℝ) := by
    have hh := (M.in_node X s c i).2 hc
    simpa only [Y, scaledSq, zero_sub, norm_neg, norm_sub_rev s (X i)] using hh
  obtain ⟨k⟩ := h c hc Y hs hr
  refine ⟨_, ⟨?_⟩, k.budget⟩
  exact {
    L := M.lo d c
    A := M.hi d c
    W := k.W
    pos := exp_pos _
    nonneg := k.pos
    lower := fun i => (M.weight_interval hd (M.in_node X s c i) hc).1
    upper := fun i => (M.weight_interval hd (M.in_node X s c i) hc).2
    J := k.bands
    K := k.classes
    j := k.j
    k := k.k
    count := k.estimate
    bound := le_rfl }

theorem tail_product (ha : 0 < a) (c e : M.Label) (hc : ¬ c.2.val < M.N)
    (htail : ∀ y, y = 1-M.left ∨ y = 1+M.right →
      disc d a y * (1 / scale d a) ≤ R) :
    disc d a (M.node c) * disc d a (M.node e) ≤ R := by
  have hp := scale_pos d ha
  exact (mul_le_mul_of_nonneg_left (disc_le d ha (M.node_pos e))
    (by unfold disc; positivity : 0 ≤ disc d a (M.node c))).trans (htail _ (M.tail c hc))

def subdivide {z : ℂ} (ha : 0 < z.re) (hu : 0 < u) (ht : 0 < t)
    (hd : 0 < d) (hdim : Module.finrank ℝ V = d)
    (hsep : ∀ i l, i ≠ l → 2 * radius d ≤ dist (X i) (X l))
    (h : M.Counts V d u t z.re E)
    (htail : ∀ y, y = 1-M.left ∨ y = 1+M.right →
      disc d z.re y * (1 / scale d z.re) ≤ R)
    (hgap : (GaussianCS.width u t / t)^d * E * E ≤ R^8) :
    Subdivision X z u t R M.Label where
  label := M.index X d z.re
  p := fun j => z.re / M.node j
  pos := fun j => div_pos ha (M.node_pos j)
  D := fun j => disc d z.re (M.node j)
  Dpos := by intro j; exact div_nonneg (exp_pos _).le (scale_pos d ha).le
  compare := by
    intro s i
    dsimp only
    rw [hdim]
    exact weight_compare hd ha (M.node_pos _) _ _ (M.fits _).1
  classes := by
    intro s c e
    by_cases hc : c.2.val < M.N
    · by_cases he : e.2.val < M.N
      · obtain ⟨B,⟨p⟩,hp⟩ := M.interior X hd hsep h s c hc
        obtain ⟨C,⟨q⟩,hq⟩ := M.interior X hd hsep h s e he
        refine Or.inr ⟨B,C,⟨p⟩,⟨q⟩,?_⟩
        rw [hdim]
        have hQ : 0 < GaussianCS.width u t := by unfold GaussianCS.width; positivity
        have hD (j : M.Label) : 0 ≤ disc d z.re (M.node j) :=
          div_nonneg (exp_pos _).le (scale_pos d ha).le
        have hb := p.bound_nn
        have hC := q.bound_nn
        have hn := (mul_nonneg (pow_nonneg (hD c) 5) hb).trans hp
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
          (mul_nonneg (pow_nonneg (hD e) 5) hC) (by positivity)).trans hgap
      · exact Or.inl (by rw [mul_comm]; exact M.tail_product ha e c he htail)
    · exact Or.inl (M.tail_product ha c e hc htail)

/-- No finite approximation parameter occurs in the hypotheses. -/
theorem periodic (p : Cell) {z : ℂ} (ha : 0 < z.re) (hu : 0 < u) (ht : 0 < t)
    (hne : p.sites.Nonempty)
    (h : M.Counts (Space p.dim) p.dim u t z.re E)
    (htail : ∀ y, y = 1-M.left ∨ y = 1+M.right →
      disc p.dim z.re y * (1 / scale p.dim z.re) ≤ R)
    (hr : 0 ≤ R) (hgap : (GaussianCS.width u t / t)^p.dim * E * E ≤ R^8)
    {S : ℝ} (hS : 1 ≤ S)
    (hθ : ∀ y, 1-M.left ≤ y → y ≤ 1+M.right →
      (z.re/y) ^ (p.dim / 2 : ℝ) * (p.gaussianSum (↑(z.re/y))).re ≤ S) :
    ‖factor p.dim z‖ * ‖p.gaussianSum (z - Complex.I*t)‖ ≤
      2 * R * ((2 * ((M.N:ℝ)+1))^2) * S := by
  have hd : Module.finrank ℝ (Space p.dim) = p.dim := by simp [Space]
  let P := fun m => M.subdivide (p.sample m) ha hu ht p.positive hd
    (p.sample_sep m) h htail hgap
  have hh (c : M.Label) :
      ((P 0).p c) ^ (Module.finrank ℝ (Space p.dim) / 2 : ℝ) *
      (p.gaussianSum ((P 0).p c)).re ≤ S := by
    rw [hd]
    exact hθ (M.node c) (M.node_bounds c).1 (M.node_bounds c).2
  have he := p.periodic_estimate ha hu ht hr hne P (fun _ _ => rfl) hS hh
  simpa only [hd, Label, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using he

#print axioms periodic
#print axioms interior
#print axioms tail_product
#print axioms subdivide
end Mesh
end Quantitative.FourPoint

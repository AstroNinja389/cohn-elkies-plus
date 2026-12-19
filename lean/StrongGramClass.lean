import StrongPinned

/-! A whole Gram class with a small fourth residual. The count is
relative to the number of distinct third centers in the class. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Finset
namespace Quantitative.Code
open Quantitative.Angle Quantitative.FourPoint

variable {χ : Type} [Fintype χ] {m : ℕ} {u : Coeff4}
  {p q x y z δ T : ℝ} {v : χ → Fin 4 → Space m}

def distinctSites (v : χ → Fin 4 → Space m) (k : Fin 4) : ℕ := by
  classical
  exact (Finset.univ.image (fun i => v i k)).card

theorem class_count (ht : UniformProjected m x y z δ T) (hu : u 3 = 1)
    (hd : 0 < δ) (hv : Legal v)
    (hG : ∀ i, matrix (v i) ∈ neighborhood u p q x y z δ) :
    (Fintype.card χ : ℝ) ≤ distinctSites v 2 * exp (dim m*T) := by
  classical
  let f (i : χ) := v i 2
  let s := Finset.univ.image f
  have he := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (f := f) (t := s) (fun i hi => mem_image_of_mem f hi)
  rw [card_univ] at he
  change _ ≤ (s.card : ℝ) * _
  rw [he,Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  let I := Finset.univ.filter fun i => f i = c
  have hI : Legal (fun i : ↥I => v i) :=
    ⟨fun _ _ h => Subtype.ext (hv.inj h), fun i j k => hv.sep i j k⟩
  have hc (i : ↥I) : v i 2 = c := (Finset.mem_filter.mp i.property).2
  have hh := pinned_count ht hu hd hI c hc (fun i => hG i)
  simpa only [Fintype.card_coe] using hh

structure Leading (G : Gram4) (Y Z C D : ℝ) : Prop where
  d₀ : G 0 0 = Y+Z
  d₁ : G 1 1 = Y+Z
  d₂ : G 2 2 = Y+Z
  ab : G 0 1 = Z-Y
  ac : G 0 2 = C+D
  ca : G 2 0 = C+D
  bc : G 1 2 = C-D
  cb : G 2 1 = C-D

def LocalCount (G : Gram4) (T : ℝ) : Prop :=
  ∃ U ∈ 𝓝 G, ∀ᶠ m : ℕ in atTop,
    ∀ {I : Type} [Fintype I] (v : I → Fin 4 → Space m),
      Legal v → (∀ i, matrix (v i) ∈ U) →
      (Fintype.card I : ℝ) ≤ distinctSites v 2 * exp (dim m*T)

theorem mixed_class {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {Y Z r w : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (C D H M : ℝ) (hc : Z-H/2 ≤ C) (hcd : 0 ≤ C*D) (hH : 0 ≤ H)
    (hM : 1/(2*w) ≤ M) (hB : 0 < residual Y Z C D)
    (hcost : deficit Y Z (residual Y Z C D) H r w M < 0.021)
    {G : Gram4} (hG : Leading G Y Z C D)
    (hu : u 3 = 1) (hu' : form G u u ≤ 1/2)
    {η : ℝ} (hη : 0 < η) :
    LocalCount G (model w r Y Z + M*H + 4.4 * exp (-8*reference r w) + η) := by
  obtain ⟨δ,hd,ht⟩ := uniform_mixed hg hs hY hZ hr hr' hw C D H M hc hcd hH hM hB hcost hη
  let p := (C+D)/(Y+Z)
  let q := (C-D)/(Y+Z)
  have he : 0 < Y+Z := add_pos hY hZ
  have hx : form G (shift 0 p) (shift 0 p) = diagonal (Y+Z) C D := by
    rw [form_shift,hG.d₀,hG.ac,hG.ca,hG.d₂]
    unfold p diagonal
    field_simp
    ring
  have hy : form G (shift 1 q) (shift 1 q) = diagonal (Y+Z) C (-D) := by
    rw [form_shift,hG.d₁,hG.bc,hG.cb,hG.d₂]
    unfold q diagonal
    field_simp
    ring
  have hz : form G (shift 0 p) (shift 1 q) = mixed Y Z C D := by
    rw [form_shift,hG.ab,hG.cb,hG.ac,hG.d₂]
    unfold p q mixed
    field_simp
    ring
  refine ⟨_,gram_nhds hd hx hy hz hu',?_⟩
  filter_upwards [ht] with m hm
  exact fun v hv hu' => class_count hm hu hd hv hu'

end Quantitative.Code
#print axioms Quantitative.Code.class_count
#print axioms Quantitative.Code.mixed_class

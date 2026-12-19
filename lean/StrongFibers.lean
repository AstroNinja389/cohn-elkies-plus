import StrongThin

/-! Accounting for the last center once per incident pair. The two
lists need only be separated internally. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Finset Quantitative.Angle
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
  {m : ℕ} {a b c x y z δ η T : ℝ}

structure Projected (v : ι → Space m) (w : κ → Space m) (u : χ → Space m)
    (p : χ → ι × κ) (x y z δ : ℝ) : Prop where
  left : Thin v x δ
  right : Thin w y δ
  cross : ∀ i, |⟪v (p i).1,w (p i).2⟫-z| ≤ δ
  small : ∀ i, ‖u i‖^2 ≤ 1/2+δ
  sep : ∀ i j, i ≠ j → p i = p j → 1-δ ≤ ‖u i-u j‖^2

omit [Fintype ι] [Fintype κ] in
theorem fiber_bound {u : χ → Space m} {p : χ → ι × κ} (s : Finset (ι × κ))
    (hmem : ∀ i, p i ∈ s)
    (hu : ∀ i, ‖u i‖^2 ≤ 1/2+δ)
    (hsep : ∀ i j, i ≠ j → p i = p j → 1-δ ≤ ‖u i-u j‖^2)
    (hsmall : BallBound m δ η) :
    (Fintype.card χ : ℝ) ≤ s.card * exp (dim m * η) := by
  classical
  have he := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (f := p) (t := s) (fun i _ => hmem i)
  rw [card_univ] at he
  rw [he,Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  let f := Finset.univ.filter fun i => p i = z
  have hpin (i : ↥f) : p i = z := (Finset.mem_filter.mp i.property).2
  have hh := hsmall (fun i : ↥f => u i) (fun i => hu i)
    (fun i j hij => hsep i j (fun he => hij (Subtype.ext he)) ((hpin i).trans (hpin j).symm))
  simpa only [Fintype.card_coe] using hh

theorem Projected.bound {v : ι → Space m} {w : κ → Space m} {u : χ → Space m}
    {p : χ → ι × κ} (h : Projected v w u p x y z δ)
    (ha : Allow x a δ) (hb : Allow y b δ) (ha' : 0 < a) (hb' : 0 < b)
    (hc : 0 ≤ c) (hc' : c = 0 ∨ c*√((x+δ)*(y+δ)) ≤ |z|-δ)
    (hs : BallBound m δ η) (hi : UniformCount m a b c T) :
    (Fintype.card χ : ℝ) ≤ exp (dim m * (T+η)) := by
  let X := fun i => direction _ (h.left.pos ha.1 i)
  let Y := fun j => direction _ (h.right.pos hb.1 j)
  let s := Finset.univ.filter fun ij : ι × κ => c ≤ |dot (X ij.1) (Y ij.2)|
  have hmem (i : χ) : p i ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact cross_cosine (h.left.pos ha.1 _) (h.right.pos hb.1 _)
      (by linarith [(abs_le.mp (h.left.norms (p i).1)).2])
      (by linarith [(abs_le.mp (h.right.norms (p i).2)).2]) (h.cross i) hc hc'
  rw [mul_add,exp_add]
  exact (fiber_bound s hmem h.small h.sep hs).trans
    (mul_le_mul_of_nonneg_right
      (hi X Y (h.left.directions ha ha') (h.right.directions hb hb')) (exp_pos _).le)

end Quantitative.Code
#print axioms Quantitative.Code.fiber_bound
#print axioms Quantitative.Code.Projected.bound

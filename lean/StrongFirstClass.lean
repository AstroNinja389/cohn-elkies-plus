import StrongSuccessive

/-! The first count in (7), with no nonsingularity assumption. -/
noncomputable section
open Real MeasureTheory Module Filter Topology Finset
namespace Quantitative.Code

def CountAt (k : Fin 4) (G : Gram4) (T : ℝ) : Prop :=
  ∃ U ∈ 𝓝 G, ∀ᶠ m : ℕ in atTop,
    ∀ {I : Type} [Fintype I] (v : I → Fin 4 → Space m),
      Legal v → (∀ i, matrix (v i) ∈ U) →
      (Fintype.card I : ℝ) ≤ distinctSites v k * exp (dim m*T)

theorem CountAt.mono {k : Fin 4} {G : Gram4} {T U : ℝ}
    (h : CountAt k G T) (hu : T ≤ U) : CountAt k G U := by
  obtain ⟨s,hs,hh⟩ := h
  refine ⟨s,hs,?_⟩
  filter_upwards [hh] with m hm
  intro I _ v hv hg
  exact (hm v hv hg).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (dim_pos _).le)) (Nat.cast_nonneg _))

theorem form_near (G : Gram4) (u : Coeff4) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ g in 𝓝 G, |form g u u - form G u u| ≤ δ := by
  have hh : ∀ᶠ g in 𝓝 G, form g u u ∈ Metric.ball (form G u u) δ :=
    (form_cont u u).continuousAt (Metric.ball_mem_nhds (form G u u) hd)
  filter_upwards [hh] with g hg
  exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq] using hg)

theorem first_class {G : Gram4} {a b c : Coeff4} {A B C : ℝ}
    (ha : Residual 1 a) (hb : Residual 2 b) (hc : Residual 3 c)
    (hra : ShellRate (form G a a) A) (hrb : ShellRate (form G b b) B)
    (hrc : ShellRate (form G c c) C) {η : ℝ} (hη : 0 < η) :
    CountAt 0 G (A+B+C+η) := by
  have he : 0 < η/3 := by positivity
  obtain ⟨α,hα,hA⟩ := hra _ he
  obtain ⟨β,hβ,hB⟩ := hrb _ he
  obtain ⟨γ,hγ,hC⟩ := hrc _ he
  let s := {g | |form g a a - form G a a| ≤ α ∧
    |form g b b - form G b b| ≤ β ∧ |form g c c - form G c c| ≤ γ}
  have hs : s ∈ 𝓝 G := (form_near G a hα).and ((form_near G b hβ).and (form_near G c hγ))
  refine ⟨s,hs,?_⟩
  filter_upwards [hA,hB,hC] with m hm hn hp
  have h₃ : Tail m s 3 (C+η/3+0) :=
    extend_tail (s := s) (tail_end m s) hc hγ (fun _ hg => hg.2.2) hp
  have h₂ : Tail m s 2 (B+η/3+(C+η/3+0)) :=
    extend_tail (s := s) h₃ hb hβ (fun _ hg => hg.2.1) hn
  have h₁ : Tail m s 1 (A+B+C+η) := by
    rw [show A+B+C+η = A+η/3+(B+η/3+(C+η/3+0)) by ring]
    exact extend_tail (s := s) h₂ ha hα (fun _ hg => hg.1) hm
  intro I _ v hv hg
  exact tail_split (k := 0) h₁ hv hg (fun _ _ _ hl => by omega)

end Quantitative.Code
#print axioms Quantitative.Code.CountAt.mono
#print axioms Quantitative.Code.first_class

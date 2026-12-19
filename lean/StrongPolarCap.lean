import StrongStrip
import StrongIncidence

/-! A code with small positive maximum inner product has only a bounded
number of points in any cap of sufficiently large latitude. -/
noncomputable section
open Real Set MeasureTheory Finset Module
open scoped RealInnerProductSpace
namespace Quantitative.Code

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} [Fintype ι] {r s a : ℝ}

theorem cap_size (x : ι → UnitSphere V) (v : UnitSphere V)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (har : a < r^2)
    (hx : Separated dot a x) (h : ∀ i, r ≤ dot (x i) v) :
    (Fintype.card ι : ℝ) ≤ 1/(r^2-a) := by
  let z : V := ∑ i, (x i : V)
  have hu := mass_diag (B := dot) x (fun _ _ => 1) a 1
    (fun i j hij => by simpa using hx.off i j hij)
    (fun i => by rw [hx.diag]; linarith)
  have he : ‖z‖^2 = mass dot x x := by
    unfold z
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rfl
  have ht : (Fintype.card ι : ℝ) * r ≤ ‖z‖ := by
    have hh := sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    have h₀ := (le_abs_self ⟪z,(v:V)⟫).trans (abs_real_inner_le_norm z (v:V))
    rw [norm_eq_of_mem_sphere,mul_one] at h₀
    exact hh.trans (by unfold z at h₀; rw [sum_inner] at h₀; exact h₀)
  have h₁ := (pow_le_pow_left₀ (by positivity) ht 2).trans (he.trans_le hu)
  simp only [mass, sum_const, card_univ,nsmul_eq_mul,mul_one] at h₁
  rw [le_div_iff₀ (sub_pos.mpr har)]
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with hh | hh
  · rw [← hh,zero_mul]; norm_num
  apply le_of_mul_le_mul_left _ hh
  linarith only [h₁]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  {m : ℕ}

theorem polar_bound (hdim : finrank ℝ V = 2*m+3) (x : ι → UnitSphere V)
    (hr : 0 < r) (hs : 2*r < 1)
    (hx : Separated dot (r^2/2) x) :
    (Fintype.card ι : ℝ) * (1-(2*r)^2)^m ≤ 32/r^3 := by
  have hh (v : UnitSphere V) : ((strip x r (2*r) v).card : ℝ) ≤ 1/(r^2-r^2/2) := by
    let I := ↥(strip x r (2*r) v)
    have h₁ : Separated dot (r^2/2) (fun i : I => x i.val) :=
      ⟨fun i => hx.diag _,fun i j hij => hx.off _ _ (fun h => hij (Subtype.ext h))⟩
    have h₂ (i : I) := (Finset.mem_filter.mp i.property).2.1
    have hg := cap_size _ v hr.le (by positivity) (by nlinarith) h₁ h₂
    simpa [I] using hg
  have hd := strip_bound hdim x hr.le (by linarith) hs.le hh
  apply le_of_mul_le_mul_right _ hr
  have he : 32/r^3 * r = 16 * (1/(r^2-r^2/2)) := by
    have hz : 0 < r^2-r^2/2 := by nlinarith
    field_simp
    ring
  rw [he]
  linarith only [hd]

end Quantitative.Code
#print axioms Quantitative.Code.cap_size
#print axioms Quantitative.Code.polar_bound

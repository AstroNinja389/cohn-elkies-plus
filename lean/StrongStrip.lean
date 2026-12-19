import StrongMarginal

/-! Transfer from a bound on each latitude band to the entire code.
The band may be arbitrarily narrow. -/
noncomputable section
open Real Set MeasureTheory Finset Module
namespace Quantitative.Code

def tent (r s z : ℝ) := max 0 (min (z-r) (s-z))
theorem continuous_tent (r s : ℝ) : Continuous (tent r s) :=
  continuous_const.max ((continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id))

variable {r s : ℝ}

theorem tent_mass (m : ℕ) (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 1) :
    (s-r)^2/8*(1-s^2)^m ≤
      ∫ z in Icc (-1 : ℝ) 1, (1-z^2)^m * tent r s z := by
  let a := (3*r+s)/4
  let b := (r+3*s)/4
  have ha : r ≤ a := by unfold a; linarith
  have hb : b ≤ s := by unfold b; linarith
  have hw : b-a = (s-r)/2 := by unfold a b; ring
  let f (z : ℝ) := (1-z^2)^m * tent r s z
  have hf : Continuous f := ((continuous_const.sub (continuous_id.pow 2)).pow m).mul
    (continuous_tent r s)
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  calc
    _ = ∫ _z in Icc a b, (1-s^2)^m * ((s-r)/4) := by
      rw [setIntegral_const, volume_real_Icc, smul_eq_mul, max_eq_left (by linarith),hw]
      ring
    _ ≤ ∫ z in Icc a b, f z := by
      refine setIntegral_mono_on continuous_const.integrableOn_Icc hf.integrableOn_Icc
        measurableSet_Icc ?_
      rintro z ⟨hl,hu⟩
      have hh : 0 ≤ 1-s^2 := by nlinarith
      have hz : 1-s^2 ≤ 1-z^2 := by nlinarith
      have ht : (s-r)/4 ≤ tent r s z := by
        unfold a at hl
        unfold b at hu
        exact le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)
      exact mul_le_mul (pow_le_pow_left₀ hh hz m) ht (by linarith)
        (pow_nonneg (hh.trans hz) _)
    _ ≤ _ := by
      refine setIntegral_mono_set hf.integrableOn_Icc ?_ (Filter.Eventually.of_forall hsub)
      refine (ae_restrict_mem measurableSet_Icc).mono fun z hz => ?_
      exact mul_nonneg (pow_nonneg (by rw [← side_sq hz]; positivity) m) (le_max_left _ _)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  {m : ℕ} {ι : Type} [Fintype ι]

def strip (x : ι → UnitSphere V) (r s : ℝ) (v : UnitSphere V) :=
  Finset.univ.filter fun i => r ≤ dot (x i) v ∧ dot (x i) v ≤ s

theorem strip_bound (hdim : finrank ℝ V = 2*m+3) (x : ι → UnitSphere V)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 1) {L : ℝ}
    (h : ∀ v, ((strip x r s v).card : ℝ) ≤ L) :
    Fintype.card ι * (s-r) * (1-s^2)^m ≤ 16*L := by
  let f (i : ι) (v : UnitSphere V) := tent r s (dot (x i) v)
  have hf (i : ι) : Integrable (f i) (probability V) :=
    int_cont ((continuous_tent r s).comp (axis_cont (x i : V)))
  have ht (i : ι) : (s-r)^2/8*(1-s^2)^m ≤ 2 * ∫ v, f i v ∂probability V := by
    have hu := (tent_mass m hr hrs hs).trans (marginal_lower hdim (x i) (continuous_tent r s))
    exact hu.trans (mul_le_mul_of_nonneg_right (moment_bounds m).2
      (integral_nonneg (fun _ => le_max_left _ _)))
  have hh (v : UnitSphere V) : (∑ i, f i v) ≤ L * (s-r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h v) (sub_nonneg.mpr hrs.le))
    rw [← nsmul_eq_mul, ← Finset.sum_const, strip, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold f tent
    split
    · rename_i hi
      exact max_le (by linarith) ((min_le_left _ _).trans (by linarith [hi.2]))
    · rename_i hi
      push Not at hi
      rcases le_total r (dot (x i) v) with h₁ | h₁
      · exact max_le le_rfl ((min_le_right _ _).trans (by linarith [hi h₁]))
      · exact max_le le_rfl ((min_le_left _ _).trans (by linarith))
  have hk := integral_mono (integrable_finsetSum Finset.univ (fun i _ => hf i))
    (integrable_const (L*(s-r))) hh
  rw [integral_finsetSum _ (fun i _ => hf i)] at hk
  simp only [integral_const,probReal_univ,one_smul] at hk
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hu
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hrs)
  linarith only [hk,hu]

end Quantitative.Code
#print axioms Quantitative.Code.tent_mass
#print axioms Quantitative.Code.strip_bound

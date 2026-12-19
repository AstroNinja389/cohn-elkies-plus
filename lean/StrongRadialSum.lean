import StrongRadialBins

noncomputable section
open Real Quantitative.Code Finset
namespace Quantitative.FourPoint

variable {I : Type} [Fintype I] {d : ℕ} {a b T δ η : ℝ} {s : Finset ℝ}

theorem finite_real (X : I → Space d) (hd : 0 < d) (ha : 0 < a) :
    (∑ p : I × I, radialWeight d a (separationSq X p)) =
      a ^ (d/2 : ℝ) * (finiteTheta X a).re := by
  rw [Fintype.sum_prod_type,finiteTheta,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h₁ : kernel a (X i) (X j) = ↑(exp (-π*a*‖X i-X j‖^2)) := by
    unfold kernel
    push_cast
    rfl
  rw [h₁,Complex.ofReal_re,radialWeight,rpow_def_of_pos ha,← exp_add]
  congr 1
  unfold separationSq
  dsimp only
  field_simp
  ring

omit [Fintype I] in
theorem separation_min (X : I → Space d)
    (hx : ∀ i j, i ≠ j → 2*radius d ≤ dist (X i) (X j))
    (hd : 0 < d) (p : I × I) (hn : p.1 ≠ p.2) : 1 ≤ separationSq X p := by
  obtain ⟨e⟩ := inclusion (le_refl d) (by omega)
  have he := scaled_sep e hd (hx p.1 p.2 hn)
  rwa [scaled_sub,scaled_norm] at he

theorem radial_sum (h : PhysicalRate d (T+1) η) (hs : Bins s T δ)
    (X : I → Space d) (hx : ∀ i j, i ≠ j → 2*radius d ≤ dist (X i) (X j))
    (hd : 0 < d) (ha : 0 < a) (he : a*δ ≤ π*η) (hu : 2*π*(2+b) ≤ a*T) :
    a ^ (d/2 : ℝ) * (finiteTheta X a).re ≤
      Fintype.card I * a^(d/2 : ℝ) + s.card * ((Fintype.card I : ℝ) * exp (d*(2*η))) +
        tailRatio d b * (a ^ (d/2 : ℝ) * (finiteTheta X a).re) := by
  classical
  have hh (p : I × I) : radialWeight d a (separationSq X p) ≤
      (if p.1 = p.2 then a^(d/2 : ℝ) else 0) +
      (∑ t ∈ s, majorantAt d η t (separationSq X p)) +
      tailRatio d b * radialWeight d (a/2) (separationSq X p) := by
    split
    · rename_i hp
      rw [show separationSq X p = 0 by simp [separationSq,hp],radial_zero _ ha]
      exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => majorant_nn _ _ _ _))
        (by unfold tailRatio radialWeight; positivity)
    · rw [zero_add]
      exact radial_majorant d hs ha he hu _ (separation_min X hx hd p ‹_›)
  have hi := sum_le_sum (s := univ) (fun p _ => hh p)
  have hdiag : (∑ p : I × I, if p.1 = p.2 then a^(d/2 : ℝ) else 0) =
      Fintype.card I * a^(d/2 : ℝ) := by simp [Fintype.sum_prod_type]
  rw [sum_add_distrib,sum_add_distrib,hdiag,← mul_sum,finite_real X hd ha,
    finite_real X hd (by positivity : 0 < a/2)] at hi
  have ht := theta_order X (show 0 < a/2 by positivity) (show a/2 ≤ a by linarith)
  rw [finrank_euclideanSpace_fin] at ht
  exact hi.trans (add_le_add (add_le_add le_rfl (majorant_sum h hs X hx))
    (mul_le_mul_of_nonneg_left ht (by unfold tailRatio; positivity)))

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.finite_real
#print axioms Quantitative.FourPoint.radial_sum

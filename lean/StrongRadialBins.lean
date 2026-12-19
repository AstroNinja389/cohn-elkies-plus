import StrongPhysicalPairs
import StrongRadialWeight

noncomputable section
open Real Quantitative.Angle Quantitative.Code Finset
namespace Quantitative.FourPoint

def Bins (s : Finset ℝ) (T δ : ℝ) : Prop :=
  (∀ t ∈ s, 1 ≤ t ∧ t ≤ T+1) ∧
  ∀ r : ℝ, 1 ≤ r → r ≤ T → ∃ t ∈ s, r ≤ t ∧ t ≤ r+δ

theorem bins (T : ℝ) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) : ∃ s, Bins s T δ := by
  classical
  obtain ⟨s,hs,h⟩ := (isCompact_Icc (a := 1) (b := T)).elim_nhds_subcover
    (fun r => Metric.ball r (δ/2)) (fun r _ => Metric.ball_mem_nhds r (by positivity))
  refine ⟨s.image (fun r => r+δ/2),?_,?_⟩
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    obtain ⟨hl,hh⟩ := hs r hr
    constructor <;> linarith
  · intro r hr hr'
    obtain ⟨t,ht,hi⟩ := Set.mem_iUnion₂.mp (h ⟨hr,hr'⟩)
    rw [Metric.mem_ball, Real.dist_eq,abs_lt] at hi
    exact ⟨_,mem_image_of_mem _ ht,by linarith,by linarith⟩

def majorantAt (d : ℕ) (η t r : ℝ) := if r ≤ t then exp (d*(η-L t)) else 0

variable {I : Type} [Fintype I] {d : ℕ} {a b T δ η : ℝ} {s : Finset ℝ}

theorem majorant_nn (d : ℕ) (η t r : ℝ) : 0 ≤ majorantAt d η t r := by
  unfold majorantAt
  split <;> positivity

theorem majorant_sum (h : PhysicalRate d (T+1) η) (hs : Bins s T δ)
    (X : I → Space d) (hx : ∀ i j, i ≠ j → 2*radius d ≤ dist (X i) (X j)) :
    (∑ p : I × I, ∑ t ∈ s, majorantAt d η t (separationSq X p)) ≤
      s.card * ((Fintype.card I : ℝ) * exp (d*(2*η))) := by
  rw [sum_comm]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine sum_le_sum fun t ht => ?_
  unfold majorantAt
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hi := h X hx t (hs.1 _ ht).1 (hs.1 _ ht).2
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 2
  ring

theorem radial_majorant (d : ℕ) (hs : Bins s T δ)
    (ha : 0 < a) (he : a*δ ≤ π*η) (hu : 2*π*(2+b) ≤ a*T)
    (r : ℝ) (hr : 1 ≤ r) :
    radialWeight d a r ≤ (∑ t ∈ s, majorantAt d η t r) +
      tailRatio d b * radialWeight d (a/2) r := by
  rcases le_total r T with hh | hh
  · obtain ⟨t,ht,h₁,h₂⟩ := hs.2 r hr hh
    refine le_add_of_le_of_nonneg ?_ (by unfold tailRatio radialWeight; positivity)
    have h₃ := single_le_sum (f := fun t => majorantAt d η t r)
      (fun i _ => majorant_nn _ _ _ _) ht
    refine le_trans ?_ h₃
    rw [majorantAt,ite_eq_left h₁]
    exact radial_near d ha (by linarith) h₂ he
  · exact le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => majorant_nn _ _ _ _))
      (radial_far d ha (hu.trans (mul_le_mul_of_nonneg_left hh ha.le)))

end Quantitative.FourPoint
#print axioms Quantitative.FourPoint.bins
#print axioms Quantitative.FourPoint.majorant_sum
#print axioms Quantitative.FourPoint.radial_majorant

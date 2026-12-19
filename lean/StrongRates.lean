import StrongRateConstants
import StrongKLLine
import StrongShellRate
import StrongEnvelope

/-! Single-shell input in Appendix A, derived from the two
spherical code estimates. In the KL parameter the limiting maximum
inner product is 2t/(1+t²). -/
noncomputable section
open Real Quantitative.Angle
namespace Quantitative.Code

def KLRate : Prop := ∀ t : ℝ, 0 < t → t < 1 → t/(1-t)^2 ≤ 0.25 →
  ShellRate (0.5+t/(1-t)^2) (KL (t^2/(1-t^2)))

theorem KL_parameter {x : ℝ} (hx : 0.5 < x) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = 0.5+t/(1-t)^2 := by
  let v := √(4*x-1)
  have he : v^2 = 4*x-1 := sq_sqrt (by linarith)
  have hv : 1 < v := by
    have hh : 0 ≤ v := sqrt_nonneg _
    nlinarith
  have hp : 0 < v+1 := by linarith
  refine ⟨(v-1)/(v+1),div_pos (by linarith) hp,(div_lt_one hp).mpr (by linarith),?_⟩
  rw [show 1-(v-1)/(v+1) = 2/(v+1) by field_simp; ring]
  field_simp
  linarith

def firstRate (g : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0.5 then 0 else if x ≤ 0.62 then 0.4545*(x-0.5)
  else if x < 0.75 then L x + 0.020 else L x + g x

variable {g : ℝ → ℝ}

theorem firstRate_bound (hk : KLRate) (hs : SphereRates g) (x : ℝ) :
    ShellRate x (firstRate g x) := by
  unfold firstRate
  split
  · exact small_rate (by linarith)
  have hx : 0.5 < x := by linarith
  rcases le_or_gt 0.75 x with hu | hu
  · rw [ite_eq_right (by linarith : ¬ x ≤ 0.62),ite_eq_right (by linarith : ¬ x < 0.75)]
    exact (hs x (by linarith)).shell (by linarith)
  obtain ⟨t,ht,ht',he⟩ := KL_parameter hx
  have hh := hk t ht ht' (by linarith)
  rw [← he] at hh
  apply hh.mono
  split
  · linarith [KL_line ht ht' (by linarith)]
  · linarith [KL_mid ht ht' (by linarith) (by linarith),L_chord (by linarith) hu.le]

theorem firstRate_eq {x : ℝ} (hx : 0.75 ≤ x) : firstRate g x = L x + g x := by
  unfold firstRate
  rw [ite_eq_right (by linarith : ¬ x ≤ 0.5),ite_eq_right (by linarith : ¬ x ≤ 0.62),
    ite_eq_right (by linarith : ¬ x < 0.75)]

theorem rate_envelope (hg : Remainder g) : Envelope (firstRate g) := by
  constructor
  · intro x _ hx
    simp [firstRate,hx]
  · intro x hx hu
    simp [firstRate,not_le.mpr hx,hu]
  · intro x hx
    rcases le_or_gt 0.75 x with hu | hu
    · rw [firstRate_eq hu]
      linarith [rem75 hg hu]
    unfold firstRate
    rw [ite_eq_right (by linarith : ¬ x ≤ 0.5),ite_eq_left hu]
    split
    · linarith [L62,L_mono (by norm_num) hx]
    · exact le_rfl
  · intro x hx
    rw [firstRate_eq hx]
    linarith [rem75 hg hx]
  · intro x hx
    rw [firstRate_eq (by linarith : 0.75 ≤ x)]
    linarith [rem84 hg hx]
  · intro x hx
    rw [firstRate_eq (by linarith : 0.75 ≤ x)]
    linarith [rem100 hg hx]

end Quantitative.Code
#print axioms Quantitative.Code.KL_parameter
#print axioms Quantitative.Code.firstRate_bound
#print axioms Quantitative.Code.rate_envelope

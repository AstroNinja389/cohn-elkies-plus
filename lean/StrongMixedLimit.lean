import StrongCodeLimit
import StrongMixed

/-! Composition of the two-list and small-deficit estimates at limiting
parameters. Only the existence and scalar bounds for the input code
kernels are used here, with no incidence inequality as an assumption. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace Quantitative.Code

theorem lower_cutoff {c η : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hη : 0 < η) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ c ∧ (r = 0 ∨ r < c) ∧
      log (1-r^2)/2 ≤ log (1-c^2)/2+η := by
  rcases hc.eq_or_lt with h | h
  · exact ⟨0,le_rfl,h.le,Or.inl rfl,by rw [← h]; linarith⟩
  have hh : ContinuousAt (fun x : ℝ => log (1-x^2)/2) c :=
    ((show ContinuousAt (fun x : ℝ => 1-x^2) c from
      (continuous_const.sub (continuous_id.pow 2)).continuousAt).log
        (show 1-c^2 ≠ 0 by nlinarith)).div_const 2
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hh η hη
  let r := max 0 (c-δ/2)
  have hr : r < c := max_lt h (by linarith)
  have hdr : dist r c < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (0:ℝ) (c-δ/2)]
  have he' := he hdr
  rw [Real.dist_eq, abs_lt] at he'
  exact ⟨r,le_max_left _ _,hr.le,Or.inr hr,by linarith⟩

/-- Attainment of a limiting incidence exponent. The definition allows
arbitrarily small relaxations of the three angular thresholds. -/
def Attains (a b c T : ℝ) : Prop :=
  ∀ A B r t : ℝ, a < A → b < B → 0 ≤ r → (r = 0 ∨ r < c) → t < T →
    ∃ᶠ m : ℕ in atTop, ¬ UniformCount m A B r t

theorem Attains.bound {a b c T F G : ℝ} (h : Attains a b c T)
    (p : KernelRate a F) (q : KernelRate b G)
    (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (ha : a < 1) :
    T ≤ F + G + log (1-c^2)/2 := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r,hr,hru,hgap,hlog⟩ := lower_cutoff hc (hca.trans_lt ha)
    (show 0 < η/2 by positivity)
  obtain ⟨A,B,hA,hB,hu⟩ := rate_incidence p q hr (hru.trans hca) (hru.trans hcb)
    ha (show 0 < η/2 by positivity)
  by_contra! hT
  exact (h A B r _ hA hB hr hgap (show F+G+log (1-r^2)/2+η/2 < T by linarith))
    (hu.mono fun _ hi => not_not.mpr hi)

end Quantitative.Code

namespace Quantitative.Angle
open Quantitative.Code Quantitative.FourPoint

def cutoffAt (x : ℝ) := 1-1/(2*x)

def SphereRates (g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 1/2 < x → KernelRate (cutoffAt x) (L x + g x)

theorem mixed_limit {g : ℝ → ℝ} (hg : Remainder g) (hs : SphereRates g)
    {Y Z r w : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0.92 ≤ r) (hr' : r ≤ 1) (hw : 0.75 ≤ w)
    (C D H M T : ℝ) (hc : Z-H/2 ≤ C) (hcd : 0 ≤ C*D) (hH : 0 ≤ H)
    (hM : 1/(2*w) ≤ M) (hB : 0 < residual Y Z C D)
    (hcost : deficit Y Z (residual Y Z C D) H r w M < 0.021)
    (hcount :
      let x := diagonal (Y+Z) C D
      let y := diagonal (Y+Z) C (-D)
      Attains (cutoffAt x) (cutoffAt y) (cosine x y (mixed Y Z C D)) T) :
    T - M*H ≤ model w r Y Z + 4.4 * exp (-8*reference r w) := by
  apply mixed_count hg hY hZ hr hr' hw C D H M T hc hcd hH hM hB hcost
  intro x y q hx hy hq
  have hx' : 0 < x := by linarith
  exact hcount.bound (hs x hx) (hs y hy) (by unfold cosine; positivity)
    (le_min_iff.mp hq).1 (le_min_iff.mp hq).2
    (by change 1-1/(2*x) < 1; exact sub_lt_self _ (by positivity))

end Quantitative.Angle
#print axioms Quantitative.Code.lower_cutoff
#print axioms Quantitative.Code.Attains.bound
#print axioms Quantitative.Angle.mixed_limit

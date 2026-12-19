import StrongDualPrimitive

/-! Continuation over the lower boundary of the strip. Use the
involution to remove the apparent singularity at -2i. -/
noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

def wall : Set ℂ := Complex.im ⁻¹' Icc (-2) 0
def fullZ (w : ℂ) := if -2 < w.im then Z w else (Z (dual w))⁻¹
def fullH (w : ℂ) := if -2 < w.im then H w else H (dual w)-Complex.log (Z (dual w))

theorem dual_wall {w : ℂ} (hw : w ∈ wall) : dual w ∈ wall := by
  change -2 ≤ (dual w).im ∧ (dual w).im ≤ 0
  rw [dual_im]
  constructor <;> linarith [hw.1,hw.2]

theorem upper_eq {w : ℂ} (hw : w ∈ strip) :
    fullZ w = Z w ∧ fullH w = H w := by
  have hh : -2 < w.im := (abs_lt.mp (show |w.im| < 2 from hw)).1
  simp [fullZ,fullH,hh]

theorem lower_eq {w : ℂ} (hw : dual w ∈ strip) :
    fullZ w = (Z (dual w))⁻¹ ∧ fullH w = H (dual w)-Complex.log (Z (dual w)) := by
  by_cases hn : -2 < w.im
  · have hl := (abs_lt.mp (show |(dual w).im| < 2 from hw)).1
    rw [dual_im] at hl
    have hu : w ∈ overlap := ⟨hn,by linarith⟩
    have he := Z_dual (overlap_dual hu)
    have hh := H_dual (overlap_dual hu)
    rw [dual_dual] at he hh
    exact ⟨(upper_eq (overlap_strip hu)).1.trans he,(upper_eq (overlap_strip hu)).2.trans hh⟩
  simp [fullZ,fullH,hn]

theorem lower_strip {w : ℂ} (hw : w ∈ wall) (hy : w.im ≤ -1) : dual w ∈ strip := by
  change |(dual w).im| < 2
  rw [dual_im,abs_lt]
  constructor <;> linarith [hw.1]

theorem upper_strip {w : ℂ} (hw : w ∈ wall) (hy : -1 ≤ w.im) : w ∈ strip := by
  change |w.im| < 2
  rw [abs_lt]
  constructor <;> linarith [hw.2]

theorem full_diff {w : ℂ} (hw : w ∈ wall) :
    DifferentiableAt ℂ fullZ w ∧ DifferentiableAt ℂ fullH w ∧ 0 < (fullZ w).re := by
  rcases le_total (-1) w.im with hy | hy
  · have hs := upper_strip hw hy
    refine ⟨(Z_diff hs).congr_of_eventuallyEq ?_,
      (H_deriv hs).differentiableAt.congr_of_eventuallyEq ?_,by rw [(upper_eq hs).1]; exact Z_pos hs⟩
    · filter_upwards [strip_domain.isOpen.mem_nhds hs] with v hv using (upper_eq hv).1
    · filter_upwards [strip_domain.isOpen.mem_nhds hs] with v hv using (upper_eq hv).2
  have hs := lower_strip hw hy
  have hd := (dual_deriv w).differentiableAt
  have he := hd.continuousAt.eventually (strip_domain.isOpen.eventually_mem hs)
  have hz := (Z_diff hs).comp w hd
  have hl := hz.clog (Complex.mem_slitPlane_iff.mpr (.inl (Z_pos hs)))
  refine ⟨(hz.inv (Z_ne hs)).congr_of_eventuallyEq ?_,
    (((H_deriv hs).differentiableAt.comp w hd).sub hl).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [he] with v hv using (lower_eq hv).1
  · filter_upwards [he] with v hv using (lower_eq hv).2
  rw [(lower_eq hs).1,Complex.inv_re]
  exact div_pos (Z_pos hs) (Complex.normSq_pos.mpr (Z_ne hs))

theorem log_invert {z : ℂ} (hz : 0 < z.re) : Complex.log z⁻¹ = -Complex.log z :=
  Complex.log_inv z (Complex.arg_lt_pi_iff.mpr (.inl hz.le)).ne

theorem full_dual {w : ℂ} (hw : w ∈ wall) :
    fullZ (dual w) = (fullZ w)⁻¹ ∧ fullH (dual w) = fullH w-Complex.log (fullZ w) := by
  rcases le_total (-1) w.im with hy | hy
  · have hs := upper_strip hw hy
    obtain ⟨hz,hh⟩ := upper_eq hs
    have he := lower_eq (w := dual w) (by rwa [dual_dual])
    rwa [dual_dual,← hz,← hh] at he
  have hs := lower_strip hw hy
  obtain ⟨hz,hh⟩ := upper_eq hs
  rw [hz,hh,(lower_eq hs).1,(lower_eq hs).2,inv_inv,log_invert (Z_pos hs),sub_neg_eq_add,
    sub_add_cancel]
  exact ⟨rfl,rfl⟩

end Quantitative.Central
#print axioms Quantitative.Central.full_diff
#print axioms Quantitative.Central.full_dual

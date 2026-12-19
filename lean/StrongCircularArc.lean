import StrongCentralIntegral

noncomputable section
open Real Set
namespace Quantitative.Central

def R : ℝ := 1.44
def top (c : ℝ) := c + √(R^2+c^2)
def side (c e y : ℝ) : ℂ := Path.xy (e*√(R^2+2*c*y-y^2)) y
def arc (c : ℝ) := side c (-1) '' Icc 0 (top c) ∪ side c 1 '' Icc 0 (top c)

theorem side_cont (c e : ℝ) : Continuous (side c e) := by
  unfold side Path.xy
  fun_prop

theorem top_eq (c : ℝ) : R^2+2*c*top c-(top c)^2 = 0 := by
  unfold top
  linarith only [sq_sqrt (show 0 ≤ R^2+c^2 by positivity)]

theorem top_bound {c : ℝ} (_hc : 0 ≤ c) (hu : c ≤ 2.243) : top c ≤ 4.91 := by
  unfold top
  rw [← le_sub_iff_add_le',sqrt_le_iff]
  unfold R
  constructor <;> nlinarith

theorem arc_compact (c : ℝ) : IsCompact (arc c) :=
  (isCompact_Icc.image (side_cont _ _)).union (isCompact_Icc.image (side_cont _ _))

theorem arc_connected {c : ℝ} (hc : 0 ≤ c) : IsPreconnected (arc c) := by
  have hh (e : ℝ) : Path.xy 0 (top c) ∈ side c e '' Icc 0 (top c) := by
    refine ⟨top c,⟨by unfold top; positivity,le_rfl⟩,?_⟩
    rw [side,top_eq,sqrt_zero,mul_zero]
  exact IsPreconnected.union _ (hh _) (hh _)
    (isPreconnected_Icc.image _ (side_cont _ _).continuousOn)
    (isPreconnected_Icc.image _ (side_cont _ _).continuousOn)

theorem arc_ends {c : ℝ} (hc : 0 ≤ c) : (↑(-R):ℂ) ∈ arc c ∧ (R:ℂ) ∈ arc c := by
  have hu : 0 ∈ Icc 0 (top c) := ⟨le_rfl,by unfold top; positivity⟩
  have he (e : ℝ) : side c e 0 = ↑(e*R) := by
    simp [side,Path.xy,sqrt_sq (show 0 ≤ R by norm_num [R])]
  exact ⟨.inl ⟨0,hu,by rw [he,neg_one_mul]⟩,.inr ⟨0,hu,by rw [he,one_mul]⟩⟩

theorem arc_geom {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 2.243) {v : ℂ} (hv : v ∈ arc c) :
    0 ≤ v.im ∧ ‖v‖^2 = R^2+2*c*v.im ∧ ‖v‖ ≤ 4.91 := by
  have hs : ∃ e y : ℝ, e^2 = 1 ∧ y ∈ Icc 0 (top c) ∧ v = side c e y := by
    rcases hv with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · exact ⟨-1,y,by norm_num,hy,rfl⟩
    exact ⟨1,y,by norm_num,hy,rfl⟩
  obtain ⟨e,y,he,hy,rfl⟩ := hs
  have hh : 0 ≤ R^2+2*c*y-y^2 := by
    rcases le_total y c with h | h
    · nlinarith [hy.1,sq_nonneg R]
    nlinarith [top_eq c,hy.2]
  have hw : ‖side c e y‖^2 = R^2+2*c*y := by
    rw [Complex.sq_norm,Complex.normSq_apply,side,Path.xy_re,Path.xy_im,← pow_two,
      mul_pow,he,sq_sqrt hh]
    ring
  refine ⟨by simpa only [side,Path.xy_im] using hy.1,by simpa only [side,Path.xy_im] using hw,?_⟩
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 4.91)
  rw [hw]
  linarith only [top_eq c,mul_le_mul_of_nonneg_left hy.2 hc,
    pow_le_pow_left₀ (hy.1.trans hy.2) (top_bound hc hu) 2]

end Quantitative.Central
#print axioms Quantitative.Central.arc_connected
#print axioms Quantitative.Central.arc_geom

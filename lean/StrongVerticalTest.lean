import StrongVerticalPeak
import StrongTestReduction

noncomputable section
open Real Set Quantitative.Central Quantitative.Tail
open Complex (I)
namespace Quantitative.Saddle

theorem vertical_test (δ : ℝ) : Vertical (test δ) := by
  constructor
  · intro w _
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Filter.Eventually.of_forall fun _ => by unfold test; fun_prop
  intro y _
  simp [axis,test,sq,Complex.mul_re,Complex.mul_im]

theorem test_slope (δ y : ℝ) : (deriv (test δ) (axis y)).im = 2*δ*(y-1) := by
  have hh := hasDerivAt_id' (axis y)
  have he := ((hh.fun_pow 2).const_mul (-(δ:ℂ))).fun_sub (hh.const_mul (2*I*δ))
  unfold test
  rw [he.deriv]
  norm_num [axis,Complex.mul_re,Complex.mul_im]
  ring

def testC (δ y : ℝ) := 2*radius δ y/π

theorem testC_eq (δ y : ℝ) :
    testC δ y = axisR y + 2*δ*(y-1)/dz y := by
  unfold testC radius dz
  field_simp

theorem test_station (δ : ℝ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 2) :
    (deriv (fullH+test δ) (axis y)).im = testC δ y*dz y := by
  have hn : dz y ≠ 0 := ne_of_lt ((dz_bound hy).trans_lt (by norm_num))
  rw [((verticalH.analytic _ (axis_wall hy)).differentiableAt.hasDerivAt.add
    ((vertical_test δ).analytic _ (axis_wall hy)).differentiableAt.hasDerivAt).deriv,
    Complex.add_im,H_deriv_im hy,test_slope,testC_eq,add_mul,div_mul_cancel₀ _ hn]

theorem phase_test (δ y : ℝ) :
    phase (test δ) (radius δ y) (-y) = horizontal (fullH+test δ) (testC δ y) y := by
  funext s
  unfold phase
  dsimp only
  rw [show test δ (dual (Path.xy s (-y))) = test δ (Path.xy s (-y)) from
    congrFun (self_dual δ) _]
  rfl

theorem auxiliary {δ b : ℝ} (hd : 0 < δ) (hu : δ ≤ 1e-10) (hb : 0 < b)
    (hh : ∀ y ∈ Icc (0:ℝ) 2, ∀ s : ℝ,
      (horizontal (fullH+test δ) (testC δ y) y s).re -
        (horizontal (fullH+test δ) (testC δ y) y 0).re ≤ -b*s^2) :
    ∃ p, TestData δ threshold p (radius δ) := by
  have hc : ContinuousOn (testC δ) (Icc 0 2) :=
    (continuousOn_const.mul (radius_cont δ)).div_const _
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨p,hp⟩ := (verticalH.add (vertical_test δ)).peaks hb (M := max M 0) (le_max_right _ _)
  refine ⟨p,test_data hd hu ?_⟩
  intro y hy _
  rw [phase_test]
  exact hp _ hy _ (by rw [← Real.norm_eq_abs]; exact (hM y hy).trans (le_max_left _ _))
    (test_station δ hy) (hh y hy)

end Quantitative.Saddle
#print axioms Quantitative.Saddle.auxiliary

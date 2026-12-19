import StrongLens

noncomputable section
open Real MeasureTheory Metric Filter
namespace Quantitative.Code

variable {m : ℕ} {x δ c R : ℝ}

def unitVol (m : ℕ) := volume.real (ball (0 : Space m) 1)

theorem unitVol_pos (m : ℕ) : 0 < unitVol m := by
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem ball_real (a : Space m) (hx : 0 ≤ x) :
    volume.real (closedBall a (√x)) = x^(m+2) * unitVol m := by
  have hh : (√x)^(2*m+4) = x^(m+2) := by
    rw [show 2*m+4 = 2*(m+2) by omega,pow_mul,sq_sqrt hx]
  rw [Measure.addHaar_real_closedBall volume _ (sqrt_nonneg _),finrank_euclideanSpace_fin,hh]
  rfl

theorem annulus_measurable (a : Space m) : MeasurableSet (annulusAt x δ a) :=
  (show Continuous (fun z : Space m => ‖a-z‖^2) by fun_prop).measurable
    (measurableSet_Icc (a := x-δ) (b := x))

theorem annulus_subset (a : Space m) : annulusAt x δ a ⊆ closedBall a (√x) := by
  intro z hz
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact le_sqrt_of_sq_le hz.2

theorem annulus_finite (a : Space m) : volume (annulusAt x δ a) ≠ ⊤ :=
  (measure_mono (annulus_subset a)).trans_lt measure_closedBall_lt_top |>.ne

theorem annulus_upper (a : Space m) (hx : 0 ≤ x) :
    volume.real (annulusAt x δ a) ≤ x^(m+2) * unitVol m :=
  (measureReal_mono (annulus_subset a) measure_closedBall_lt_top.ne).trans_eq (ball_real _ hx)

theorem lens_volume (hc : 0 < c) (hu : c ≤ 1) (hd : 0 < δ)
    (o s : Space m) (hs : c*‖s‖^2 ≤ δ/8) (hr : R = x-‖s‖^2-δ/2)
    (he : 0 ≤ R-c*δ/8) (hp : (R-c*δ/8)^(m+2) ≤ R^(m+2)/4) :
    R^(m+2) * unitVol m / 2 ≤ volume.real
      (annulusAt x δ (o+s) ∩ annulusAt x δ (o-s)) := by
  have hr₀ : 0 ≤ R := by nlinarith
  have hf : volume (annulusAt x δ (o+s) ∩ annulusAt x δ (o-s)) ≠ ⊤ :=
    ne_top_of_le_ne_top (annulus_finite _) (measure_mono Set.inter_subset_left)
  have hh := measureReal_mono (μ := volume) (lens_cover hc hu hd o s hs hr hr₀)
    (by
      refine (measure_union_le _ _).trans_lt ?_ |>.ne
      refine ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf,?_⟩
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨measure_closedBall_lt_top,measure_closedBall_lt_top⟩))
  have ht := hh.trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [ball_real _ hr₀,ball_real _ he,ball_real _ he] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hp (unitVol_pos m).le]

end Quantitative.Code
#print axioms Quantitative.Code.unitVol_pos
#print axioms Quantitative.Code.ball_real
#print axioms Quantitative.Code.annulus_upper
#print axioms Quantitative.Code.lens_volume

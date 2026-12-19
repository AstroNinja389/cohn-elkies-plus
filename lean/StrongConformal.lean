import StrongSlitOrigin
import StrongSlitArc
import StrongMovingContour

/-! The explicit conformal perturbation gives the central deformation.
Only a first-order upper bound for the background potential is used here. -/
noncomputable section
open Real Set Filter Topology
open Complex (I)
namespace Quantitative.Central

theorem Φ_small {v : ℂ} (hv : ‖zeta v‖ ≤ α*R) : ‖Φ v‖ ≤ 0.58 := by
  rw [Φ,norm_mul,Complex.norm_I,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,norm_pow,
    show ‖(3:ℂ)‖ = 3 by norm_num]
  have ha : 0 ≤ 1-A := by norm_num [A,α,R]
  rw [abs_of_nonneg ha]
  refine (add_le_add (mul_le_mul_of_nonneg_left hv ha)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 3) (by norm_num))).trans ?_
  norm_num [A,α,R]

theorem Φ_arc {v : ℂ} (hv : v ∈ arc center) : ‖Φ v‖ ≤ 0.58 ∧ (Φ v).re = 0 := by
  obtain ⟨x,hx,hu⟩ := (zeta_arc hv).2
  refine ⟨Φ_small (by rw [hx,Complex.norm_real,Real.norm_eq_abs]; exact hu),?_⟩
  rw [Φ,hx,Complex.I_mul_re,← Complex.ofReal_mul,← Complex.ofReal_pow]
  rw [Complex.sub_im,Complex.ofReal_im,← Complex.ofReal_ofNat (n := 3),← Complex.ofReal_div,
    Complex.ofReal_im,sub_zero,neg_zero]

theorem Q_diff {v : ℂ} (h : v.im ≠ 0 ∨ |v.re| < R) : DifferentiableAt ℂ Q v := by
  have hd := zeta_diff h
  unfold Q correction Φ cubic
  fun_prop

theorem Q_cont {v : ℂ} (hv : v ∈ arc center) : ContinuousAt Q v := by
  have hc := (zeta_arc hv).1
  unfold Q correction Φ cubic
  fun_prop

def localUpper (U : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ 0.005 → 0 ≤ w.im → (U w-U 0).re ≤ -(J+β)*w.im+1e-24

theorem central_moves {U : ℂ → ℂ} (hd : ∀ w ∈ strip, |w.re| < 1 → DifferentiableAt ℂ U w)
    (hu : localUpper U) : Moves U Q center := by
  refine ⟨center_bounds.1,center_bounds.2,hd,fun _ => Q_diff,fun _ => Q_cont,?_⟩
  intro v hv
  obtain ⟨hy,he,hn⟩ := arc_geom center_bounds.1 center_bounds.2 hv
  have hi : 0 ≤ ((scale:ℂ)*v).im := by
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg scale_pos.le hy
  have hl := H_primitive.arc (c := center) (by linarith [center_bounds.2]) hy he hn
    (Φ_arc hv).1 (Φ_arc hv).2 Q_gain (hu _ (scaled_norm hn) hi)
  have hs : (scale:ℂ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  have hp : perturbed U Q 0 (scale*v) = localP v (Φ v) (U (scale*v)-U 0) (Q 0) := by
    simp [perturbed,offset,localP,hs,Q]
  rw [contourRate,hp]
  exact hl.trans_lt (by linarith [height_bounds.1])

theorem central_crossing {U : ℂ → ℂ} (hd : ∀ w ∈ strip, |w.re| < 1 → DifferentiableAt ℂ U w)
    (hu : localUpper U) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, crossing (perturbed U Q σ) (-(scale*R)) (scale*R) (-4.32e-11) :=
  (central_moves hd hu).crossing_small

end Quantitative.Central
#print axioms Quantitative.Central.central_crossing

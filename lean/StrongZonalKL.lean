import StrongZonalMargin

noncomputable section
open Real Filter Topology Quantitative.Angle Quantitative.Zonal
namespace Quantitative.Code

def coords {d : ℕ} (x : Directions d) : Vec (2*d+4) := (x : Space d).ofLp

theorem coords_prod {d : ℕ} (x y : Directions d) :
    Zonal.prod (coords x) (coords y) = dot x y := by
  rw [dot,axis,PiLp.inner_apply]
  simp [Zonal.prod,coords,mul_comm]

theorem code_size {d : ℕ} {I : Type} [Fintype I] (v : I → Directions d)
    {t A : ℝ} (ht : 0 < t) (hu : t < 1) (ha : 0 ≤ A) (m : ℕ)
    (hh : A < Zonal.factor m*slopeParam t) (hv : Separated dot A v) :
    (Fintype.card I:ℝ) ≤ total m (slopeParam t)^2/(Zonal.factor m*slopeParam t-A)*
      ((1+degreeParam t)/degreeParam t)*exp (dim d*KL (degreeParam t)) := by
  have he := finite_entropy ht hu ha m hh (fun i => coords (v i)) (by omega)
    (fun i => (coords_prod (v i) (v i)).trans (hv.diag i))
    (fun i j hij => (coords_prod (v i) (v j)).le.trans (hv.off i j hij))
  simpa only [dim,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using he

theorem kl_rate : KLRate := by
  intro t ht hu _ η hη
  have hx : 1/2 < 0.5+t/(1-t)^2 := by
    have hh : 0 < 1-t := by linarith
    linarith [show 0 < t/(1-t)^2 by positivity]
  obtain ⟨s,A,hs,hs',ha,h₁,h₂,hl⟩ := margin ht hu (show 0 < η/2 by positivity)
  obtain ⟨m,hm⟩ := factor_exists h₂
  rw [← cutoff_identity ht hu] at h₁
  have ho : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hδ⟩ := (ho.and ((allow_eventually hx h₁).filter_mono nhdsWithin_le_nhds)).exists
  let c := total m (slopeParam s)^2/(Zonal.factor m*slopeParam s-A)*((1+degreeParam s)/degreeParam s)
  have hc : 0 ≤ c := by
    have hh := sub_pos.mpr hm
    have hp := degree_pos hs hs'
    unfold c
    positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [absorb c (show 0 < η/2 by positivity)] with d hh
  intro I _ v hv
  have hf := code_size _ hs hs' ha.le m hm (hv.directions hδ ha)
  have he : c ≤ exp (dim d*(η/2)) :=
    (le_mul_of_one_le_right hc (by nlinarith [Nat.cast_nonneg (α := ℝ) d])).trans hh
  refine hf.trans ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold degreeParam at *; linarith only [hl]) (dim_pos d).le

end Quantitative.Code
#print axioms Quantitative.Code.kl_rate

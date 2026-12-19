import StrongCutAvoidance

/-! Compactness transfers the strict estimate on the limiting arc
to a contour for one fixed positive displacement of the cuts. -/
noncomputable section
open Real Set Filter Topology Quantitative.FourPoint
open Complex (I)
namespace Quantitative.Central

def offset (σ : ℝ) (w : ℂ) := w/scale - I*σ
def perturbed (U Q : ℂ → ℂ) (σ : ℝ) (w : ℂ) :=
  U w-U 0-I*β*w-γ*w^2+height*(Q (offset σ w)-Q (-I*σ))

theorem offset_mem {σ : ℝ} {w : ℂ} (hw : w ∈ legal σ) :
    (offset σ w).im ≠ 0 ∨ |(offset σ w).re| < R := by
  rw [offset,Complex.sub_im,Complex.div_ofReal_im,Complex.I_mul_im,Complex.ofReal_re,
    Complex.sub_re,Complex.div_ofReal_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,sub_zero]
  rcases hw.2 with h | h
  · exact .inl (sub_ne_zero.mpr (fun he => h (by
      rw [mul_comm]; exact (div_eq_iff scale_pos.ne').mp he)))
  exact .inr (by rw [abs_div,abs_of_pos scale_pos,div_lt_iff₀ scale_pos,mul_comm]; exact h)

def lane (σ : ℝ) : Set ℂ := {w ∈ legal σ | |w.re| < 1}

theorem lane_domain (σ : ℝ) : Path.Domain (lane σ) where
  isOpen := (legal_domain σ).isOpen.inter (isOpen_lt Complex.continuous_re.abs continuous_const)
  horizontal := by
    rintro w ⟨hw,hh⟩ x hx
    refine ⟨(legal_domain σ).horizontal _ hw x hx,?_⟩
    rw [Path.xy_re]
    have he := Path.between hx
    simp only [sub_zero] at he
    exact (sq_le_sq.mp he).trans_lt hh
  vertical := by
    rintro w ⟨hw,hh⟩ y hy
    exact ⟨(legal_domain σ).vertical _ hw y hy,by simp⟩

theorem moved_lane {σ : ℝ} (hp : 0 < σ) (hs : σ ≤ 1/4) {v : ℂ} (hy : 0 ≤ v.im)
    (hn : ‖v‖ ≤ 4.91) : |(moved σ v).re| < 1 := by
  have hh : |1-2*min σ v.im| ≤ 1 := by
    have := le_min hp.le hy
    have := min_le_left σ v.im
    rw [abs_le]
    constructor <;> linarith
  rw [moved,Complex.re_ofReal_mul,move,Path.xy_re,abs_mul,abs_of_pos scale_pos,abs_mul]
  have hw := (mul_le_of_le_one_left (abs_nonneg v.re) hh).trans
    ((Complex.abs_re_le_norm v).trans hn)
  exact (mul_le_mul scale_bounds.2 hw (by positivity) (by norm_num)).trans_lt (by norm_num)

structure Moves (U Q : ℂ → ℂ) (c : ℝ) : Prop where
  low : 0 ≤ c
  high : c ≤ 2.243
  base : ∀ w ∈ strip, |w.re| < 1 → DifferentiableAt ℂ U w
  diff : ∀ v : ℂ, v.im ≠ 0 ∨ |v.re| < R → DifferentiableAt ℂ Q v
  cont : ∀ v ∈ arc c, ContinuousAt Q v
  limit : ∀ v ∈ arc c, contourRate (perturbed U Q 0) (scale*v) < -4.32e-11

variable {U Q : ℂ → ℂ} {c : ℝ}

theorem Moves.chart (h : Moves U Q c) (σ : ℝ) :
    Chart (perturbed U Q σ) (lane σ) := by
  refine ⟨lane_domain σ,fun _ hw => hw.1.1,?_⟩
  intro w hw
  have hd : DifferentiableAt ℂ (offset σ) w := by unfold offset; fun_prop
  have hh := (h.diff _ (offset_mem hw.1)).comp w hd
  have hu := h.base w hw.1.1 hw.2
  unfold perturbed
  exact (((hu.sub_const _).sub (by fun_prop)).sub (by fun_prop)).add
    ((hh.sub_const _).const_mul _)

theorem rate_joint {p : ℝ × ℂ} {f : ℝ × ℂ → ℂ}
    (hf : ContinuousAt f p) (hs : f p ∈ strip)
    (hu' : ContinuousAt U (f p)) (hq : ContinuousAt Q (offset p.1 (f p)))
    (h₀ : ContinuousAt Q (-I*p.1)) :
    ContinuousAt (fun t => contourRate (perturbed U Q t.1) (f t)) p := by
  have ho : ContinuousAt (fun t : ℝ × ℂ => offset t.1 (f t)) p := by
    unfold offset
    fun_prop
  have hu := hu'.comp hf
  have ht := (H_deriv hs).continuousAt.comp hf
  have hz := (Z_diff hs).continuousAt.comp hf
  have hi := hq.comp (f := fun p : ℝ × ℂ => offset p.1 (f p)) ho
  have hj : ContinuousAt (fun p : ℝ × ℂ => Q (-I*p.1)) p :=
    h₀.comp (f := fun p : ℝ × ℂ => -I*p.1) (by fun_prop)
  have hp : ContinuousAt (fun p : ℝ × ℂ => H (f p) + perturbed U Q p.1 (f p)) p := by
    unfold perturbed
    exact ht.add ((((hu.sub continuousAt_const).sub (by fun_prop)).sub (by fun_prop)).add
      (continuousAt_const.mul (hi.sub hj)))
  exact rate_cont (z := fun t => Z (f t)) (a := fun t => (H (f t)+perturbed U Q t.1 (f t)).re) hz (Complex.continuous_re.continuousAt.comp hp) (Z_pos hs)

theorem Moves.cont_at (h : Moves U Q c) {v : ℂ} (hv : v ∈ arc c) :
    ContinuousAt (fun p : ℝ × ℂ => contourRate (perturbed U Q p.1) (moved p.1 p.2)) (0,v) := by
  let f (p : ℝ × ℂ) := moved p.1 p.2
  have hf : ContinuousAt f (0,v) := moved_cont.continuousAt
  have he : f (0,v) = scale*v := moved_zero (arc_geom h.low h.high hv).1
  have hs : f (0,v) ∈ strip := by
    rw [he]
    change |((scale:ℂ)*v).im| < 2
    exact ((Complex.abs_im_le_norm _).trans (scaled_norm (arc_geom h.low h.high hv).2.2)).trans_lt
      (by norm_num)
  have hn : (scale:ℂ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  have hq : ContinuousAt Q (offset (0:ℝ) (f (0,v))) := by
    simpa [he,offset,hn] using h.cont v hv
  have h₀ : ContinuousAt Q (-I*↑(0:ℝ)) := by
    simpa using (h.diff 0 (.inr (by simpa using R_pos))).continuousAt
  have hx : |(f (0,v)).re| < 1 := by
    rw [he]
    exact ((Complex.abs_re_le_norm _).trans (scaled_norm (arc_geom h.low h.high hv).2.2)).trans_lt
      (by norm_num)
  exact rate_joint (p := (0,v)) hf hs (h.base _ hs hx).continuousAt hq h₀

theorem Moves.uniform (h : Moves U Q c) :
    ∀ᶠ σ : ℝ in 𝓝 0, ∀ v ∈ arc c,
      contourRate (perturbed U Q σ) (moved σ v) < -4.32e-11 := by
  apply (arc_compact c).eventually_forall_of_forall_eventually
  intro v hv
  apply (h.cont_at hv).eventually (p := fun y => y < -4.32e-11)
  exact gt_mem_nhds (by
    change contourRate (perturbed U Q 0) (moved 0 v) < -4.32e-11
    rw [moved_zero (arc_geom h.low h.high hv).1]
    exact h.limit v hv)

theorem arc_cross {σ : ℝ} (hp' : 0 < σ) (hs : σ ≤ 1/4) (hl : 0 ≤ c) (hu : c ≤ 2.243)
    {P : ℂ → ℂ} {B : ℝ} (hd : Chart P (lane σ))
    (hh : ∀ v ∈ arc c, contourRate P (moved σ v) < B) :
    crossing P (-(scale*R)) (scale*R) B := by
  have hc : Continuous (moved σ) :=
    moved_cont.comp (f := fun z : ℂ => (σ,z)) (by fun_prop)
  unfold crossing
  refine ⟨lane σ,moved σ '' arc c,hd,?_,?_,?_,?_,?_⟩
  · intro s h
    refine ⟨⟨real_strip s,.inl (by rw [Complex.ofReal_im]; exact (mul_pos scale_pos hp').ne)⟩,?_⟩
    rw [Complex.ofReal_re,abs_lt]
    have hx : scale*R < 1 := by unfold R; linarith [scale_bounds.2]
    have hy := mul_pos scale_pos R_pos
    rcases mem_uIcc.mp h with hh | hh <;> constructor <;> linarith [hh.1,hh.2]
  · exact (arc_connected hl).image _ hc.continuousOn
  · exact ⟨_,(arc_ends hl).1,by rw [moved_real hp'.le,mul_neg]⟩
  · exact ⟨_,(arc_ends hl).2,moved_real hp'.le R⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨hy,_,hn⟩ := arc_geom hl hu hv
  exact ⟨⟨moved_legal hp' hs hl hu hv,moved_lane hp' hs hy hn⟩,hh _ hv⟩

theorem Moves.crossing_small (h : Moves U Q c) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, crossing (perturbed U Q σ) (-(scale*R)) (scale*R) (-4.32e-11) := by
  have he := h.uniform
  have hu : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ≤ 1/4 :=
    (show ∀ᶠ σ : ℝ in 𝓝 0, σ ≤ 1/4 from ge_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  filter_upwards [hp,hu,he.filter_mono nhdsWithin_le_nhds] with σ hp' hs hh
  exact arc_cross hp' hs h.low h.high (h.chart σ) hh

end Quantitative.Central
#print axioms Quantitative.Central.Moves.crossing_small

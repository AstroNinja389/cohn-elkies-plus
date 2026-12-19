import PaperStatement
import StrongTheorem

/-! Compare the independent mathematical statement with the committed theorem.
One can read the entire statement without importing the packing proof. -/
noncomputable section
open Real MeasureTheory Filter PackingBounds
open scoped FourierTransform SchwartzMap Topology
namespace PaperStatement
variable {d : ℕ}

theorem fourier_convention (f : 𝓢(E d, ℝ)) (F : 𝓢(E d, ℂ))
    (h : ∀ x, F x = (f x : ℂ)) (ξ : E d) :
    (𝓕 F) ξ = hat f ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold hat
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, h]
  exact mul_comm _ _

/-- Equality of the actual sets of quotients before taking an infimum. -/
theorem same_ratios (d : ℕ) : ratios d = fullQuotientSet d := by
  ext q
  constructor
  · rintro ⟨f,hzero,hpos,hsign,hq⟩
    let F : 𝓢(E d, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM f
    have hh := fourier_convention f F (fun _ => rfl)
    let g : FullAdmissible d :=
      { function := F
        real := fun _ => rfl
        fourier_real := by
          intro ξ
          obtain ⟨t,_,ht⟩ := hpos ξ
          rw [hh,ht,Complex.ofReal_im]
        fourier_nonneg := by
          intro ξ
          obtain ⟨t,h,ht⟩ := hpos ξ
          rwa [hh,ht,Complex.ofReal_re]
        fourier_zero_pos := by rwa [hh]
        outside_nonpos := hsign }
    refine ⟨g,?_⟩
    change f 0 / ((𝓕 F) 0).re = q
    rwa [hh]
  · rintro ⟨g,rfl⟩
    let f : 𝓢(E d, ℝ) := SchwartzMap.postcompCLM Complex.reCLM g.function
    have hh := fourier_convention f g.function (fun x => by
      change g.function x = ((g.function x).re : ℂ)
      exact Complex.ext rfl (g.real x))
    refine ⟨f,?_,?_,g.outside_nonpos,?_⟩
    · rw [← hh]
      exact g.fourier_zero_pos
    · intro ξ
      rw [← hh]
      exact ⟨_, g.fourier_nonneg ξ, Complex.ext rfl (g.fourier_real ξ)⟩
    · rw [← hh]
      rfl

theorem same_LP (d : ℕ) : LP d = fullLinearProgram d := by
  unfold LP fullLinearProgram CohnElkies.unitBallVolume
  rw [same_ratios,add_comm (1 : ℝ)]

theorem ratios_well_defined (d : ℕ) : (ratios d).Nonempty ∧ BddBelow (ratios d) := by
  rw [same_ratios,fullQuotientSet_eq_radial]
  exact ⟨CohnElkies.quotientSet_nonempty d,CohnElkies.quotientSet_bddBelow d⟩

theorem denominator_positive : ∀ᶠ d : ℕ in atTop, 0 < LP d := by
  simp only [same_LP,fullLinearProgram_eq_radial]
  exact CohnElkies.eventually_linearProgram_pos_of_sharpQuotient
    CohnElkies.sharpQuotientAsymptotic

/-- Scaling centers, radii and observation cubes preserves the fraction exactly. -/
theorem rescale (C : Set (E d)) (r L a : ℝ) (ha : 0 < a) :
    fraction ((fun x => a • x) '' C) (a * r) (a * L) = fraction C r L := by
  let S := {y : E d | ∀ i, |y i| ≤ a * L} ∩
    ⋃ x ∈ (fun x => a • x) '' C, Metric.ball x (a * r)
  have he : (fun y : E d => a • y) ⁻¹' S =
      {y : E d | ∀ i, |y i| ≤ L} ∩ ⋃ x ∈ C, Metric.ball x r := by
    ext y
    change ((∀ i, |(a • y) i| ≤ a * L) ∧ _) ↔ ((∀ i, |y i| ≤ L) ∧ _)
    apply and_congr
    · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha, mul_le_mul_iff_right₀ ha]
    · rw [Set.mem_iUnion₂,Set.mem_iUnion₂]
      constructor
      · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
        refine ⟨x,hx,?_⟩
        rwa [Metric.mem_ball,dist_smul₀,Real.norm_eq_abs,abs_of_pos ha,
          mul_lt_mul_iff_right₀ ha] at h
      · rintro ⟨x,hx,h⟩
        refine ⟨_,⟨x,hx,rfl⟩,?_⟩
        rw [Metric.mem_ball,dist_smul₀,Real.norm_eq_abs,abs_of_pos ha,
          mul_lt_mul_iff_right₀ ha]
        exact h
  have hv := Measure.addHaar_preimage_smul volume ha.ne' S
  rw [he,finrank_euclideanSpace_fin,abs_of_pos (by positivity)] at hv
  unfold fraction Measure.real
  rw [hv,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  change (volume S).toReal / (2 * (a * L)) ^ d =
    ((a ^ d)⁻¹ * (volume S).toReal) / (2 * L) ^ d
  rw [show 2 * (a * L) = a * (2 * L) by ring,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem same_density (hd : 0 < d) : Δ d = Quantitative.optimum d := by
  unfold Δ Quantitative.optimum iSup
  apply congrArg sSup
  ext u
  constructor
  · rintro ⟨r,C,hr,hsep,rfl⟩
    let a := Quantitative.radius d / r
    have ha : 0 < a := div_pos (Quantitative.radius_pos hd) hr
    have har : a * r = Quantitative.radius d := div_mul_cancel₀ _ hr.ne'
    let P : Quantitative.Packing d := {
      centers := (fun x => a • x) '' C
      sep := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
        have hn : x ≠ y := fun h => hxy (congrArg (fun z => a • z) h)
        rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ha,← har,
          show 2 * (a * r) = a * (2*r) by ring]
        exact mul_le_mul_of_nonneg_left (hsep hx hy hn) ha.le }
    have hmap : map (fun L : ℝ => a * L) atTop = atTop := by
      exact map_eq_of_inverse (fun L => a⁻¹ * L)
        (by ext L; exact mul_inv_cancel_left₀ ha.ne' L)
        (tendsto_id.const_mul_atTop ha) (tendsto_id.const_mul_atTop (inv_pos.mpr ha))
    have hc : P.fraction ∘ (fun L : ℝ => a * L) = fraction C r := by
      funext L
      have hh := rescale C r L a ha
      rw [har] at hh
      exact hh
    refine ⟨P,?_⟩
    rw [← hc, limsup_comp, hmap]
    rfl
  · rintro ⟨P,rfl⟩
    exact ⟨_,_,Quantitative.radius_pos hd,P.sep,rfl⟩

theorem constant_D : D = (2.15e-11 : ℝ) := by
  norm_num [D]

theorem constant_K : K / 2 = √(exp 1 / (2 * π)) := by
  have he : exp 1 / (2 * π) = (2 * exp 1 / π) / (2 : ℝ)^2 := by
    field_simp [Real.pi_ne_zero]
  rw [he, Real.sqrt_div (by positivity),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rfl

/-- The supremum is over a nonempty family with densities in [0,1]. -/
theorem density_bounds (hd : 0 < d) : Δ d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [same_density hd]
  have : Nonempty (Quantitative.Packing d) := ⟨⟨∅, by simp⟩⟩
  exact ⟨Quantitative.optimum_nonneg d,
    ciSup_le (fun p : Quantitative.Packing d => p.density_bounds.2)⟩

/-- Neither real limsup can be using a default value for an unbounded sequence. -/
theorem bounded_roots : ∀ᶠ d : ℕ in atTop,
    (Δ d / LP d) ^ (1 / (d : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
    Δ d ^ (1 / (d : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := Quantitative.exponential_improvement (c := 0) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,denominator_positive,hc] with d hd hl h
  have hdens := density_bounds hd
  have hh : Δ d ≤ LP d := by
    rw [same_density hd,same_LP]
    simpa using h
  have he : 0 ≤ 1 / (d : ℝ) := by positivity
  have hdiv := div_nonneg hdens.1 hl.le
  exact ⟨⟨Real.rpow_nonneg hdiv _,
    Real.rpow_le_one hdiv ((div_le_one hl).mpr hh) he⟩,
    ⟨Real.rpow_nonneg hdens.1 _,Real.rpow_le_one hdens.1 hdens.2 he⟩⟩

theorem equation_one : EquationOne := by
  have he : ∀ᶠ d : ℕ in atTop, Δ d = Quantitative.optimum d := by
    filter_upwards [eventually_gt_atTop 0] with d hd using same_density hd
  have h₁ := limsup_congr (u := fun d : ℕ => (Δ d / LP d) ^ (1 / (d : ℝ)))
    (v := fun d => (Quantitative.optimum d / fullLinearProgram d) ^ (1 / (d : ℝ)))
    (f := atTop) (by filter_upwards [he] with d hd; rw [hd,same_LP])
  have h₂ := limsup_congr (u := fun d : ℕ => Δ d ^ (1 / (d : ℝ)))
    (v := fun d => Quantitative.optimum d ^ (1 / (d : ℝ)))
    (f := atTop) (by filter_upwards [he] with d hd; rw [hd])
  unfold EquationOne
  rw [h₁,h₂,constant_D,constant_K]
  exact Quantitative.four_point_bound

theorem corollary : Corollary := by
  intro c _ hc
  rw [constant_D] at hc
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop 0,Quantitative.exponential_improvement hc] with d hd h
  rwa [same_density hd, same_LP]

end PaperStatement

#check @Quantitative.four_point_bound
#check @Quantitative.exponential_improvement
#print axioms Quantitative.four_point_bound
#print axioms Quantitative.exponential_improvement
#print axioms PaperStatement.same_ratios
#print axioms PaperStatement.same_density
#print axioms PaperStatement.ratios_well_defined
#print axioms PaperStatement.denominator_positive
#print axioms PaperStatement.bounded_roots
#print axioms PaperStatement.equation_one
#print axioms PaperStatement.corollary

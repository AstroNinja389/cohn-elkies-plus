import StrongHitCount

/-! Averaging the annular estimate over translations. -/
noncomputable section
open Real MeasureTheory Filter Finset Quantitative.Angle
namespace Quantitative.Code

variable {m : ℕ} {I : Type} [Fintype I] {x δ A t T F : ℝ}

def pairRegions (v : I → Space m) (t : ℝ) (U : I → Set (Space m))
    (p : ↥(closePairs v t)) := U p.val.1 ∩ U p.val.2

theorem pair_hits (v : I → Space m) (t : ℝ) (U : I → Set (Space m)) (z : Space m) :
    (hits (pairRegions v t U) z).card ≤
    (closePairs (fun i : hits U z => v i.val - z) t).card := by
  let J := ↥(hits (pairRegions v t U) z)
  let K := ↥(closePairs (fun i : hits U z => v i.val-z) t)
  have he (j : J) : z ∈ U j.val.val.1 ∩ U j.val.val.2 :=
    (mem_hits (U := pairRegions v t U) (i := j.val)).mp j.property
  let f (j : J) : K :=
    ⟨(⟨j.val.val.1,mem_hits.mpr (he j).1⟩,⟨j.val.val.2,mem_hits.mpr (he j).2⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        dsimp only
        rw [sub_sub_sub_cancel_right]
        exact (Finset.mem_filter.mp j.val.property).2⟩⟩
  have hi : Function.Injective f := by
    intro i j h
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun b : K => b.val.1.val) h)
      (congrArg (fun b : K => b.val.2.val) h)))
  simpa only [J,K,Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem translate_count (v : I → Space m)
    (hv : ∀ i j, i ≠ j → 1 ≤ ‖v i-v j‖^2)
    (ha : Allow x A δ) (hx : 1/2 < x) (hd : 0 < δ)
    (hA : cutoffAt x < A) (h : ListBound m A (cutoffAt x) F)
    (ht : 1 ≤ t) (hu : t+2*δ ≤ 2*x) (ht' : t ≤ T) (ho : Observation m x δ T) :
    ((closePairs v t).card : ℝ) * ((x-T)^(m+2) * unitVol m / 2) ≤
      Fintype.card I * (x^(m+2) * unitVol m) * exp (dim m * (F+(log t-log x)/2+δ)) := by
  let U := fun i => annulusAt x δ (v i)
  let W := pairRegions v t U
  have hf (i : I) : volume (U i) ≠ ⊤ := annulus_finite _
  have hw (j : ↥(closePairs v t)) : volume (W j) ≠ ⊤ :=
    ne_top_of_le_ne_top (hf j.val.1) (measure_mono Set.inter_subset_left)
  rw [← Fintype.card_coe]
  refine hit_comparison U W (fun _ => annulus_measurable _) hf
    (fun _ => (annulus_measurable _).inter (annulus_measurable _)) hw
    (fun i => annulus_upper _ (by linarith)) (fun j => ho _ _
      (((Finset.mem_filter.mp j.property).2).trans ht')) (exp_pos _).le ?_
  intro z
  let w := fun i : hits U z => v i.val-z
  have hn (i : hits U z) : x-δ ≤ ‖w i‖^2 ∧ ‖w i‖^2 ≤ x := (mem_hits (U := U) (i := i.val)).mp i.property
  have hh : Thin w x δ := by
    constructor
    · intro i
      exact abs_le.mpr ⟨by linarith [(hn i).1],by linarith [(hn i).2]⟩
    · intro i j hij
      unfold w
      rw [sub_sub_sub_cancel_right]
      exact le_trans (by linarith) (hv _ _ (fun he => hij (Subtype.ext he)))
  have hb := annular_count w ha hx hd hA hh (fun i => (hn i).2) h ht hu
  rw [Fintype.card_coe] at hb
  exact (Nat.cast_le.mpr (pair_hits v t U z)).trans hb

end Quantitative.Code
#print axioms Quantitative.Code.pair_hits
#print axioms Quantitative.Code.translate_count

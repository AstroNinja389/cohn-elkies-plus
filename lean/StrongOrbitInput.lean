import StrongOrbitBounds
import StrongOrbitRatio
import StrongOrbitDivide

noncomputable section
open Real Matrix MeasureTheory Quantitative.Code SpherePacking.Alternative
namespace Quantitative.Orbit

variable {m : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {L s γ d D : ℝ}

/-- The projections Q are only witnesses. They need no continuity or
measurability and need not be equivariant under any group. -/
theorem input (T : Matrix I J ℝ) (B : S (2*m+4) → Matrix I J ℝ)
    (Q : S (2*m+4) → Matrix J J ℝ) (ht : Tᵀ*T = 1)
    (hb : ∀ x y, (B x)ᵀ*B y = dot x y • (1 : Matrix J J ℝ))
    (hq : ∀ x, Scaled (Q x) 1 d) (he : ∀ x, Tᵀ*B x*Q x = √L • Q x)
    (hs : 0 < s) (hs' : s < 1) (hg : 0 < γ) (hl : s+γ ≤ L) (hd : 0 < d)
    (hD : 2 * ((Fintype.card J : ℝ)/d) ≤ D) :
    ∃ b, Input (probability (Ambient (2*m+4))) dot b s γ D := by
  let W := fun x => Tᵀ * B x - √L • (1 : Matrix J J ℝ)
  have hw (i j : J) : Regular onSphere (fun x => W x i j) :=
    (Regular.sum Finset.univ (fun l x => T l i * B x l j)
      (fun l _ => (Regular.const _).mul (regular_matrix B hb l j))).sub (Regular.const _)
  have hz (x) : W x * Q x = 0 := by
    unfold W
    rw [Matrix.sub_mul,he,Matrix.smul_mul,Matrix.one_mul,sub_self]
  have hr : 1 < Module.rank ℝ (Ambient (2*m+4)) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < 2*m+4 by omega)
  obtain ⟨P,c,k,hk,hp,_,h,h₀,hc,hm⟩ := selection hr W Q d hw hq hz
  have he' (x) : Tᵀ * B x * P x = √L • P x := by
    have hu := h₀ x
    unfold W at hu
    rwa [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] at hu
  obtain ⟨hpos,hsize⟩ := ratio (probability (Ambient (2*m+4))) hd hk
    (fun i j => (hp i j).cont) h hm hD
  have hsh := overlap_shift P T B hp ht hb (fun x => (h x).symm) he' (by linarith : 0 ≤ L) hl
  refine divide (overlap P) (haar_gram P hp) hsh hs hs' hg hpos
    (row_mean (overlap_cont P hp)) ?_ (overlap_diag P c h hc (hd.le.trans hk)) hsize
  intro x y
  rw [overlap,(h x).symm]
  exact (h x).overlap (h y)

end Quantitative.Orbit
#print axioms Quantitative.Orbit.input

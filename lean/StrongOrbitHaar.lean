import StrongOrbitShift
import OpenCEOrth

noncomputable section
open Real Matrix MeasureTheory Quantitative.Code SpherePacking.Alternative
namespace Quantitative.Orbit

variable {n : ℕ}

abbrev S (n : ℕ) := UnitSphere (Ambient n)
abbrev O (n : ℕ) := OrthogonalGroup n

def act (g : O n) (x : S n) := onSphere (orthogonalLinearIsometry g) x

theorem action_cont (n : ℕ) : Continuous (fun z : S n × O n => act z.2 z.1) :=
  ((orthogonalAction_joint_continuous n).comp
    (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))).subtype_mk _

theorem act_mul (g h : O n) (x : S n) : act (g*h) x = act g (act h x) :=
  Subtype.ext (orthogonalAction_mul _ _ _)

theorem act_dot (g : O n) (x y : S n) : dot (act g x) (act g y) = dot x y :=
  (orthogonalLinearIsometry g).inner_map_map _ _

def haar (F : S n → S n → ℝ) (x y : S n) :=
  ∫ g, F (act g x) (act g y) ∂(radialOrthogonalHaar n).inv

theorem rotate (F : S n → S n → ℝ) (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x y : S n) :
    haar F (onSphere R x) (onSphere R y) = haar F x y := by
  obtain ⟨h,rfl⟩ := (orthogonalIsometryEquiv n).surjective R
  change haar F (act h x) (act h y) = _
  unfold haar
  simp_rw [← act_mul]
  exact integral_mul_right_eq_self (fun g => F (act g x) (act g y)) h

theorem haar_gram {I J : Type} [Fintype I] [Fintype J] (P : S n → Matrix I J ℝ)
    (hp : ∀ i j, Regular onSphere (fun x => P x i j)) :
    FiniteGram (haar (fun x y => trace ((P x)ᵀ * (P y)))) := by
  have h := average_gram (fun ij : J × I => fun x => P x ij.2 ij.1)
    (fun ij => hp ij.2 ij.1) (fun g : O n => orthogonalLinearIsometry g)
    (action_cont n) (radialOrthogonalHaar n).inv
  simp only [Fintype.sum_prod_type] at h
  exact h

end Quantitative.Orbit
#print axioms Quantitative.Orbit.rotate
#print axioms Quantitative.Orbit.haar_gram

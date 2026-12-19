import StrongJetRound

namespace Quantitative.Model.Jet
variable {p q : Jet} {x y z : ℝ}

def full (p q : Jet) : Jet :=
  ⟨p.a*q.a,p.a*q.b+p.b*q.a,p.a*q.c+p.b*q.b+p.c*q.a,
    p.e*(q.size+q.e)+p.size*q.e+|p.b*q.c+p.c*q.b|+|p.c*q.c|,p.ok && q.ok⟩

instance : Mul Jet := ⟨fun p q => (p.full q).shrink⟩

theorem remainder (p q : Jet) (hz : |z| ≤ 1) :
    |p.poly z*q.poly z-(p.full q).poly z| ≤
      (↑|p.b*q.c+p.c*q.b|:ℝ)+↑|p.c*q.c| := by
  have he : p.poly z*q.poly z-(p.full q).poly z =
      ↑(p.b*q.c+p.c*q.b:ℤ)*z^3+↑(p.c*q.c:ℤ)*z^4 := by
    simp only [poly,full]
    push_cast
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (mono hz) (mono hz))

theorem Tracks.mul (hp : p.Tracks z x) (hq : q.Tracks z y) (hz : |z| ≤ 1) :
    (p*q).Tracks z (x*y) := by
  apply shrink_ok (p := p.full q) hz
  intro ho
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show (p.ok && q.ok) = true from ho)
  have he : x*y*B^2-(p.full q).poly z =
      (x*B-p.poly z)*(y*B)+p.poly z*(y*B-q.poly z)+(p.poly z*q.poly z-(p.full q).poly z) := by
    ring
  rw [he]
  have h₁ := mul_le_mul (hp ha) (hq.bound hz hb) (abs_nonneg _) ((abs_nonneg _).trans (hp ha))
  have h₂ := mul_le_mul (p.poly_bound hz) (hq hb) (abs_nonneg _)
    ((abs_nonneg _).trans (p.poly_bound hz))
  rw [← abs_mul] at h₁ h₂
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (p.remainder q hz)).trans ?_)
  simp only [full,Int.cast_add,Int.cast_mul,Int.cast_abs]
  exact le_of_eq (by ring)

end Quantitative.Model.Jet
#print axioms Quantitative.Model.Jet.Tracks.mul

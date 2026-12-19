import StrongJetBounds

namespace Quantitative.Model.Jet
variable {p q : Jet} {x y z : ℝ}

theorem round_error (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |(a:ℝ)-↑(a/b:ℤ)*b| ≤ (b:ℝ) := by
  have he : |a-a/b*b| ≤ b := by
    rw [show a-a/b*b = a%b by linarith [Int.ediv_mul_add_emod a b],
      abs_of_nonneg (Int.emod_nonneg _ hb.ne')]
    exact (Int.emod_lt_of_pos _ hb).le
  exact_mod_cast he

theorem upper_round (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ) ≤ (↑(a/b:ℤ)+1)*(b:ℝ) := by
  linarith only [(abs_le.mp (round_error a hb)).2]

def shrink (p : Jet) : Jet := ⟨p.a/B,p.b/B,p.c/B,p.e/B+4,p.ok⟩

theorem shrink_error (p : Jet) (hz : |z| ≤ 1) :
    |p.poly z-p.shrink.poly z*B| ≤ 3*(B:ℝ) := by
  let f (a : ℤ) : ℝ := a-↑(a/B:ℤ)*B
  have hh (a : ℤ) (n : ℕ) : |f a*z^n| ≤ (B:ℝ) := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)).trans
      (round_error a (by decide : 0 < B))
  have he : p.poly z-p.shrink.poly z*B = f p.a*z^0+f p.b*z^1+f p.c*z^2 := by
    simp only [f,poly,shrink]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hh p.a 0,hh p.b 1,hh p.c 2]

theorem shrink_ok (hz : |z| ≤ 1)
    (h : p.ok = true → |x*B^2-p.poly z| ≤ (p.e:ℝ)) : p.shrink.Tracks z x := by
  intro ho
  apply le_of_mul_le_mul_right _ B_pos
  rw [← abs_of_pos B_pos,← abs_mul,abs_of_pos B_pos]
  have he : (x*B-p.shrink.poly z)*B = x*B^2-p.poly z+(p.poly z-p.shrink.poly z*B) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (h ho) (p.shrink_error hz)).trans ?_)
  simp only [shrink,Int.cast_add,Int.cast_ofNat]
  linarith only [upper_round p.e (by decide : 0 < B)]

end Quantitative.Model.Jet
#print axioms Quantitative.Model.Jet.shrink_ok

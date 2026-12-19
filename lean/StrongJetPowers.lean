import StrongJetInv

namespace Quantitative.Model.Jet
variable {p q : Jet} {x y z : ℝ}

def rational (a b : ℤ) := raw (a*B/b) 0 0 1

theorem rational_ok (z : ℝ) (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (rational a b).Tracks z ((a:ℝ)/b) := by
  intro _
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  simp only [rational,raw,poly,Int.cast_zero,zero_mul,add_zero,Int.cast_one]
  apply le_of_mul_le_mul_right _ hh
  rw [show |(a:ℝ)/b*B-↑(a*B/b:ℤ)| *(b:ℝ) =
    |((a:ℝ)/b*B-↑(a*B/b:ℤ))*b| by rw [abs_mul _ (b:ℝ),abs_of_pos hh],one_mul]
  have he := round_error (a*B) hb
  rw [Int.cast_mul] at he
  rw [sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hh.ne']
  exact he

def sq (p : Jet) := p*p
def fourth (p : Jet) := p.sq.sq
def seventh (p : Jet) := p.fourth*p.sq*p
def sixteenth (p : Jet) := p.fourth.fourth

theorem Tracks.sq (hp : p.Tracks z x) (hz : |z| ≤ 1) : p.sq.Tracks z (x^2) := by
  rw [pow_two]
  exact hp.mul hp hz

theorem Tracks.fourth (hp : p.Tracks z x) (hz : |z| ≤ 1) : p.fourth.Tracks z (x^4) := by
  rw [show x^4 = (x^2)^2 by ring]
  exact (hp.sq hz).sq hz

theorem Tracks.seventh (hp : p.Tracks z x) (hz : |z| ≤ 1) : p.seventh.Tracks z (x^7) := by
  rw [show x^7 = x^4*x^2*x by ring]
  exact ((hp.fourth hz).mul (hp.sq hz) hz).mul hp hz

theorem Tracks.sixteenth (hp : p.Tracks z x) (hz : |z| ≤ 1) :
    p.sixteenth.Tracks z (x^16) := by
  rw [show x^16 = (x^4)^4 by ring]
  exact (hp.fourth hz).fourth hz

end Quantitative.Model.Jet
#print axioms Quantitative.Model.Jet.rational_ok
#print axioms Quantitative.Model.Jet.Tracks.sixteenth

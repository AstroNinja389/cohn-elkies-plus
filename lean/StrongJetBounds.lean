import StrongJet

namespace Quantitative.Model.Jet
variable {p q : Jet} {x y z : ℝ}

theorem mono {a : ℤ} {n : ℕ} (hz : |z| ≤ 1) :
    |(a:ℝ)*z^n| ≤ (↑|a|:ℝ) := by
  rw [abs_mul,abs_pow,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

theorem tail (p : Jet) (hz : |z| ≤ 1) :
    |p.poly z-p.a| ≤ (↑|p.b|:ℝ)+↑|p.c| := by
  rw [poly,add_assoc,add_sub_cancel_left]
  exact (abs_add_le _ _).trans (add_le_add (by simpa using mono (n := 1) (a := p.b) hz)
    (mono hz))

theorem poly_bound (p : Jet) (hz : |z| ≤ 1) : |p.poly z| ≤ (p.size:ℝ) := by
  have hh := p.tail hz
  rw [size]
  push_cast at hh ⊢
  linarith only [hh,abs_add_le (p.poly z-p.a) p.a,show
    |p.poly z-p.a+(p.a:ℝ)| = |p.poly z| by ring_nf]

theorem Tracks.bounds (hp : p.Tracks z x) (hz : |z| ≤ 1) (h : p.ok = true) :
    (p.lo:ℝ) ≤ x*B ∧ x*B ≤ (p.hi:ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hp h)
  obtain ⟨hl',hu'⟩ := abs_le.mp (p.tail hz)
  simp only [lo,hi,Int.cast_add,Int.cast_sub]
  constructor <;> linarith

theorem Tracks.bound (hp : p.Tracks z x) (hz : |z| ≤ 1) (h : p.ok = true) :
    |x*B| ≤ (p.size:ℝ)+p.e := by
  rw [← sub_add_cancel (x*B) (p.poly z),add_comm (p.size:ℝ)]
  exact (abs_add_le _ _).trans (add_le_add (hp h) (p.poly_bound hz))

def nonneg (p : Jet) := p.ok && decide (0 ≤ p.lo)
def positive (p : Jet) := p.ok && decide (0 < p.lo)

theorem Tracks.nonneg (hp : p.Tracks z x) (hz : |z| ≤ 1) (h : p.nonneg = true) : 0 ≤ x := by
  simp only [Jet.nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
  apply nonneg_of_mul_nonneg_left _ B_pos
  exact le_trans (by exact_mod_cast h.2) (hp.bounds hz h.1).1

theorem Tracks.positive (hp : p.Tracks z x) (hz : |z| ≤ 1) (h : p.positive = true) : 0 < x := by
  simp only [Jet.positive,Bool.and_eq_true,decide_eq_true_eq] at h
  apply pos_of_mul_pos_left _ B_pos.le
  exact lt_of_lt_of_le (by exact_mod_cast h.2) (hp.bounds hz h.1).1

theorem Tracks.le (hp : p.Tracks z x) (hq : q.Tracks z y) (hz : |z| ≤ 1)
    (h : (q-p).nonneg = true) : x ≤ y := sub_nonneg.mp ((hq.sub hp).nonneg hz h)

end Quantitative.Model.Jet
#print axioms Quantitative.Model.Jet.Tracks.le

import StrongJetPowers

open Finset
namespace Quantitative.Model.Jet
variable {p : Jet} {x z : ℝ}

def horner (p : Jet) (m : ℕ) : ℕ → Jet
  | 0 => exact 0
  | n+1 => rational 1 (m.factorial:ℤ)+p*horner p (m+1) n

theorem Tracks.horner (hp : p.Tracks z x) (hz : |z| ≤ 1) (m n : ℕ) :
    (p.horner m n).Tracks z (∑ i ∈ range n, x^i/↑(m+i).factorial) := by
  induction n generalizing m with
  | zero => simpa [Jet.horner] using exact_ok 0 z
  | succ n ih =>
    have hh := (rational_ok z 1 (by exact_mod_cast Nat.factorial_pos m :
      (0:ℤ) < m.factorial)).add (hp.mul (ih (m+1)) hz)
    rw [Jet.horner,sum_range_succ',add_comm (∑ i ∈ range n, _ : ℝ),pow_zero,add_zero]
    push_cast at hh
    rw [mul_sum] at hh
    have he : (∑ i ∈ range n, x^(i+1)/↑(m+(i+1)).factorial) =
        ∑ i ∈ range n, x*(x^i/↑(m+1+i).factorial) := by
      apply sum_congr rfl
      intro i _
      rw [show m+(i+1) = m+1+i by omega,pow_succ']
      ring
    rw [he]
    exact hh

def smallExp (p : Jet) : Jet :=
  if p.ok && decide (-B ≤ p.lo) && decide (p.hi ≤ B) then
    (p.horner 0 17).widen 3
  else bad

theorem Tracks.smallExp (hp : p.Tracks z x) (hz : |z| ≤ 1) :
    p.smallExp.Tracks z (Real.exp x) := by
  unfold Jet.smallExp
  split
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hu⟩ := hp.bounds hz h.1.1
    have ha : |x| ≤ 1 := by
      apply le_of_mul_le_mul_right _ B_pos
      rw [one_mul,← abs_of_pos B_pos,← abs_mul,abs_of_pos B_pos,abs_le]
      exact ⟨le_trans (by exact_mod_cast h.1.2) hl,hu.trans (by exact_mod_cast h.2)⟩
    have hh := hp.horner hz 0 17
    simp only [zero_add] at hh
    apply hh.widen
    rw [abs_mul,abs_of_pos B_pos]
    refine (mul_le_mul_of_nonneg_right (Real.exp_bound ha (by decide : 0 < 17)) B_pos.le).trans ?_
    have he := pow_le_one₀ (abs_nonneg _) ha (n := 17)
    norm_num [B,Nat.factorial]
    linarith
  intro h
  contradiction

def exponential (p : Jet) := (p*rational 1 16).smallExp.sixteenth

theorem Tracks.exponential (hp : p.Tracks z x) (hz : |z| ≤ 1) :
    p.exponential.Tracks z (Real.exp x) := by
  have hh := ((hp.mul (rational_ok z 1 (by decide : (0:ℤ) < 16)) hz).smallExp hz).sixteenth hz
  rw [← Real.exp_natCast_mul] at hh
  convert hh using 2 <;> try rfl
  push_cast
  ring

end Quantitative.Model.Jet
#print axioms Quantitative.Model.Jet.Tracks.exponential

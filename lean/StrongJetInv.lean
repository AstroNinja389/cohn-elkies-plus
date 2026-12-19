import StrongJetMul

/-! Any candidate reciprocal is valid after enlarging its error by
a bound for the product residual divided by the lower endpoint. -/
namespace Quantitative.Model.Jet
variable {p q : Jet} {x y z : ℝ}

def candidate (p : Jet) :=
  let a := B*B/p.a
  let b := -(a*p.b)/p.a
  let c := -(a*p.c+b*p.b)/p.a
  raw a b c 0

def residual (p : Jet) := exact 1-p*p.candidate
def correction (p : Jet) := (p.residual.size+p.residual.e)*B/p.lo+1
def inv (p : Jet) : Jet := if p.positive then p.candidate.widen p.correction else bad

theorem candidate_ok (p : Jet) (z : ℝ) :
    p.candidate.Tracks z (p.candidate.poly z/B) := by
  intro _
  rw [div_mul_cancel₀ _ B_pos.ne',sub_self,abs_zero]
  change 0 ≤ (↑(0:ℤ):ℝ)
  simp

theorem residual_ok (hp : p.Tracks z x) (hz : |z| ≤ 1) (ho : p.positive = true) :
    |(1-x*(p.candidate.poly z/B))*B| ≤ (p.residual.size:ℝ)+p.residual.e := by
  have he : (exact 1).Tracks z 1 := by simpa using exact_ok 1 z
  have hh := he.sub (hp.mul (p.candidate_ok z) hz)
  have ht := (Bool.and_eq_true_iff.mp ho).1
  apply hh.bound hz
  change (true && (p.ok && true)) = true
  simp [ht]

theorem Tracks.inv (hp : p.Tracks z x) (hz : |z| ≤ 1) : p.inv.Tracks z x⁻¹ := by
  unfold Jet.inv
  split
  next ho =>
    apply (p.candidate_ok z).widen
    have hx := hp.positive hz ho
    have hh := residual_ok hp hz ho
    have hb := B_pos
    have ht := (Bool.and_eq_true_iff.mp ho).1
    have hl := (hp.bounds hz ht).1
    have hm : 0 < p.lo := of_decide_eq_true (Bool.and_eq_true_iff.mp ho).2
    have h₀ : (0:ℝ) < p.lo := by exact_mod_cast hm
    let y := p.candidate.poly z/B
    have he : |(x⁻¹-y)*B| *(x*B) = |(1-x*y)*B| *B := by
      rw [← mul_assoc,show |(x⁻¹-y)*B| *x = |(x⁻¹-y)*B*x| by rw [abs_mul _ x,abs_of_pos hx]]
      have h : (x⁻¹-y)*(B:ℝ)*x = (1-x*y)*B := by field_simp
      rw [h]
    have hr := upper_round ((p.residual.size+p.residual.e)*B) hm
    rw [Int.cast_mul,Int.cast_add] at hr
    apply le_of_mul_le_mul_right _ h₀
    refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ?_
    rw [he,correction,Int.cast_add,Int.cast_one]
    exact (mul_le_mul_of_nonneg_right hh hb.le).trans hr
  intro h
  contradiction

instance : Div Jet := ⟨fun p q => p*q.inv⟩

theorem Tracks.div (hp : p.Tracks z x) (hq : q.Tracks z y) (hz : |z| ≤ 1) :
    (p/q).Tracks z (x/y) := by
  rw [div_eq_mul_inv]
  exact hp.mul (hq.inv hz) hz

end Quantitative.Model.Jet
#print axioms Quantitative.Model.Jet.Tracks.inv
#print axioms Quantitative.Model.Jet.Tracks.div

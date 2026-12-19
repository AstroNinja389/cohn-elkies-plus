import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Quadratic polynomials with integer coefficients and an absolute error.
A failed domain check propagates through the expression. -/
namespace Quantitative.Model

def B : ℤ := 1000000000000000

structure Jet where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  ok : Bool := true
  deriving Repr

namespace Jet

def raw (a b c e : ℤ) : Jet := ⟨a,b,c,e,true⟩
def exact (n : ℤ) := raw (B*n) 0 0 0
def bad : Jet := ⟨0,0,0,0,false⟩
def size (p : Jet) := |p.a|+|p.b|+|p.c|
def lo (p : Jet) := p.a-|p.b|-|p.c|-p.e
def hi (p : Jet) := p.a+|p.b|+|p.c|+p.e
def widen (p : Jet) (n : ℤ) : Jet := {p with e := p.e+n}
instance : Add Jet := ⟨fun p q =>
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.e+q.e,p.ok && q.ok⟩⟩
instance : Neg Jet := ⟨fun p => ⟨-p.a,-p.b,-p.c,p.e,p.ok⟩⟩
instance : Sub Jet := ⟨fun p q => p + -q⟩

noncomputable def poly (p : Jet) (z : ℝ) : ℝ := p.a+p.b*z+p.c*z^2
def Tracks (p : Jet) (z x : ℝ) : Prop := p.ok = true → |x*B-p.poly z| ≤ (p.e:ℝ)

theorem B_pos : (0:ℝ) < B := by norm_num [B]

theorem exact_ok (n : ℤ) (z : ℝ) : (exact n).Tracks z n := by
  intro _
  simp [exact,raw,poly,mul_comm]

variable {p q : Jet} {x y z : ℝ}

theorem Tracks.add (hp : p.Tracks z x) (hq : q.Tracks z y) : (p+q).Tracks z (x+y) := by
  intro h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show (p.ok && q.ok) = true from h)
  have he : (p+q).poly z = p.poly z+q.poly z := by
    change ((↑(p.a+q.a:ℤ):ℝ)+↑(p.b+q.b:ℤ)*z+↑(p.c+q.c:ℤ)*z^2) = _
    unfold poly
    push_cast
    ring
  rw [he,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hp ha) (hq hb)).trans
    (by change _ ≤ (↑(p.e+q.e:ℤ):ℝ); simp))

theorem Tracks.neg (hp : p.Tracks z x) : (-p).Tracks z (-x) := by
  intro h
  have he : (-p).poly z = -p.poly z := by
    change ((↑(-p.a:ℤ):ℝ)+↑(-p.b:ℤ)*z+↑(-p.c:ℤ)*z^2) = _
    unfold poly
    push_cast
    ring
  rw [he,neg_mul,neg_sub_neg,abs_sub_comm]
  exact hp h

theorem Tracks.sub (hp : p.Tracks z x) (hq : q.Tracks z y) : (p-q).Tracks z (x-y) :=
  hp.add hq.neg

theorem Tracks.widen (hp : p.Tracks z x) {n : ℤ} (h : |(y-x)*B| ≤ (n:ℝ)) :
    (p.widen n).Tracks z y := by
  intro he
  change |y*B-p.poly z| ≤ (↑(p.e+n:ℤ):ℝ)
  rw [Int.cast_add,show y*B-p.poly z = x*B-p.poly z+(y-x)*B by ring]
  exact (abs_add_le _ _).trans (add_le_add (hp he) h)

end Jet
end Quantitative.Model
#print axioms Quantitative.Model.Jet.Tracks.add
#print axioms Quantitative.Model.Jet.Tracks.widen

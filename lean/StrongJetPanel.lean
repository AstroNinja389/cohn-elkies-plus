import StrongJetExp

/-! The two affine functions are tested independently. The interval
endpoints are integers in units of one ten-thousandth. -/
namespace Quantitative.Model
open Jet

def panel (l h : ℕ) := raw ((l+h:ℤ)*50000000000) ((h-l:ℤ)*50000000000) 0 0
def piJ := raw 3141592653589793 0 0 1
def halfJ := exact 1/exact 2
def KJ := piJ/exact 2
def sineJ := raw 707106781186547 0 0 1
def SJ (s : Jet) := ((KJ*s).exponential-(-(KJ*s)).exponential)/exact 2
def CJ (s : Jet) := ((KJ*s).exponential+(-(KJ*s)).exponential)/exact 2
def dJ (s : Jet) := s.sq+halfJ.sq
def aJ (s : Jet) :=
  (exact 2*s*SJ s-(dJ s-exact 2*halfJ)*sineJ)/(dJ s*(CJ s+sineJ))
def omegaJ (s : Jet) := exact 1/(s.sq+halfJ)
def tauJ (s : Jet) :=
  (exact 2*s*sineJ+(dJ s-exact 2*halfJ)*SJ s)/(dJ s*(CJ s+sineJ))-omegaJ s
def ratioJ (s : Jet) := exact 1-exact 1/s.sq
def widthJ (a r : Jet) := piJ*(exact 3+r)/(exact 16*a*(exact 1+r))
def alphaJ (a r : Jet) := a*(exact 2*r-exact 1)*(exact 1+r)/(r*(exact 3+r))
def qJ (α τ : Jet) := (τ.sq+α.sq)/(exact 2*α)
def fJ (s : Jet) := omegaJ s/aJ s
def partJ (s : Jet) := (dJ s-exact 2*halfJ)/(exact 2*s)*sineJ/SJ s
def ceilingJ (s : Jet) :=
  sineJ.sq/(SJ s).sq-((s+exact 1/KJ)*sineJ-halfJ*sineJ)/(exact 2*SJ s)
def lossJ (a r : Jet) :=
  rational 44 10*(-exact 8*(widthJ a r*(exact 1+exact 2*r)/(exact 1+r))).exponential
def allowanceJ (s a r T : Jet) :=
  exact 4*(-rational 1 1000000*T-ceilingJ s-lossJ a r/exact 2)
def productJ (a r x b q h : Jet) :=
  x.sq/b.fourth*h.sq*q*(exact 8*a)*r/((exact 1+r).sq*(exact 1+r))*
    ((exact 3+r)/exact 4).seventh

def testJ (s a r b q h T : Jet) :=
  let p := allowanceJ s a r T
  let X := productJ a r (dJ s/s.sq) b q h
  p.nonneg && (exact 1+p+p.sq/exact 2-X).nonneg

def verify (s : Jet) :=
  let a := aJ s
  let τ := tauJ s
  let r := ratioJ s
  let f := fJ s
  let Q := qJ (alphaJ a r) τ
  let testAt := testJ s a r (exact 1-partJ s) (Q/τ) (exact 1+f.sq)
  (rational 75 100-a).nonneg && τ.positive &&
    (widthJ a r-rational 75 100).nonneg && (Q-rational 16 10).nonneg &&
    (rational 14 100-f).nonneg &&
    testAt (exact 2495-exact 500*s) && testAt (exact 607-exact 104*s)


theorem panel_ok {l h : ℕ} {x : ℝ} (hl : (l:ℝ) ≤ x*10000) (hh : x*10000 ≤ (h:ℝ))
    (hne : l < h) : ∃ z : ℝ, |z| ≤ 1 ∧ (panel l h).Tracks z x := by
  let z := (20000*x-(l+h:ℝ))/((h:ℝ)-l)
  have hp : (0:ℝ) < (h:ℝ)-l := sub_pos.mpr (by exact_mod_cast hne)
  refine ⟨z,?_,?_⟩
  · rw [abs_le]
    unfold z
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith
  intro _
  simp only [panel,raw,poly,B]
  push_cast
  have he : x*1000000000000000-((l+h:ℝ)*50000000000+
      ((h:ℝ)-l)*50000000000*z+0*z^2) = 0 := by
    unfold z
    field_simp
    ring
  rw [he,abs_zero]

end Quantitative.Model
#print axioms Quantitative.Model.panel_ok

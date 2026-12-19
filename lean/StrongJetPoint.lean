import StrongJetConstants

noncomputable section
open Real Quantitative.Central Quantitative.Rectangle Quantitative.FourPoint
namespace Quantitative.Model
open Jet

variable {p : Jet} {s z : ℝ} (hp : p.Tracks z s) (hz : |z| ≤ 1)
include hp hz

theorem S_ok : (SJ p).Tracks z (S s) := by
  rw [S,sinh_eq]
  have h := (K_ok hz).mul hp hz
  exact ((h.exponential hz).sub (h.neg.exponential hz)).div (j2 z) hz

theorem C_ok : (CJ p).Tracks z (C s) := by
  rw [Rectangle.C,cosh_eq]
  have h := (K_ok hz).mul hp hz
  exact ((h.exponential hz).add (h.neg.exponential hz)).div (j2 z) hz

theorem d_ok : (dJ p).Tracks z (d s (1/2)) := (hp.sq hz).add ((half_ok hz).sq hz)

theorem a_ok (hs : s ∈ span) :
    (aJ p).Tracks z (Z (point s (1/2))).re := by
  rw [real_point hs (by norm_num [depths])]
  have h := (d_ok hp hz).sub ((j2 z).mul (half_ok hz) hz)
  have he := ((j2 z).mul hp hz).mul (S_ok hp hz) hz
  exact (he.sub (h.mul (u_ok z) hz)).div
    ((d_ok hp hz).mul ((C_ok hp hz).add (v_ok z)) hz) hz

theorem omega_ok : (omegaJ p).Tracks z (1/(s^2+1/2)) :=
  (j1 z).div ((hp.sq hz).add (half_ok hz)) hz

theorem tau_ok (hs : s ∈ span) :
    (tauJ p).Tracks z (tau (point s (1/2)) (Z (point s (1/2)))) := by
  rw [tau,imag_point hs (by norm_num [depths]),frequency,
    show (point s (1/2)).re = s by simp [point]]
  have h := (d_ok hp hz).sub ((j2 z).mul (half_ok hz) hz)
  have he := ((j2 z).mul hp hz).mul (u_ok z) hz
  exact ((he.add (h.mul (S_ok hp hz) hz)).div
    ((d_ok hp hz).mul ((C_ok hp hz).add (v_ok z)) hz) hz).sub (omega_ok hp hz)

theorem ratio_ok : (ratioJ p).Tracks z (1-1/s^2) := (j1 z).sub ((j1 z).div (hp.sq hz) hz)

theorem part_ok : (partJ p).Tracks z (part s (1/2)) := by
  have h := (d_ok hp hz).sub ((j2 z).mul (half_ok hz) hz)
  exact ((h.div ((j2 z).mul hp hz) hz).mul (u_ok z) hz).div (S_ok hp hz) hz

theorem ceiling_ok : (ceilingJ p).Tracks z (ceiling s (1/2)) := by
  have he := (hp.add ((j1 z).div (K_ok hz) hz)).mul (u_ok z) hz
  have hh := he.sub ((half_ok hz).mul (v_ok z) hz)
  exact (((u_ok z).sq hz).div ((S_ok hp hz).sq hz) hz).sub
    (hh.div ((j2 z).mul (S_ok hp hz) hz) hz)

end Quantitative.Model
#print axioms Quantitative.Model.a_ok
#print axioms Quantitative.Model.tau_ok
#print axioms Quantitative.Model.ceiling_ok

import StrongJetPanel

/-! Each line is reduced by the Lean kernel. The interval endpoints
are shared, and the final right endpoint may exceed 6.25. -/
namespace Quantitative.Model

def passed (l h : ℕ) := verify (panel l h) = true

set_option maxHeartbeats 2000000

theorem row0 : passed 36400 37000 := by unfold passed; decide +kernel
theorem row1 : passed 37000 37600 := by unfold passed; decide +kernel
theorem row2 : passed 37600 38100 := by unfold passed; decide +kernel
theorem row3 : passed 38100 38600 := by unfold passed; decide +kernel
theorem row4 : passed 38600 39100 := by unfold passed; decide +kernel
theorem row5 : passed 39100 39600 := by unfold passed; decide +kernel
theorem row6 : passed 39600 40050 := by unfold passed; decide +kernel
theorem row7 : passed 40050 40450 := by unfold passed; decide +kernel
theorem row8 : passed 40450 40850 := by unfold passed; decide +kernel
theorem row9 : passed 40850 41200 := by unfold passed; decide +kernel
theorem row10 : passed 41200 41550 := by unfold passed; decide +kernel
theorem row11 : passed 41550 41850 := by unfold passed; decide +kernel
theorem row12 : passed 41850 42150 := by unfold passed; decide +kernel
theorem row13 : passed 42150 42425 := by unfold passed; decide +kernel
theorem row14 : passed 42425 42700 := by unfold passed; decide +kernel
theorem row15 : passed 42700 42950 := by unfold passed; decide +kernel
theorem row16 : passed 42950 43200 := by unfold passed; decide +kernel
theorem row17 : passed 43200 43425 := by unfold passed; decide +kernel
theorem row18 : passed 43425 43650 := by unfold passed; decide +kernel
theorem row19 : passed 43650 43875 := by unfold passed; decide +kernel
theorem row20 : passed 43875 44100 := by unfold passed; decide +kernel
theorem row21 : passed 44100 44325 := by unfold passed; decide +kernel
theorem row22 : passed 44325 44550 := by unfold passed; decide +kernel
theorem row23 : passed 44550 44800 := by unfold passed; decide +kernel
theorem row24 : passed 44800 45050 := by unfold passed; decide +kernel
theorem row25 : passed 45050 45325 := by unfold passed; decide +kernel
theorem row26 : passed 45325 45625 := by unfold passed; decide +kernel
theorem row27 : passed 45625 45925 := by unfold passed; decide +kernel
theorem row28 : passed 45925 46225 := by unfold passed; decide +kernel
theorem row29 : passed 46225 46575 := by unfold passed; decide +kernel
theorem row30 : passed 46575 46925 := by unfold passed; decide +kernel
theorem row31 : passed 46925 47325 := by unfold passed; decide +kernel
theorem row32 : passed 47325 47725 := by unfold passed; decide +kernel
theorem row33 : passed 47725 48125 := by unfold passed; decide +kernel
theorem row34 : passed 48125 48525 := by unfold passed; decide +kernel
theorem row35 : passed 48525 48925 := by unfold passed; decide +kernel
theorem row36 : passed 48925 49275 := by unfold passed; decide +kernel
theorem row37 : passed 49275 49625 := by unfold passed; decide +kernel
theorem row38 : passed 49625 49975 := by unfold passed; decide +kernel
theorem row39 : passed 49975 50275 := by unfold passed; decide +kernel
theorem row40 : passed 50275 50575 := by unfold passed; decide +kernel
theorem row41 : passed 50575 50875 := by unfold passed; decide +kernel
theorem row42 : passed 50875 51150 := by unfold passed; decide +kernel
theorem row43 : passed 51150 51425 := by unfold passed; decide +kernel
theorem row44 : passed 51425 51675 := by unfold passed; decide +kernel
theorem row45 : passed 51675 51925 := by unfold passed; decide +kernel
theorem row46 : passed 51925 52175 := by unfold passed; decide +kernel
theorem row47 : passed 52175 52400 := by unfold passed; decide +kernel
theorem row48 : passed 52400 52625 := by unfold passed; decide +kernel
theorem row49 : passed 52625 52850 := by unfold passed; decide +kernel
theorem row50 : passed 52850 53075 := by unfold passed; decide +kernel
theorem row51 : passed 53075 53275 := by unfold passed; decide +kernel
theorem row52 : passed 53275 53475 := by unfold passed; decide +kernel
theorem row53 : passed 53475 53675 := by unfold passed; decide +kernel
theorem row54 : passed 53675 53875 := by unfold passed; decide +kernel
theorem row55 : passed 53875 54075 := by unfold passed; decide +kernel
theorem row56 : passed 54075 54275 := by unfold passed; decide +kernel
theorem row57 : passed 54275 54475 := by unfold passed; decide +kernel
theorem row58 : passed 54475 54675 := by unfold passed; decide +kernel
theorem row59 : passed 54675 54875 := by unfold passed; decide +kernel
theorem row60 : passed 54875 55075 := by unfold passed; decide +kernel
theorem row61 : passed 55075 55300 := by unfold passed; decide +kernel
theorem row62 : passed 55300 55525 := by unfold passed; decide +kernel
theorem row63 : passed 55525 55750 := by unfold passed; decide +kernel
theorem row64 : passed 55750 55975 := by unfold passed; decide +kernel
theorem row65 : passed 55975 56225 := by unfold passed; decide +kernel
theorem row66 : passed 56225 56475 := by unfold passed; decide +kernel
theorem row67 : passed 56475 56725 := by unfold passed; decide +kernel
theorem row68 : passed 56725 57000 := by unfold passed; decide +kernel
theorem row69 : passed 57000 57275 := by unfold passed; decide +kernel
theorem row70 : passed 57275 57575 := by unfold passed; decide +kernel
theorem row71 : passed 57575 57875 := by unfold passed; decide +kernel
theorem row72 : passed 57875 58175 := by unfold passed; decide +kernel
theorem row73 : passed 58175 58475 := by unfold passed; decide +kernel
theorem row74 : passed 58475 58775 := by unfold passed; decide +kernel
theorem row75 : passed 58775 59125 := by unfold passed; decide +kernel
theorem row76 : passed 59125 59475 := by unfold passed; decide +kernel
theorem row77 : passed 59475 59825 := by unfold passed; decide +kernel
theorem row78 : passed 59825 60175 := by unfold passed; decide +kernel
theorem row79 : passed 60175 60575 := by unfold passed; decide +kernel
theorem row80 : passed 60575 60975 := by unfold passed; decide +kernel
theorem row81 : passed 60975 61375 := by unfold passed; decide +kernel
theorem row82 : passed 61375 61775 := by unfold passed; decide +kernel
theorem row83 : passed 61775 62175 := by unfold passed; decide +kernel
theorem row84 : passed 62175 62625 := by unfold passed; decide +kernel

end Quantitative.Model
#print axioms Quantitative.Model.row0
#print axioms Quantitative.Model.row84

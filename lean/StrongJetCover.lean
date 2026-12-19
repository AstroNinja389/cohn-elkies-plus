import StrongJetRows

namespace Quantitative.Model

def Valid (l h : ℕ) : Prop :=
  ∀ x : ℝ, (l:ℝ) ≤ x*10000 → x*10000 ≤ (h:ℝ) →
    ∃ (p : Jet) (z : ℝ), |z| ≤ 1 ∧ p.Tracks z x ∧ verify p = true

private theorem single {l h : ℕ} (ht : passed l h) (hne : l < h) : Valid l h := by
  intro x hl hh
  obtain ⟨z,hz,hp⟩ := panel_ok hl hh hne
  exact ⟨_,z,hz,hp,ht⟩

private theorem join {l m h : ℕ} (a : Valid l m) (b : Valid m h) : Valid l h := by
  intro x hl hh
  rcases le_total (x*10000) (m:ℝ) with h₀|h₀
  · exact a x hl h₀
  exact b x h₀ hh

theorem cover : Valid 36400 62625 :=
  (join (join (join (join (join (join (single row0 (by decide)) (single row1 (by decide)))
    (join (single row2 (by decide)) (join (single row3 (by decide)) (single row4 (by decide)))))
    (join (join (single row5 (by decide)) (single row6 (by decide)))
    (join (single row7 (by decide)) (join (single row8 (by decide)) (single row9 (by decide))))))
    (join (join (join (single row10 (by decide)) (single row11 (by decide)))
    (join (single row12 (by decide)) (join (single row13 (by decide)) (single row14 (by decide)))))
    (join (join (single row15 (by decide)) (join (single row16 (by decide)) (single row17 (by decide))))
    (join (single row18 (by decide)) (join (single row19 (by decide)) (single row20 (by decide)))))))
    (join (join (join (join (single row21 (by decide)) (single row22 (by decide)))
    (join (single row23 (by decide)) (join (single row24 (by decide)) (single row25 (by decide)))))
    (join (join (single row26 (by decide)) (single row27 (by decide)))
    (join (single row28 (by decide)) (join (single row29 (by decide)) (single row30 (by decide))))))
    (join (join (join (single row31 (by decide)) (single row32 (by decide)))
    (join (single row33 (by decide)) (join (single row34 (by decide)) (single row35 (by decide)))))
    (join (join (single row36 (by decide)) (join (single row37 (by decide)) (single row38 (by decide))))
    (join (single row39 (by decide)) (join (single row40 (by decide)) (single row41 (by decide))))))))
    (join (join (join (join (join (single row42 (by decide)) (single row43 (by decide)))
    (join (single row44 (by decide)) (join (single row45 (by decide)) (single row46 (by decide)))))
    (join (join (single row47 (by decide)) (single row48 (by decide)))
    (join (single row49 (by decide)) (join (single row50 (by decide)) (single row51 (by decide))))))
    (join (join (join (single row52 (by decide)) (single row53 (by decide)))
    (join (single row54 (by decide)) (join (single row55 (by decide)) (single row56 (by decide)))))
    (join (join (single row57 (by decide)) (join (single row58 (by decide)) (single row59 (by decide))))
    (join (single row60 (by decide)) (join (single row61 (by decide)) (single row62 (by decide)))))))
    (join (join (join (join (single row63 (by decide)) (single row64 (by decide)))
    (join (single row65 (by decide)) (join (single row66 (by decide)) (single row67 (by decide)))))
    (join (join (single row68 (by decide)) (join (single row69 (by decide)) (single row70 (by decide))))
    (join (single row71 (by decide)) (join (single row72 (by decide)) (single row73 (by decide))))))
    (join (join (join (single row74 (by decide)) (single row75 (by decide)))
    (join (single row76 (by decide)) (join (single row77 (by decide)) (single row78 (by decide)))))
    (join (join (single row79 (by decide)) (join (single row80 (by decide)) (single row81 (by decide))))
    (join (single row82 (by decide)) (join (single row83 (by decide)) (single row84 (by decide)))))))))

end Quantitative.Model
#print axioms Quantitative.Model.cover

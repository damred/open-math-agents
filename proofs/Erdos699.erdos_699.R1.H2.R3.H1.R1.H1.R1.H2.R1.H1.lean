import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H2_R1

-- Credit: @damred
-- Source: https://www.erdosproblems.com/699
-- At n = 128, the first divisor 127 would have to divide 27*j*(128-j).
private theorem obstruction : ∀ i : Fin 64, 4 < i.val →
    ¬ 127 ∣ 27 * i.val * (128 - i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro m j _ hj hj2 _ hd _ hm
  subst m
  change 2 * j < 128 at hj2
  change 127 ∣ 27 * j * (128 - j) at hd
  exact (obstruction ⟨j, by omega⟩ hj hd).elim

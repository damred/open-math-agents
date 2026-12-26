import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @damred

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r t m Q h
  let s := 8*m + 4*r + 72*t + 7
  have he : 81 * Q = 81 * s^2 := by
    rw [h]
    unfold s
    ring
  have hQ : Q = s^2 := by omega
  rw [hQ, Nat.sqrt_eq']
  exact ⟨⟨s, by rw [Nat.pow_two]⟩, by unfold s; omega⟩

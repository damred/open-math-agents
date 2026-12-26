import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @damred
-- Source: https://mathoverflow.net/questions/337954
-- The two factors differ by the term being squared. Complete the square.
theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r t m Q h
  let w := 8 * m + 4 * r + 72 * t + 7
  have hw : 81 * Q = 81 * w ^ 2 := by
    rw [h]
    dsimp [w]
    ring
  have hQ : Q = w ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 81) hw
  rw [hQ, Nat.sqrt_eq']
  refine ⟨⟨w, pow_two w⟩, ?_⟩
  dsimp [w]
  omega

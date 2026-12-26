import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p e m hn hn' _ _ _ _ hp hp4 he _ _ h
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hm : 0 < m := by
    by_cases hz : m = 0
    · simp only [hz, Nat.pow_two, Nat.mul_zero] at h
      omega
    · omega
  have hlow : 5 ^ 5 ≤ n := by
    rw [h]
    have hpow : 5 ^ 5 ≤ p^e :=
      (Nat.pow_le_pow_left hp5 5).trans (Nat.pow_le_pow_right hp.pos he)
    exact hpow.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))
  exact ((Nat.not_lt_of_ge hn) (Nat.lt_of_lt_of_le (by decide) hlow)).elim

import OMAReductions.R_oeis_a138004_R1_H1_R1

-- Credit: @chrisneeley
-- Credit: @damred
-- In this range the required divisibility fails even without primality.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem noSmallSquare :
    ∀ i : Fin 301, 1 < i.val → ¬ i.val ^ 2 ∣ 2 ^ (i.val - 1) - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a138004_R1_H1_R1.H1 := by
  intro p r m hle hp _ _ _ _ hd
  exact (noSmallSquare ⟨p, Nat.lt_succ_of_le hle⟩ hp.two_le hd).elim

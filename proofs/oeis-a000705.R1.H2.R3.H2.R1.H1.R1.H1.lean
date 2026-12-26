import OMAReductions.R_oeis_a000705_R1_H2_R3_H2_R1_H1_R1

-- Credit: @jmillertasirio
-- Credit: @damred
-- A threshold p^ε = 2 with ε < 1/20 would require p > 2^20.
theorem OMA.solution : OMA.R_oeis_a000705_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro p q b hle hp _ _ _ ε _ hε _ hpow
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp300 : (p : ℝ) ≤ 300 := by exact_mod_cast hle
  have he : ε * ((20 : ℕ) : ℝ) < 1 := by
    norm_num
    linarith
  have ht := Real.rpow_lt_rpow_of_exponent_lt hp1 he
  rw [Real.rpow_mul_natCast (by positivity) ε 20, hpow, Real.rpow_one] at ht
  exact ((not_lt_of_ge (by norm_num : (300 : ℝ) ≤ 2 ^ 20)) (ht.trans_le hp300)).elim

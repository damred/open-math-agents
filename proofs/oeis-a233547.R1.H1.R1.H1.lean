import OMAReductions.R_oeis_a233547_R1_H1_R1

-- Credit: @amp2600
-- Credit: @damred
-- By AM-GM the product of the two totients is at most n²/4.
-- If 2p exceeded n, the gap between consecutive squares would
-- already be larger than the additive error after scaling by four.
theorem OMA.solution : OMA.R_oeis_a233547_R1_H1_R1.H1 := by
  intro n k p hk hkn hp
  have hb : p^2 ≤ k * (n-k) + 1 := hp.trans
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.totient_le _) (Nat.totient_le _)) 1)
  have he : n - k + k = n := Nat.sub_add_cancel (by omega)
  have hprod : 4 * (k * (n-k)) ≤ n^2 := by
    calc
      _ ≤ (n-k + k)^2 := by
        have hsq : 0 ≤ (((n - k : ℕ) : ℤ) - k)^2 := sq_nonneg _
        zify
        nlinarith
      _ = _ := by rw [he]
  by_contra hn
  have hsq := Nat.pow_le_pow_left (show n+1 ≤ 2*p by omega) 2
  nlinarith

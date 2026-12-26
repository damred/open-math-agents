import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n k p m hn hn' ho _ hcard
  obtain ⟨t, ht⟩ := ho
  have hlow : 3 ^ 7 ≤ n := by
    calc
      3 ^ 7 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) hcard
      _ = ∏ _q ∈ n.primeFactors, 3 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ n.primeFactors, q := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro q hq
        obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hq
        have := hpr.two_le
        by_cases he : q = 2
        · rw [he] at hd
          omega
        · omega
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  exact ((Nat.not_lt_of_ge hn) (Nat.lt_of_lt_of_le (by decide) hlow)).elim

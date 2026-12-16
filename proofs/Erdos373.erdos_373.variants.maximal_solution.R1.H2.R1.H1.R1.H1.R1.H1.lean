import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1

-- For each triple, a prime factor p whose factorial cannot divide its product.
-- Testing only (min p 12)! keeps the computations small.
private def factors373 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73,
   79, 89, 97, 107, 113, 127, 179, 191, 223, 239, 431]

private theorem primes373 : ∀ p ∈ factors373, Nat.Prime p := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem cover373 : ∀ i ∈ List.range 378, ∃ p ∈ factors373,
    p ∣ (65 + i).descFactorial 3 ∧ ¬ (min p 12).factorial ∣ (65 + i).descFactorial 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn hu _ hs
  obtain ⟨p, hp, hd, hbad⟩ := cover373 (n - 65) (List.mem_range.mpr (by omega))
  rw [show 65 + (n - 65) = n by omega] at hd hbad
  exact hbad (dvd_trans (Nat.factorial_dvd_factorial (min_le_left p 12))
    (hs p (primes373 p hp) hd))

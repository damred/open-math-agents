import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1

-- Step mo-504306.R2.H1.R1.H1.R1.H2
-- Credit: @seionwon
-- Credit: @damred
-- The squares of distinct prime divisors are pairwise coprime.
theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1.H2 := by
  intro n h
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes 2 2
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq)
  · intro p hp
    change p ^ 2 ∣ n.natAbs
    rw [← Int.natCast_dvd, Nat.cast_pow]
    exact h p (Nat.prime_of_mem_primeFactors hp)
      (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))

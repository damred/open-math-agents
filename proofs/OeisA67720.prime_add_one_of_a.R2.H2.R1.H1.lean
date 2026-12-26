import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H2_R1

-- Credit: @damred

-- Since p² ≤ p^a ≤ 301 and p ≥ 3, the bounds are p ≤ 17 and a ≤ 5.
-- Trial division by 2 and 3 suffices for the divisibility test on this range.
private theorem only_pair {p a : Nat} (hp : 3 ≤ p) (ho : ¬2 ∣ p)
    (ht : 3 ∣ p → p = 3) (ha : 2 ≤ a) (hpa : p ^ a ≤ 301)
    (h64 : 64 ∣ (p ^ a - 1) * (p ^ (a - 1) * (p - 1))) :
    p = 17 ∧ a = 2 := by
  have pbound : p ≤ 17 := by
    apply Nat.le_of_not_gt
    intro h
    have low : 18 ^ 2 ≤ p ^ a :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega : 18 ≤ p) 2)
        (Nat.pow_le_pow_right (by omega : 0 < p) ha)
    omega
  have abound : a ≤ 5 := by
    apply Nat.le_of_not_gt
    intro h
    have low : 3 ^ 6 ≤ p ^ a :=
      Nat.le_trans (Nat.pow_le_pow_left hp 6)
        (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 6 ≤ a))
    omega
  have table : ∀ i : Fin 18, ∀ j : Fin 6,
      let p := i.val
      let a := j.val
      3 ≤ p → ¬ 2 ∣ p →
      (3 ∣ p → p = 3) → 2 ≤ a → p ^ a ≤ 301 →
      64 ∣ (p ^ a - 1) * (p ^ (a - 1) * (p - 1)) → p = 17 ∧ a = 2 := by
    decide +kernel
  exact table ⟨p, by omega⟩ ⟨a, by omega⟩ hp ho ht ha hpa h64

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H2_R1.H1 := by
  intro k p a hk _ hp hodd ha hpow _ _ _ _ hlarge _ h64
  obtain ⟨m, hm⟩ := hodd
  have hp2 := hp.two_le
  have ht : 3 ∣ p → p = 3 := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hk' : k = p ^ a - 1 := by omega
  rw [hpow, Nat.totient_prime_pow hp (by omega), hk'] at h64
  obtain ⟨rfl, rfl⟩ := only_pair (by omega) (by omega) ht ha (by omega) h64
  change k + 1 = 289 at hpow
  have hk288 : k = 288 := by omega
  have hf : 5 ∈ (k ^ 2 + 1).primeFactors := by
    rw [hk288]
    exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have h := (hlarge 5 hf).1
  omega

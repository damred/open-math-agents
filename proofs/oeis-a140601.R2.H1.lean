import OMAReductions.R_oeis_a140601_R2

/-- A residue near the upper end of a congruence interval stays near
that end on passing to a divisor of the modulus. -/
private theorem a140601_carry_descend {m d q x : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (h : q ≤ m % q + x) : d ≤ m % d + x := by
  have he := Nat.mod_add_div (m % q) d
  rw [Nat.mod_mod_of_dvd m hd] at he
  have hl := Nat.mod_lt m hq
  obtain ⟨k, hk⟩ := hd
  have hs : d * (m % q / d) < d * k := by omega
  have ht := Nat.lt_of_mul_lt_mul_left hs
  have hu := Nat.mul_le_mul_left d (Nat.succ_le_of_lt ht)
  rw [Nat.mul_succ] at hu
  omega

theorem OMA.solution : OMA.R_oeis_a140601_R2.H1 := by
  intro p r x e hp
  let j := Nat.log p x
  let low := (Finset.Icc 1 j).filter fun i => p^i ≤ r % p^i + x % p^i
  let c := low.card
  let t := j + (e-c)
  let high := Finset.Ico (j+1) (t+1)
  let B := Nat.log p (r+x) + t + 1
  change (e ≤ c ∨ p^t ≤ r % p^t + x) → e ≤ ((r+x).choose x).factorization p
  intro h
  have hB : Nat.log p (r+x) < B := by unfold B; omega
  rw [Nat.factorization_choose' (n := r) (k := x) hp hB]
  have hd : Disjoint low high := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have hv := (Finset.mem_Ico.mp hj).1
    omega
  apply le_trans (b := (low ∪ high).card)
  · rw [Finset.card_union_of_disjoint hd]
    change e ≤ c + (Finset.Ico (j+1) (t+1)).card
    rw [Nat.card_Ico]
    unfold t
    omega
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter]
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨hi, hcarry⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    exact ⟨Finset.mem_Ico.mpr ⟨hi1, by unfold B t; omega⟩, by
      rw [Nat.add_comm (x % _)]; exact hcarry⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by unfold B; omega⟩, ?_⟩
    have hi3 : i ≤ t := by omega
    have hsmall : x < p^i := Nat.lt_pow_of_log_lt hp.one_lt hi1
    rw [Nat.mod_eq_of_lt hsmall, Nat.add_comm x]
    rcases h with h | h
    · unfold t at hi3
      omega
    exact a140601_carry_descend (Nat.pow_pos hp.pos) (pow_dvd_pow p hi3) h

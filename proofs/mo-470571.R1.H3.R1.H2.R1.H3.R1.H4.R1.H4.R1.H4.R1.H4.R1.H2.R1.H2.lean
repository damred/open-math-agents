import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

-- Credit: @bigdegenenergy
-- Credit: @damred
-- Write m = 183 k. The size condition gives k < 2^15.
-- A balanced recursion checks divisibility using just the fixed numerator.

private def good (k : ℕ) : Bool :=
  decide ((((2 : ℕ) ^ 244) ^ 6 - 1) % ((366 * k) ^ 4 + 1) ≠ 0)

private def block : ℕ → ℕ → Bool
  | 0, i => good i
  | n+1, i => block n i && block n (i + 2^n)

private theorem block_spec (n i k : ℕ) (h : block n i = true)
    (lo : i ≤ k) (hi : k < i + 2^n) : good k = true := by
  induction n generalizing i with
  | zero =>
    have : k = i := by omega
    subst k
    exact h
  | succ n ih =>
    rw [block, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases hlt : k < i + 2^n
    · exact ih i h.1 lo hlt
    · exact ih (i + 2^n) h.2 (by omega) (by omega)

private theorem checked : block 15 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro m hm _ hd hb
  change ((2 * m)^4 + 1)^2 < (2 : ℕ)^183 at hb
  change ¬ ((2 * m)^4 + 1 ∣ (2 : ℕ)^(8 * 183) - 1)
  rw [show 8 * 183 = 244 * 6 from rfl, Nat.pow_mul]
  obtain ⟨k, rfl⟩ := hd
  rw [← Nat.mul_assoc] at hb ⊢
  have hk : k < 2^15 := by
    apply Nat.lt_of_not_ge
    intro h
    have hu := Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 366 h) 4) 1) 2
    exact Nat.not_le_of_lt hb (Nat.le_trans (by decide) hu)
  exact fun h => of_decide_eq_true (block_spec 15 1 k checked (by omega)
    (by omega) : decide ((((2 : ℕ)^244)^6 - 1) % ((366*k)^4 + 1) ≠ 0) = true)
      (Nat.mod_eq_zero_of_dvd h)


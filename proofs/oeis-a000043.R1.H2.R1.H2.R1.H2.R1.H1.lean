import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1

-- The exponent at step t is 2^(t+1) - 2. Carry only the residue:
-- the next exponent is twice the current exponent plus two.
private def residue (u m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | t + 1 => (residue u m t * u)^2 % m

private theorem residue_eq (u m t : ℕ) :
    residue u m t = u ^ (2 ^ (t+1) - 2) % m := by
  induction t with
  | zero => simp [residue]
  | succ t ih =>
    have h : 2 ≤ 2 ^ (t+1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show 1 ≤ t+1 by omega)
    have hstep : 2 ^ (t+1+1) - 2 = (2 ^ (t+1) - 2 + 1) * 2 := by
      rw [Nat.pow_succ 2 (t+1)]
      omega
    rw [residue, ih, hstep, Nat.pow_mul, Nat.pow_succ u]
    rw [Nat.pow_mod (_ * u) 2 m, Nat.mod_mul_mod, ← Nat.pow_mod]

-- The inequalities force 2 ≤ a ≤ 6 and 3 ≤ u ≤ 74. No primality
-- assumption is needed to rule out the congruence in this rectangle.
private def admissiblePair (a u : ℕ) : Bool :=
  decide (2 ≤ a ∧ 3 ≤ u ∧ u % 2 = 1 ∧ 101 ≤ 2 ^ a * u + 1 ∧ 2 ^ a * u + 1 ≤ 300)

private def pairModulus (a u : ℕ) : ℕ := 2 ^ (2 ^ a * u + 1) - 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem small :
    ∀ a < 7, ∀ u < 75, admissiblePair a u = true →
      residue u (pairModulus a u) (2 ^ a * u) ≠ 1 % pairModulus a u := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p a u hp _ hl _ ha hu h3 he _ hc _
  have hx : 2 ^ a * u + 1 = p := by omega
  have ha' : a < 7 := by
    apply Nat.lt_of_not_ge
    intro h
    have hg : 2 ^ 7 * 3 ≤ 2 ^ a * u :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h3
    omega
  have hu' : u < 75 := by
    have hg : 2 ^ 2 * u ≤ 2 ^ a * u :=
      Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) ha)
    omega
  obtain ⟨k, hk⟩ := hu
  exfalso
  have pair : admissiblePair a u = true := by
    unfold admissiblePair
    apply decide_eq_true
    exact ⟨ha, h3, by omega, by omega, by omega⟩
  have h := small a ha' u hu' pair
  unfold pairModulus at h
  rw [residue_eq, hx] at h
  exact h hc

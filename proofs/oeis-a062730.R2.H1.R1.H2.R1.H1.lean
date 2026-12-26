import OMAReductions.R_oeis_a062730_R2_H1_R1_H2_R1

-- Put k = i + 2d and write the row as 2k + b.  The gap hypothesis
-- gives d (b + d) < k ≤ 150. Use the factorial quotient in the
-- remaining finite test to avoid recursively expanding Pascal's rule.
private def bc (r j : ℕ) : ℕ :=
  r.factorial / (j.factorial * (r - j).factorial)

private def test (d : ℕ) : Prop :=
  ∀ b < 15, ∀ k < 151, d * (b + d) < k →
    2 * bc (2*k+b) (k-d) ≠ bc (2*k+b) (k-2*d) + bc (2*k+b) k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem gap7 : test 7 := by
  unfold test
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem gap9 : test 9 := by
  unfold test
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem gap11 : test 11 := by
  unfold test
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R1_H2_R1.H1 := by
  intro r i d hr _ hd hp hhalf hgap hap
  let k := i + 2*d
  let b := r - 2*k
  have hk : k ≤ 150 := by unfold k; omega
  have hdiff : r - (i+d) - (i+2*d) = b + d := by unfold b k; omega
  rw [hdiff] at hgap
  change d * (b + d) < k at hgap
  have hd' : d ≤ 12 := by
    apply Nat.le_of_not_gt
    intro h
    have hu : 13 * 13 ≤ d * (b+d) := Nat.mul_le_mul h (by omega)
    omega
  have hb : b < 15 := by
    have hu : 7 * (b+7) ≤ d * (b+d) := Nat.mul_le_mul hd (by omega)
    omega
  obtain ⟨a, ha⟩ := hp
  have hc : test d := by
    have hh : d = 7 ∨ d = 9 ∨ d = 11 := by omega
    rcases hh with h | h | h
    · exact h.symm ▸ gap7
    · exact h.symm ▸ gap9
    · exact h.symm ▸ gap11
  exfalso
  apply hc b hb k (by omega) hgap
  have hx : 2*k+b = r := by unfold b k; omega
  have hy : k-d = i+d := by unfold k; omega
  have hz : k-2*d = i := by unfold k; omega
  rw [hx, hy, hz]
  have hbc (j : ℕ) (hj : j ≤ r) : bc r j = r.choose j :=
    (Nat.choose_eq_factorial_div_factorial hj).symm
  rw [hbc (i+d) (by omega), hbc i (by omega), hbc k (by unfold k; omega)]
  exact hap

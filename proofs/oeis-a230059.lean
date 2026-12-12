import OMAStatements.S_oeis_a230059

/-!
The floor formula has an affine six-step difference.  Thus both the
coefficient identity for the denominator and the inhomogeneous recurrence
propagate from six initial cases.  No assertion about the actual dimensions
of spaces of multiple zeta values is needed for these identities.
-/

open OMA.S_oeis_a230059 PowerSeries

namespace DepthThree

lemma shift (n : ℕ) (h : 2 ≤ n) : a (n+6) = a n + n + 2 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega)]
  push_cast
  rw [show ((n : ℤ)+6-1)^2 - 1 = ((n : ℤ)-1)^2 - 1 + 12*(n+2) by ring]
  omega

lemma identities (n : ℕ) (hn : 2 ≤ n) :
    (a (n+6) - a (n+5) - a (n+4) + a (n+2) + a (n+1) - a n = 0) ∧
    (2 * a (n+3) = -2 * a n - 4 * a (n+1) - 4 * a (n+2) +
      ((n : ℤ)+3)^2 - 5*(n+3) + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 7
    · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n-6, by omega⟩
    obtain ⟨hg, hr⟩ := ih k (by omega) (by omega)
    rw [Nat.add_right_comm k 6 5, Nat.add_right_comm k 6 4, Nat.add_right_comm k 6 3,
      Nat.add_right_comm k 6 2, Nat.add_right_comm k 6 1,
      shift (k+6) (by omega), shift (k+5) (by omega), shift (k+4) (by omega),
      shift (k+3) (by omega), shift (k+2) (by omega), shift (k+1) (by omega), shift k (by omega)]
    rw [shift k (by omega)] at hg
    push_cast
    constructor
    · linear_combination hg
    · linear_combination hr

lemma generating :
    PowerSeries.mk a * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
      (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ) := by
  rw [show (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) =
       (1 - X^1 - X^2 + X^4 + X^5 - X^6 : PowerSeries ℤ) by ring,
      show X ^ 5 * (1 + X - X ^ 2) = (X^5 + X^6 - X^7 : PowerSeries ℤ) by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases small : n ≤ 7
  · interval_cases n <;> decide
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n-6, by omega⟩
  simp only [if_pos (show 1 ≤ k+6 by omega), if_pos (show 2 ≤ k+6 by omega),
    if_pos (show 4 ≤ k+6 by omega), if_pos (show 5 ≤ k+6 by omega),
    if_pos (show 6 ≤ k+6 by omega), if_neg (show k+6 ≠ 5 by omega),
    if_neg (show k+6 ≠ 6 by omega), if_neg (show k+6 ≠ 7 by omega),
    zero_add, sub_zero, Nat.add_sub_cancel]
  exact (identities k (by omega)).1

end DepthThree

theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  refine ⟨DepthThree.generating, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  push_cast
  exact (DepthThree.identities k (by omega)).2

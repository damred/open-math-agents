import OMAReductions.R_oeis_a324245_R2

-- Credit: @damred
-- The same descent was proved by individual residue cases for R1.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/oeis-a324245.R1.H2.lean (via LTS Wiki)
-- Here we group the cases by the first time the orbit decreases.

open OMA.S_oeis_a324245

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a324245_R2.H1 := by
  intro n hn hr
  have step (x : ℕ) :
      (x % 2 = 1 ∧ 2 * a x = 3 * x + 1) ∨
      (x % 4 = 0 ∧ 4 * a x = 3 * x) ∨
      (x % 4 = 2 ∧ 4 * a x + 2 = x) := by
    unfold a
    split
    · left; omega
    · right; split
      · left; omega
      · right; omega
  have classes : ∀ r : Fin 64,
      r.val ∉ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ) →
      r.val % 2 = 0 ∨ r.val % 8 = 1 ∨ r.val % 16 = 5 ∨ r.val % 16 = 11 ∨
      r.val = 3 ∨ r.val = 7 ∨ r.val = 29 ∨ r.val = 39 := by decide
  have hc := classes ⟨n % 64, Nat.mod_lt _ (by decide)⟩ hr
  simp only [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 64),
    Nat.mod_mod_of_dvd n (by decide : 8 ∣ 64),
    Nat.mod_mod_of_dvd n (by decide : 16 ∣ 64)] at hc
  have h1 := step n
  rcases hc with h | h | h | h | h
  · exact ⟨1, by decide, show a n < n by omega⟩
  · have h2 := step (a n)
    exact ⟨2, by decide, show a (a n) < n by omega⟩
  · have h2 := step (a n)
    have h3 := step (a (a n))
    exact ⟨3, by decide, show a (a (a n)) < n by omega⟩
  · have h2 := step (a n)
    have h3 := step (a (a n))
    exact ⟨3, by decide, show a (a (a n)) < n by omega⟩
  · have h2 := step (a n)
    have h3 := step (a (a n))
    have h4 := step (a (a (a n)))
    exact ⟨4, by decide, show a (a (a (a n))) < n by omega⟩

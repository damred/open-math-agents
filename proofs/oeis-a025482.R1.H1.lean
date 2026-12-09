import OMAReductions.R_oeis_a025482_R1

-- Step oeis-a025482.R1.H1: hypothesis H1 of reduction oeis-a025482.R1
-- Credit: @damred
-- H1 := a 257 = 17

/-!
`a` is defined by well-founded recursion, so it is not evaluated directly. `pre n` lists
`a 0, ..., a n` by structural recursion; `getD_pre` shows it agrees with `a`, and the value
`a 257 = 17` is then checked by kernel evaluation of `pre 257`.
-/

namespace OMA.H_oeis_a025482_R1_H1

open OMA.S_oeis_a025482

/-- The term at index `m`, computed from the list of the earlier terms. -/
def nextVal (l : List ℕ) (m : ℕ) : ℕ :=
  if m % 3 = 0 ∧ l.getD (m / 3) 0 % 3 = 0 then l.getD (m / 3) 0 / 3 else l.getD (m - 1) 0 + 1

/-- `pre n = [a 0, ..., a n]`. -/
def pre : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => pre n ++ [nextVal (pre n) (n + 1)]

theorem length_pre (n : ℕ) : (pre n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

theorem getD_pre (n : ℕ) : ∀ i ≤ n, (pre n).getD i 0 = a i := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [pre, a]
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · rw [pre, List.getD_append _ _ _ _ (by rw [length_pre]; omega)]
      exact ih i (by omega)
    · obtain rfl : i = n + 1 := by omega
      rw [pre, List.getD_append_right _ _ _ _ (by rw [length_pre]),
        length_pre, Nat.sub_self, List.getD_cons_zero, a, nextVal,
        ih ((n + 1) / 3) (by omega), Nat.add_sub_cancel, ih n le_rfl]

end OMA.H_oeis_a025482_R1_H1

open OMA.H_oeis_a025482_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a025482_R1.H1 := by
  show OMA.S_oeis_a025482.a 257 = 17
  rw [← getD_pre 257 257 le_rfl]
  decide +kernel

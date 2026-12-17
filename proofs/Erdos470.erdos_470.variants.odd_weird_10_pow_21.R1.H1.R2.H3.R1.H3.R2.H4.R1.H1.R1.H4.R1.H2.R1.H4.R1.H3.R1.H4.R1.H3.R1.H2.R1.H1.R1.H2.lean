import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

-- Credit: @damred
private theorem extendSlots {α β : Type} {r : α → β → Prop}
    {as' : List α} {bs : List β} {a : α} {b : β}
    (h : List.Forall₂ r as' bs) (hab : r a b) :
    List.Forall₂ r (as' ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2
  intro closes branches xs ys fit
  obtain ⟨slots, tail, len⟩ := fit
  cases ys with
  | nil => cases len
  | cons x rest =>
    have low : 21 ≤ x.1 := tail.1
    have hp : x.1.Prime := tail.2.2.1
    by_cases high : 25 ≤ x.1
    · exact branches.1 xs (x :: rest) ⟨slots, ⟨high, tail.2⟩, len⟩
    -- The only prime in [21, 25) is 23.
    have eq : x.1 = 23 := by
      have h21 : x.1 ≠ 21 := fun h => (by decide : ¬ Nat.Prime 21) (h ▸ hp)
      have h22 : x.1 ≠ 22 := fun h => (by decide : ¬ Nat.Prime 22) (h ▸ hp)
      have h24 : x.1 ≠ 24 := fun h => (by decide : ¬ Nat.Prime 24) (h ▸ hp)
      omega
    -- Preserve both the product and its ordering by moving x across the list boundary.
    have pos : 1 ≤ x.2 := tail.2.2.2.2.1
    have bound := tail.2.2.2.2.2
    rw [eq] at bound
    have size : rest.length = 5 := Nat.succ.inj len
    have step := branches.2.2.2.2.2 (xs ++ [x]) rest
    rw [List.append_assoc] at step
    refine step ⟨?_, bound, size⟩
    exact extendSlots slots (a := (23, 1, false)) (b := x)
      ⟨hp, eq.symm, pos, by intro h; cases h⟩

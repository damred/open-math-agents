import OMAReductions.R_oeis_a290015_R1_H1_R1

-- Credit: @damred

namespace ShortRepunits

private def R (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => R b n + b^n

private theorem eq_sum (b n : Nat) : R b n = ∑ i ∈ Finset.range n, b ^ i := by
  induction n with
  | zero => simp [R]
  | succ n ih => rw [R, Finset.sum_range_succ, ih]

private theorem mono {b c k l : Nat} (hb : b ≤ c) (hk : k ≤ l) :
    R b k ≤ R c l := by
  have aux (n : Nat) : R b n ≤ R c n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih => exact Nat.add_le_add ih (Nat.pow_le_pow_left hb n)
  induction hk with
  | refl => exact aux k
  | step h ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

-- Check every triple in the box. Primality is unnecessary in this range.
private theorem small (b c l : Nat) (hb : b < 17) (hc : c < 4) (hl : l < 9)
    (b0 : 2 ≤ b) (c0 : 2 ≤ c) (l0 : 5 ≤ l) (he : R b 3 = R c l) :
    R b 3 = 31 := by
  have check : ((List.range 17).all fun x =>
      (List.range 4).all fun y =>
        (List.range 9).all fun z =>
          decide (2 ≤ x → 2 ≤ y → 5 ≤ z → R x 3 = R y z → R x 3 = 31)) = true := by
    decide +kernel
  have a := List.all_eq_true.mp check b (List.mem_range.mpr hb)
  have f := List.all_eq_true.mp a c (List.mem_range.mpr hc)
  have g := List.all_eq_true.mp f l (List.mem_range.mpr hl)
  exact of_decide_eq_true g b0 c0 l0 he

theorem bounded (b c l : Nat) (hb : 2 ≤ b) (hc : 2 ≤ c) (hl : 5 ≤ l)
    (h : R b 3 ≤ 300) (he : R b 3 = R c l) : R b 3 = 31 := by
  have h' : R c l ≤ 300 := he ▸ h
  have bmax : b < 17 := by
    apply Nat.lt_of_not_ge
    intro bad
    exact (by decide : ¬ R 17 3 ≤ 300) (Nat.le_trans (mono bad (Nat.le_refl 3)) h)
  have cmax : c < 4 := by
    apply Nat.lt_of_not_ge
    intro bad
    exact (by decide : ¬ R 4 5 ≤ 300) (Nat.le_trans (mono bad hl) h')
  have lmax : l < 9 := by
    apply Nat.lt_of_not_ge
    intro bad
    exact (by decide : ¬ R 2 9 ≤ 300) (Nat.le_trans (mono hc bad) h')
  exact small b c l bmax cmax lmax hb hc hl he

end ShortRepunits

open ShortRepunits

theorem OMA.solution : OMA.R_oeis_a290015_R1_H1_R1.H1 := by
  intro p b c l hp _ hb hc _ hl h₁ h₂
  rw [← eq_sum] at h₁ h₂
  exact Or.inl (h₁.trans (bounded b c l hb hc hl (h₁ ▸ hp) (h₁.symm.trans h₂)))

import OMAReductions.R_oeis_a186254_R1_H2_R1_H2_R1

-- Credit: @damred

open OMA.S_oeis_a186254

namespace GcdDrops

-- Ten bits per term. The certificate checks the initial value and every
-- transition, including the absolute difference after each zero.
private def term (i : Nat) : Nat :=
  ((0x1585655a56d5c5755e57d605856258d645956659d685a56a5ad6c5b56e5bd705c5725cd745d5765dd785e57a5ed7c5f57e5fd806058260d846158661d886258a62d8c6358e63d906459264da0685a26d5b66ddb86e5ba6edbc6f5be6fdc0704000040200c040140601c080240a02c0c0340e03c100441204c140541605c180641a06c1c0741e07c200842208c240942609c280a42a0ac2c0b42e0bc300c4320cc340d4360dc380e43a0ec3c0f43e0fc401044210c441144611c481244a12c4c1344e13c501445214c541545615c581645a16c5c1745e17c601846218c641946619c681a46a1ac6c1b46e1bc701c4721cc741d4761dc781e47a1ec7c1f47e1fc802048220c842148621c882248a22c8c2348e23c902449224c94254000040200c040140601c080240a02c0c0340e03c100441204c140541605c180641a06c1c0741e07c200842208c240942609c280a42a0c4320cc340d4000040200c040140601c080240a02c0c0340e03c10044000040200c040140000401 : Nat) >>> (10 * i)) % 1024

private def Row (i : Nat) : Prop :=
  let v := term (i - 1)
  let d := Nat.gcd v (2 * i - 1)
  term i = Int.natAbs ((v : Int) - (d : Int)) ∧
    (v ≠ 0 → d ≠ 1 → 2 * i < (term i)^2)

private instance (i : Nat) : Decidable (Row i) := by
  unfold Row
  infer_instance

set_option maxHeartbeats 800000 in
private theorem rows (i : Nat) (lo : 2 ≤ i) (hi : i ≤ 300) : Row i := by
  have check : ((List.range 301).all fun k => decide (2 ≤ k → Row k)) = true := by
    decide +kernel
  have aux := List.all_eq_true.mp check i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true aux lo

private theorem agrees (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 300) :
    u 2 i = term i := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have h := (rows (k+2) (by omega) hi).1
      rw [u, ih (by omega) (by omega)]
      exact h.symm

theorem bound (j : Nat) (hi : j ≤ 300) (lo : 2 ≤ j) :
    u 2 (j-1) ≠ 0 → Nat.gcd (u 2 (j-1)) (2*j-1) ≠ 1 → 2*j < (u 2 j)^2 := by
  rw [agrees (j-1) (by omega) (by omega), agrees j (by omega) hi]
  exact (rows j lo hi).2

end GcdDrops

theorem OMA.solution : OMA.R_oeis_a186254_R1_H2_R1_H2_R1.H1 := by
  intro j n hi lo _ _ _
  exact GcdDrops.bound j hi lo

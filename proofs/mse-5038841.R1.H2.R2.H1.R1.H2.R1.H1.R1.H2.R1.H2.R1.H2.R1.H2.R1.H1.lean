import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy
-- Credit: @damred
-- The residue list is the H1 domain from @bigdegenenergy's reduction.

private def escape (start : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if x < start then true else if x % 5 = 0 then true else
      escape start fuel (if x % 2 = 0 then x / 2 else 3 * x + 1)

private theorem cannot_escape (a : ℕ → ℕ)
    (hmin : ∀ j, a 0 ≤ a j)
    (hstep : ∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1)
    (h5 : ∀ j, a j % 5 ≠ 0) (fuel j : ℕ) : escape (a 0) fuel (a j) = false := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    rw [escape, if_neg (Nat.not_lt.mpr (hmin j)), if_neg (h5 j), ← hstep j]
    exact ih (j + 1)

private def residues : List ℕ :=
  [159, 239, 319, 479, 511, 639, 767, 959, 1179, 1279, 1407, 1439, 1627, 1819, 1919, 1951, 1959,
   2111, 2159, 2287, 2527, 2559, 2791, 2879, 2927, 3391, 3431, 3567, 3711, 3791, 3839, 3867, 4319,
   4351, 4719, 5119, 5147, 5151, 5167, 5351, 5359, 5659, 5759, 5791, 6079, 6207, 6351, 6367, 6471,
   6847, 7167, 7359, 7407, 7647, 7679, 7711, 7727, 8027, 8127, 8191, 8319, 8359, 8511, 8551, 8639,
   8679, 8859, 9119, 9319, 9471, 9499, 9727, 9831, 9967, 10239, 10399, 10599, 10687, 10719, 10751,
   10911, 11007, 11039, 11071, 11111, 11199, 11391, 11419, 11519, 11591, 12191, 12287, 12479,
   12539, 12767, 12799, 12847, 12959, 13039, 13159, 13311, 13471, 13671, 13951, 14079, 14207,
   14427, 14591, 14619, 14719, 14747, 14951, 14959, 15359, 15387, 15519, 15599, 15899, 15999,
   16031, 16079, 16127, 16367, 16447, 16511, 16607, 16667, 16711, 17087, 17179, 17279, 17311,
   17407, 17647, 17659, 17791, 17887, 17967, 18159, 18287, 18431, 18559, 18687, 18919, 18927,
   19071, 19151, 19227, 19271, 19327, 19439, 19559, 19711, 19739, 19967, 20207, 20479, 40987,
   41119, 41319, 41439, 41471, 41599, 41727, 41919, 42239, 42367, 42587, 42779, 43071, 43119,
   43247, 43487, 43519, 43679, 43839, 44199, 44351, 44391, 44479, 44671, 44751, 44827, 45147,
   45247, 45679, 46047, 46079, 46107, 46127, 46311, 46319, 46527, 46559, 46591, 46719, 46751,
   46951, 47311, 47327, 47387, 47431, 47487, 47719, 47807, 47999, 48127, 48319, 48367, 48511,
   48639, 48671, 48999, 49087, 49151, 49311, 49471, 49599, 49647, 49991, 50047, 50079, 50159, 50267]

private def row (b : ℕ) : Bool :=
  residues.all fun c =>
    let x := 163840 * (b + 32) + c
    escape x 123 x

-- One block for each possible quotient of the starting value by 163840.
set_option maxHeartbeats 0 in
private theorem block0 : row 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block1 : row 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block2 : row 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block3 : row 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block4 : row 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block5 : row 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block6 : row 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block7 : row 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block8 : row 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block9 : row 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block10 : row 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block11 : row 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block12 : row 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block13 : row 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block14 : row 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block15 : row 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block16 : row 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block17 : row 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block18 : row 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block19 : row 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block20 : row 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block21 : row 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block22 : row 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block23 : row 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block24 : row 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block25 : row 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block26 : row 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block27 : row 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block28 : row 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block29 : row 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block30 : row 30 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem block31 : row 31 = true := by decide +kernel

private theorem table : (List.range 32).all row = true := by
  rw [show List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    block0, block1, block2, block3, block4, block5, block6, block7,
    block8, block9, block10, block11, block12, block13, block14, block15,
    block16, block17, block18, block19, block20, block21, block22, block23,
    block24, block25, block26, block27, block28, block29, block30, block31]

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a hlo hhi hc hmin hstep h5
  let b := a 0 / 163840 - 32
  have hb : b ∈ List.range 32 := List.mem_range.mpr (by unfold b; omega)
  have he : 163840 * (b + 32) + a 0 % 163840 = a 0 := by
    unfold b
    omega
  have hr : row b = true := List.all_eq_true.mp table b hb
  have h := List.all_eq_true.mp hr (a 0 % 163840) hc
  change escape (163840 * (b + 32) + a 0 % 163840) 123
    (163840 * (b + 32) + a 0 % 163840) = true at h
  rw [he, cannot_escape a hmin hstep h5] at h
  cases h

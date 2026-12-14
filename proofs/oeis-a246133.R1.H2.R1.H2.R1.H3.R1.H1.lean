import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1

-- Credit: @damred
-- Permuting the parts preserves both the sum and the central binomial product.
-- The finite check tests all potential moduli below 538 except 9, which is composite.
-- The product is strictly between 2 and 538 cubed, ruling out all larger moduli.

-- Enumerate nondecreasing partitions, with fuel for the number of parts.
private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | f + 1, lo, n =>
    if n = 0 then [[]] else
    (List.range (n+1)).flatMap fun j =>
      if lo ≤ j then (parts f j (n-j)).map (j :: ·) else []

private def passes (D : List ℕ) : Bool :=
  let x := (D.map Nat.centralBinom).prod
  decide (2 < x ∧ x < 538 ^ 3) &&
    (List.range 538).all fun p =>
      decide (p < 5 ∨ p = 9) || !(x % (p ^ 3) == 2) || D.all fun j => j % p == 0

private def certified (n : ℕ) : Bool :=
  (parts n 1 n).all passes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_cases :
    [3, 5, 7, 9, 11, 13, 15].all certified = true := by
  decide +kernel
private theorem covers (f lo n : ℕ) (D : List ℕ)
    (pos : 1 ≤ lo) (lower : ∀ j ∈ D, lo ≤ j)
    (order : D.Pairwise (· ≤ ·)) (total : D.sum = n) (room : n ≤ f) :
    D ∈ parts f lo n := by
  induction f generalizing lo n D with
  | zero =>
    cases D with
    | nil => simp [parts, show n = 0 by omega]
    | cons j ds =>
      have := lower j (by simp)
      rw [List.sum_cons] at total
      omega
  | succ f ih =>
    cases D with
    | nil =>
      have h : n = 0 := total.symm
      simp [parts, h]
    | cons j ds =>
      have hj := lower j (by simp)
      rw [List.sum_cons] at total
      have ne : n ≠ 0 := by omega
      rw [parts, if_neg ne]
      refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
      rw [if_pos hj]
      obtain ⟨hlo, hsort⟩ := List.pairwise_cons.mp order
      exact List.mem_map.mpr ⟨ds, ih j (n-j) ds (by omega) hlo hsort
        (by omega) (by omega), rfl⟩

private theorem sound (D : List ℕ) (ok : passes D = true)
    (p : ℕ) (hp : 5 ≤ p) (hne : p ≠ 9) (h : (D.map Nat.centralBinom).prod % (p^3) = 2) :
    ∀ j ∈ D, p ∣ j := by
  unfold passes at ok
  obtain ⟨bounds, checks⟩ := Bool.and_eq_true_iff.mp ok
  have hx := of_decide_eq_true bounds
  have small : p < 538 := by
    apply Nat.lt_of_not_ge
    intro hbig
    have lt := Nat.lt_of_lt_of_le hx.2 (Nat.pow_le_pow_left hbig 3)
    rw [Nat.mod_eq_of_lt lt] at h
    omega
  have test := List.all_eq_true.mp checks p (List.mem_range.mpr small)
  have no : ¬ (p < 5 ∨ p = 9) := by omega
  simp only [no, decide_false, h, beq_self_eq_true, Bool.not_true, Bool.false_or] at test
  intro j hj
  exact Nat.dvd_of_mod_eq_zero (eq_of_beq (List.all_eq_true.mp test j hj))

private theorem reorder {A B : List ℕ} (h : A.Perm B) :
    A.sum = B.sum ∧ (A.map Nat.centralBinom).prod = (B.map Nat.centralBinom).prod := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons a _ ih => simp only [List.sum_cons, List.map_cons, List.prod_cons, ih.1, ih.2, and_self]
  | swap a b l =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    constructor <;> ac_rfl
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p prime hp D pos low high odd congr
  let cmp := fun a b : ℕ => decide (a ≤ b)
  let L := D.mergeSort cmp
  have perm : L.Perm D := List.mergeSort_perm D cmp
  have sorted : L.Pairwise (· ≤ ·) := by
    have hs := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp only [cmp, decide_eq_true_eq]; omega)
      (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; omega) D
    exact hs.imp (fun h => of_decide_eq_true h)
  have size : D.sum ∈ [3, 5, 7, 9, 11, 13, 15] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  have valid := List.all_eq_true.mp small_cases D.sum size
  have mem := covers D.sum 1 D.sum L (by decide)
    (fun j hj => pos j (perm.mem_iff.mp hj)) sorted (reorder perm).1 (Nat.le_refl _)
  have ok := List.all_eq_true.mp valid L mem
  have hmod : (D.map Nat.centralBinom).prod % (p^3) = 2 % (p^3) := congr
  rw [Nat.mod_eq_of_lt (show 2 < p^3 from
    Nat.lt_of_lt_of_le (by decide : 2 < 5^3) (Nat.pow_le_pow_left hp 3))] at hmod
  intro j hj
  have hne : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ prime)
  apply sound L ok p hp hne _ j (perm.mem_iff.mpr hj)
  rw [(reorder perm).2]
  exact hmod

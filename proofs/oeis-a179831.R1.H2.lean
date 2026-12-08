import OMAReductions.R_oeis_a179831_R1
import Mathlib

/-!
# Proof of `oeis-a179831.R1.H2`

`entry n` is bit `4n + 5` of row `4n`. Parts 1 to 3 and the fast tree evaluator below are taken
from @shirasemory's merged proof of `oeis-a179831.R1.H3`, which writes row `r` through a
binary-tree sequence `A k`: row `4n` is the bit string of `A (4n)`, then `A (4n + 1)`, then two
set bits, and `A (4n)` has width `4n + 1`. So `entry n` is bit 4 of `A (4n + 1)`.

New here: one pass of the evaluator over `A 0, ..., A 658` that also records bit 4 of every
odd-indexed tree in a mask (`stepAcc`), an invariant proving the mask correct (`stepAcc_inv`,
`mask_spec`), and the bridge from `entry n` to the mask (`entry_eq`, `entry_mask`). The mask gives
exactly 119 false values among `entry 1, …, entry 164`.
-/

-- Step oeis-a179831.R1.H2: hypothesis H2 of reduction oeis-a179831.R1
-- Credit: @damred

namespace OMA.P_oeis_a179831_R1_H2

open OMA.S_oeis_a179831

/- ### Part 1: Binary trees, LSB-first bit encodings, and `Word` bridge -/

private inductive BTree
  | leaf
  | fork (l r : BTree)

private def pTree : BTree := .fork .leaf .leaf

private def toWord : BTree → Word
  | .leaf => leaf
  | .fork l r => fork (toWord l) (toWord r)

private def reflectTree : BTree → BTree
  | .leaf => .leaf
  | .fork l r => .fork (reflectTree r) (reflectTree l)

private def toBits : BTree → List Bool
  | .leaf => [false]
  | .fork l r => toBits r ++ toBits l ++ [true]

private def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBits bs

private lemma ofBits_append (bs cs : List Bool) :
    ofBits (bs ++ cs) = ofBits bs + 2 ^ bs.length * ofBits cs := by
  induction bs with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [List.cons_append, ofBits, List.length_cons, ih, pow_succ]
    ring

private lemma ofBits_lt_pow (bs : List Bool) : ofBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [ofBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma ofBits_div_two (b : Bool) (bs : List Bool) :
    ofBits (b :: bs) / 2 = ofBits bs := by
  cases b <;> (simp [ofBits]; try omega)

private lemma ofBits_mod_four (b0 b1 : Bool) (bs : List Bool) :
    ofBits (b0 :: b1 :: bs) % 4 = b0.toNat + 2 * b1.toNat := by
  cases b0 <;> cases b1 <;> simp [ofBits] <;> omega

private lemma ofBits_div_four (b0 b1 : Bool) (bs : List Bool) :
    ofBits (b0 :: b1 :: bs) / 4 = ofBits bs := by
  cases b0 <;> cases b1 <;> simp [ofBits] <;> omega

private lemma testBit_ofBits (bs : List Bool) (k : ℕ) :
    (ofBits bs).testBit k = bs.getD k false := by
  induction bs generalizing k with
  | nil => simp [ofBits]
  | cons b bs ih =>
    cases k with
    | zero =>
      cases b <;> simp [ofBits, Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_succ, ofBits_div_two, ih]
      simp [List.getD]

private lemma digits_ofBits_append_true (bs : List Bool) :
    Nat.digits 2 (ofBits (bs ++ [true])) = (bs ++ [true]).map Bool.toNat := by
  induction bs with
  | nil =>
    simp [ofBits]
  | cons b bs ih =>
    have hpos : 0 < ofBits ((b :: bs) ++ [true]) := by
      rw [ofBits_append]
      have h1 : 0 < 2 ^ (b :: bs).length := by positivity
      have h2 : ofBits [true] = 1 := rfl
      rw [h2, mul_one]
      omega
    rw [Nat.digits_def' (by omega) hpos]
    have hmod : ofBits ((b :: bs) ++ [true]) % 2 = b.toNat := by
      rw [List.cons_append]
      cases b <;> simp [ofBits]
    have hdiv : ofBits ((b :: bs) ++ [true]) / 2 = ofBits (bs ++ [true]) := by
      rw [List.cons_append, ofBits_div_two]
    rw [hmod, hdiv, ih]
    simp

private lemma toWord_eq (t : BTree) :
    toWord t = ⟨ofBits (toBits t), (toBits t).length⟩ := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp only [toWord, fork, ihl, ihr, toBits]
    congr 1
    · rw [ofBits_append, ofBits_append]
      have h1 : ofBits [true] = 1 := rfl
      rw [h1, List.length_append]
      ring
    · simp only [List.length_append, List.length_singleton]
      omega

private lemma toBits_head_false (t : BTree) : ∃ rest, toBits t = false :: rest := by
  induction t with
  | leaf => exact ⟨[], rfl⟩
  | fork l r _ ihr =>
    obtain ⟨rest, hr⟩ := ihr
    exact ⟨rest ++ toBits l ++ [true], by simp [toBits, hr]⟩

private lemma toBits_length_odd (t : BTree) : Odd (toBits t).length := by
  induction t with
  | leaf => exact ⟨0, rfl⟩
  | fork l r ihl ihr =>
    obtain ⟨ml, hl⟩ := ihl
    obtain ⟨mr, hr⟩ := ihr
    refine ⟨ml + mr + 1, ?_⟩
    simp only [toBits, List.length_append, List.length_singleton, hl, hr]
    omega

private lemma toBits_tail_even (t : BTree) : Even (toBits t).tail.length := by
  obtain ⟨m, hm⟩ := toBits_length_odd t
  refine ⟨m, ?_⟩
  rw [List.length_tail, hm]
  omega

private lemma toBits_reflectTree_length (t : BTree) :
    (toBits (reflectTree t)).length = (toBits t).length := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp only [reflectTree, toBits, List.length_append, List.length_singleton, ihl, ihr]
    omega

private lemma foldl_reflectionStep_toBits (t : BTree) (st : List Word) :
    ((toBits t).map Bool.toNat).foldl reflectionStep st = toWord (reflectTree t) :: st := by
  induction t generalizing st with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp only [toBits, List.map_append, List.foldl_append, ihr, ihl]
    rfl

private lemma reflectionStep_of_toWord (t : BTree) :
    ((Nat.digits 2 ((toWord t).bits / 2)).foldl reflectionStep [leaf]).headD leaf =
      toWord (reflectTree t) := by
  cases t with
  | leaf => rfl
  | fork l r =>
    obtain ⟨rr, hr⟩ := toBits_head_false r
    have hbits : (toWord (.fork l r)).bits = ofBits (false :: (rr ++ toBits l ++ [true])) := by
      rw [toWord_eq]
      simp [toBits, hr]
    rw [hbits, ofBits_div_two, digits_ofBits_append_true]
    have hstep0 : reflectionStep [] (Bool.toNat false) = [leaf] := rfl
    have hfold :
        ((rr ++ toBits l ++ [true]).map Bool.toNat).foldl reflectionStep [leaf] =
          ((toBits (.fork l r)).map Bool.toNat).foldl reflectionStep [] := by
      have htb : toBits (.fork l r) = false :: (rr ++ toBits l ++ [true]) := by
        simp [toBits, hr]
      rw [htb, List.map_cons, List.foldl_cons, hstep0]
    rw [hfold, foldl_reflectionStep_toBits]
    rfl

private lemma rowStep_after_scan (t : BTree) :
    let remapped := (toWord t).bits / 2
    let reflected := (((Nat.digits 2 remapped).foldl reflectionStep [leaf]).headD leaf).bits / 2
    2 * (2 ^ (Nat.digits 2 reflected).length + reflected) =
      ofBits (toBits (reflectTree t) ++ [true]) := by
  dsimp only
  rw [reflectionStep_of_toWord]
  cases t with
  | leaf =>
    simp [reflectTree, toWord, leaf, toBits, ofBits]
  | fork l r =>
    obtain ⟨rl, hl⟩ := toBits_head_false (reflectTree l)
    have htb : toBits (reflectTree (.fork l r)) =
        false :: (rl ++ toBits (reflectTree r) ++ [true]) := by
      simp [reflectTree, toBits, hl]
    have hbits : (toWord (reflectTree (.fork l r))).bits =
        ofBits (false :: (rl ++ toBits (reflectTree r) ++ [true])) := by
      rw [toWord_eq, htb]
    rw [hbits, ofBits_div_two, digits_ofBits_append_true, List.length_map, htb]
    set mid := rl ++ toBits (reflectTree r) ++ [true]
    conv_rhs => rw [List.cons_append, ofBits, ofBits_append]
    have h1 : ofBits [true] = 1 := rfl
    rw [h1]
    simp only [Bool.toNat_false]
    ring

/- ### Part 2: `scanBits` bridge and Dyck balance stack-locality lemma -/

private def baseFourStepB (d : ℕ) (stack : List BTree) : List BTree :=
  match d, stack with
  | 0, rest => BTree.fork .leaf .leaf :: rest
  | 1, r :: rest => BTree.fork .leaf r :: rest
  | 2, l :: rest => BTree.fork l .leaf :: rest
  | 3, l :: r :: rest => BTree.fork l r :: rest
  | _, rest => rest

private def scanBits : List Bool → List BTree → List BTree
  | b0 :: b1 :: rest, st => scanBits rest (baseFourStepB (b0.toNat + 2 * b1.toNat) st)
  | _, st => st

private lemma baseFourStep_map (d : ℕ) (st : List BTree) :
    baseFourStep d (st.map toWord) = (baseFourStepB d st).map toWord := by
  match d, st with
  | 0, rest => rfl
  | 1, [] => rfl
  | 1, r :: rest => rfl
  | 2, [] => rfl
  | 2, l :: rest => rfl
  | 3, [] => rfl
  | 3, [_] => rfl
  | 3, l :: r :: rest => rfl
  | d + 4, rest => rfl

private lemma scanBits_append_even (bs cs : List Bool) (heven : Even bs.length)
    (st : List BTree) :
    scanBits (bs ++ cs) st = scanBits cs (scanBits bs st) := by
  match bs with
  | [] => rfl
  | [_] => simp at heven
  | b0 :: b1 :: rest =>
    have hrest : Even rest.length := by
      obtain ⟨m, hm⟩ := heven
      simp only [List.length_cons] at hm
      exact ⟨m - 1, by omega⟩
    simp only [List.cons_append, scanBits]
    exact scanBits_append_even rest cs hrest _

private lemma baseFourScan_ofBits_append_true (bs : List Bool) (heven : Even bs.length)
    (st : List BTree) :
    baseFourScan (ofBits (bs ++ [true])) (st.map toWord) = (scanBits bs st).map toWord := by
  match bs with
  | [] =>
    have h1 : ofBits ([] ++ [true]) = 1 := rfl
    rw [h1]
    unfold baseFourScan
    simp [scanBits]
  | [_] => simp at heven
  | b0 :: b1 :: rest =>
    have hrest : Even rest.length := by
      obtain ⟨m, hm⟩ := heven
      simp only [List.length_cons] at hm
      exact ⟨m - 1, by omega⟩
    have hgt : ¬ ofBits ((b0 :: b1 :: rest) ++ [true]) ≤ 2 := by
      have hpos : 1 ≤ ofBits (rest ++ [true]) := by
        rw [ofBits_append]
        have h1 : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by omega)
        have h2 : ofBits [true] = 1 := rfl
        rw [h2, mul_one]
        omega
      rw [List.cons_append, List.cons_append]
      cases b0 <;> cases b1 <;> simp [ofBits] <;> omega
    rw [baseFourScan, if_neg hgt]
    rw [List.cons_append, List.cons_append, ofBits_div_four, ofBits_mod_four, baseFourStep_map]
    simp only [scanBits]
    exact baseFourScan_ofBits_append_true rest hrest _

private def bal : List Bool → ℤ
  | [] => 0
  | false :: bs => bal bs + 1
  | true :: bs => bal bs - 1

private lemma bal_append (bs cs : List Bool) : bal (bs ++ cs) = bal bs + bal cs := by
  induction bs with
  | nil => simp [bal]
  | cons b bs ih =>
    cases b <;> simp [bal, ih] <;> omega

private lemma bal_even_of_len_even (bs : List Bool) (heven : Even bs.length) :
    ∃ k : ℤ, bal bs = 2 * k := by
  match bs with
  | [] => exact ⟨0, rfl⟩
  | [_] => simp at heven
  | b0 :: b1 :: rest =>
    have hrest : Even rest.length := by
      obtain ⟨m, hm⟩ := heven
      simp only [List.length_cons] at hm
      exact ⟨m - 1, by omega⟩
    obtain ⟨k, hk⟩ := bal_even_of_len_even rest hrest
    cases b0 <;> cases b1
    · exact ⟨k + 1, by simp [bal, hk]; omega⟩
    · exact ⟨k, by simp [bal, hk]⟩
    · exact ⟨k, by simp [bal, hk]⟩
    · exact ⟨k - 1, by simp [bal, hk]; omega⟩

private lemma bal_toBits (t : BTree) : bal (toBits t) = 1 := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp [toBits, bal_append, bal, ihl, ihr]

private lemma bal_toBits_prefix (t : BTree) (u v : List Bool)
    (huv : toBits t = u ++ v) (hu : u ≠ []) : 1 ≤ bal u := by
  induction t generalizing u v with
  | leaf =>
    simp only [toBits] at huv
    cases u with
    | nil => exact absurd rfl hu
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at huv
      obtain ⟨rfl, hnil⟩ := huv
      have hu' : u' = [] := List.append_eq_nil_iff.mp hnil.symm |>.1
      subst hu'
      simp [bal]
  | fork l r ihl ihr =>
    have htb : toBits (.fork l r) = toBits r ++ (toBits l ++ [true]) := by
      simp [toBits, List.append_assoc]
    rw [htb] at huv
    by_cases hlen1 : u.length ≤ (toBits r).length
    · have hu_take : u = (toBits r).take u.length := by
        have h1 := congrArg (List.take u.length) huv
        rw [List.take_left, List.take_append_of_le_length hlen1] at h1
        exact h1.symm
      exact ihr u ((toBits r).drop u.length)
        (by have h := (List.take_append_drop u.length (toBits r)).symm; rwa [← hu_take] at h) hu
    · have hr_take : toBits r = u.take (toBits r).length := by
        have h1 := congrArg (List.take (toBits r).length) huv
        rw [List.take_left, List.take_append_of_le_length (by omega)] at h1
        exact h1
      set u1 := u.drop (toBits r).length
      have hu_eq : u = toBits r ++ u1 := by
        conv_lhs => rw [← List.take_append_drop (toBits r).length u, ← hr_take]
      have hu1_ne : u1 ≠ [] := by
        intro hnil
        have : u.length ≤ (toBits r).length := by
          have := congrArg List.length hu_eq
          simp [hnil] at this
          omega
        omega
      have huv1 : toBits l ++ [true] = u1 ++ v := by
        rw [hu_eq, List.append_assoc] at huv
        exact List.append_cancel_left huv
      by_cases hlen2 : u1.length ≤ (toBits l).length
      · have hu1_take : u1 = (toBits l).take u1.length := by
          have h1 := congrArg (List.take u1.length) huv1
          rw [List.take_left, List.take_append_of_le_length hlen2] at h1
          exact h1.symm
        have hb1 := ihl u1 ((toBits l).drop u1.length)
          (by have h := (List.take_append_drop u1.length (toBits l)).symm; rwa [← hu1_take] at h) hu1_ne
        rw [hu_eq, bal_append, bal_toBits]
        omega
      · have hl_take : toBits l = u1.take (toBits l).length := by
          have h1 := congrArg (List.take (toBits l).length) huv1
          rw [List.take_left, List.take_append_of_le_length (by omega)] at h1
          exact h1
        set u2 := u1.drop (toBits l).length
        have hu1_eq : u1 = toBits l ++ u2 := by
          conv_lhs => rw [← List.take_append_drop (toBits l).length u1, ← hl_take]
        have hu2_ne : u2 ≠ [] := by
          intro hnil
          have : u1.length ≤ (toBits l).length := by
            have := congrArg List.length hu1_eq
            simp [hnil] at this
            omega
          omega
        have huv2 : [true] = u2 ++ v := by
          rw [hu1_eq, List.append_assoc] at huv1
          exact List.append_cancel_left huv1
        cases hu2 : u2 with
        | nil => exact absurd hu2 hu2_ne
        | cons x u2' =>
          rw [hu2] at huv2
          simp only [List.cons_append, List.cons.injEq] at huv2
          obtain ⟨rfl, hnil⟩ := huv2
          have hu2' : u2' = [] := List.append_eq_nil_iff.mp hnil.symm |>.1
          subst hu2'
          rw [hu_eq, hu1_eq, hu2, bal_append, bal_append, bal_toBits, bal_toBits]
          simp [bal]

private def stackWidth (st : List BTree) : ℕ :=
  (st.map fun t => (toBits t).length).sum

private lemma scanBits_locality (bs : List Bool) (heven : Even bs.length) (h : List BTree)
    (hbal : ∀ u v : List Bool, bs = u ++ v → Even u.length → u ≠ [] →
      2 ≤ 2 * (h.length : ℤ) + bal u) :
    (∀ rest, scanBits bs (h ++ rest) = scanBits bs h ++ rest) ∧
    2 * ((scanBits bs h).length : ℤ) = 2 * (h.length : ℤ) + bal bs ∧
    2 * (stackWidth (scanBits bs h) : ℤ) =
      2 * (stackWidth h : ℤ) + 2 * (bs.length : ℤ) + bal bs ∧
    (bs ≠ [] → ∃ l r hs, scanBits bs h = .fork l r :: hs) := by
  match bs with
  | [] =>
    refine ⟨fun _ => rfl, by simp [scanBits, bal], by simp [scanBits, bal], fun hne => absurd rfl hne⟩
  | [_] => simp at heven
  | b0 :: b1 :: rest =>
    have hrest : Even rest.length := by
      obtain ⟨m, hm⟩ := heven
      simp only [List.length_cons] at hm
      exact ⟨m - 1, by omega⟩
    have hstep_bal : 2 ≤ 2 * (h.length : ℤ) + bal [b0, b1] :=
      hbal [b0, b1] rest rfl ⟨1, rfl⟩ (by simp)
    set d := b0.toNat + 2 * b1.toNat
    set h' := baseFourStepB d h
    have hstep :
        (∀ tail, baseFourStepB d (h ++ tail) = h' ++ tail) ∧
        2 * (h'.length : ℤ) = 2 * (h.length : ℤ) + bal [b0, b1] ∧
        2 * (stackWidth h' : ℤ) = 2 * (stackWidth h : ℤ) + 4 + bal [b0, b1] ∧
        (∃ l r hs, h' = .fork l r :: hs) := by
      cases b0 <;> cases b1
      · refine ⟨fun _ => rfl, ?_, ?_, ⟨.leaf, .leaf, h, rfl⟩⟩
        · simp [h', d, baseFourStepB, bal]; omega
        · simp [h', d, baseFourStepB, stackWidth, toBits, bal]; omega
      · cases h with
        | nil => simp [bal] at hstep_bal
        | cons l hs =>
          refine ⟨fun _ => rfl, ?_, ?_, ⟨l, .leaf, hs, rfl⟩⟩
          · simp [h', d, baseFourStepB, bal]
          · simp [h', d, baseFourStepB, stackWidth, toBits, bal]; omega
      · cases h with
        | nil => simp [bal] at hstep_bal
        | cons r hs =>
          refine ⟨fun _ => rfl, ?_, ?_, ⟨.leaf, r, hs, rfl⟩⟩
          · simp [h', d, baseFourStepB, bal]
          · simp [h', d, baseFourStepB, stackWidth, toBits, bal]; omega
      · cases h with
        | nil => simp [bal] at hstep_bal
        | cons l hs =>
          cases hs with
          | nil => simp [bal] at hstep_bal
          | cons r hs' =>
            refine ⟨fun _ => rfl, ?_, ?_, ⟨l, r, hs', rfl⟩⟩
            · simp [h', d, baseFourStepB, bal]; omega
            · simp [h', d, baseFourStepB, stackWidth, toBits, bal]; omega
    obtain ⟨hstep_app, hstep_len, hstep_w, hstep_fork⟩ := hstep
    have hbal_rest : ∀ u v : List Bool, rest = u ++ v → Even u.length → u ≠ [] →
        2 ≤ 2 * (h'.length : ℤ) + bal u := by
      intro u v huv hu_even _
      have hb := hbal (b0 :: b1 :: u) v (by simp [huv])
        (by obtain ⟨m, hm⟩ := hu_even; exact ⟨m + 1, by simp; omega⟩) (by simp)
      have hba : bal (b0 :: b1 :: u) = bal [b0, b1] + bal u := by
        simpa using bal_append [b0, b1] u
      omega
    obtain ⟨ih_app, ih_len, ih_w, ih_fork⟩ := scanBits_locality rest hrest h' hbal_rest
    have hba_all : bal (b0 :: b1 :: rest) = bal [b0, b1] + bal rest := by
      simpa using bal_append [b0, b1] rest
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro tail
      simp only [scanBits]
      rw [hstep_app tail, ih_app tail]
    · change 2 * ((scanBits rest h').length : ℤ) = 2 * (h.length : ℤ) + bal (b0 :: b1 :: rest)
      omega
    · change 2 * (stackWidth (scanBits rest h') : ℤ) =
        2 * (stackWidth h : ℤ) + 2 * ((b0 :: b1 :: rest).length : ℤ) + bal (b0 :: b1 :: rest)
      simp only [List.length_cons]
      omega
    · intro _
      simp only [scanBits]
      cases rest with
      | nil => simpa [scanBits] using hstep_fork
      | cons _ _ => exact ih_fork (by simp)

private lemma scanBits_toBits_tail (R : BTree) (u : BTree) :
    ∃ T : BTree,
      (∀ rest, scanBits (toBits R).tail (u :: rest) = T :: rest) ∧
      (toBits T).length = (toBits R).length + (toBits u).length - 1 ∧
      ((∃ a b, u = .fork a b) → ∃ a b, T = .fork a b) := by
  obtain ⟨rtail, hR⟩ := toBits_head_false R
  have htail : (toBits R).tail = rtail := by simp [hR]
  have heven : Even rtail.length := by rw [← htail]; exact toBits_tail_even R
  have hbal_rtail : bal rtail = 0 := by
    have h1 := bal_toBits R
    rw [hR, bal] at h1
    omega
  have hbal_pref : ∀ p q : List Bool, rtail = p ++ q → Even p.length → p ≠ [] →
      2 ≤ 2 * (([u] : List BTree).length : ℤ) + bal p := by
    intro p q hpq _ _
    have h1 := bal_toBits_prefix R (false :: p) q (by simp [hR, hpq]) (by simp)
    simp only [bal, List.length_singleton, Nat.cast_one] at h1 ⊢
    omega
  obtain ⟨happ, hlen, hw, hfork⟩ := scanBits_locality rtail heven [u] hbal_pref
  have hlen1 : (scanBits rtail [u]).length = 1 := by
    simp only [List.length_singleton, Nat.cast_one, hbal_rtail] at hlen
    omega
  obtain ⟨T, hT⟩ := List.length_eq_one_iff.mp hlen1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro rest
    rw [htail]
    simpa [hT] using happ rest
  · rw [hT] at hw
    have hlenR : (toBits R).length = rtail.length + 1 := by simp [hR]
    simp only [stackWidth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hbal_rtail] at hw
    omega
  · intro hu
    cases rtail with
    | nil =>
      simp only [scanBits, List.cons.injEq, and_true] at hT
      subst hT
      exact hu
    | cons _ _ =>
      obtain ⟨a, b, hs, hhs⟩ := hfork (by simp)
      rw [hT] at hhs
      injection hhs with h1 _
      exact ⟨a, b, h1⟩

private lemma scanBits_cons_false (X : BTree) :
    ∃ a b : BTree,
      (∀ rest, scanBits (false :: toBits X) rest = .fork a b :: rest) ∧
      (toBits (.fork a b)).length = (toBits X).length + 2 := by
  have heven : Even (false :: toBits X).length := by
    obtain ⟨m, hm⟩ := toBits_length_odd X
    exact ⟨m + 1, by simp [hm]; omega⟩
  have hbal_all : bal (false :: toBits X) = 2 := by
    simp [bal, bal_toBits]
  have hbal_pref : ∀ p q : List Bool, false :: toBits X = p ++ q → Even p.length → p ≠ [] →
      2 ≤ 2 * (([] : List BTree).length : ℤ) + bal p := by
    intro p q hpq hp_even hp_ne
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons x p' =>
      simp only [List.cons_append, List.cons.injEq] at hpq
      obtain ⟨rfl, hp'⟩ := hpq
      have hp'_ne : p' ≠ [] := by
        intro hnil
        subst hnil
        simp at hp_even
      have h1 := bal_toBits_prefix X p' q hp' hp'_ne
      simp only [bal, List.length_nil, Nat.cast_zero] at h1 ⊢
      omega
  obtain ⟨happ, hlen, hw, hfork⟩ := scanBits_locality (false :: toBits X) heven [] hbal_pref
  have hlen1 : (scanBits (false :: toBits X) []).length = 1 := by
    simp only [List.length_nil, Nat.cast_zero, hbal_all] at hlen
    omega
  obtain ⟨a, b, hs, hhs⟩ := hfork (by simp)
  have hhs_nil : hs = [] := by
    rw [hhs] at hlen1
    simp only [List.length_cons] at hlen1
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hhs_nil
  refine ⟨a, b, ?_, ?_⟩
  · intro rest
    simpa [hhs] using happ rest
  · rw [hhs] at hw
    simp only [stackWidth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.length_cons, hbal_all] at hw
    omega

private lemma scanBits_two_trees (a b : BTree) :
    ∃ l r : BTree,
      (∀ rest, scanBits (toBits b ++ toBits a) rest = .fork l r :: rest) ∧
      (toBits (.fork l r)).length = (toBits b).length + (toBits a).length + 1 := by
  have heven : Even (toBits b ++ toBits a).length := by
    obtain ⟨mb, hmb⟩ := toBits_length_odd b
    obtain ⟨ma, hma⟩ := toBits_length_odd a
    exact ⟨mb + ma + 1, by simp [hmb, hma]; omega⟩
  have hbal_all : bal (toBits b ++ toBits a) = 2 := by
    simp [bal_append, bal_toBits]
  have hbal_pref : ∀ p q : List Bool, toBits b ++ toBits a = p ++ q → Even p.length → p ≠ [] →
      2 ≤ 2 * (([] : List BTree).length : ℤ) + bal p := by
    intro p q hpq hp_even hp_ne
    obtain ⟨k, hk⟩ := bal_even_of_len_even p hp_even
    have hge1 : 1 ≤ bal p := by
      by_cases hlen : p.length ≤ (toBits b).length
      · have hp_take : p = (toBits b).take p.length := by
          have h1 := congrArg (List.take p.length) hpq
          rw [List.take_left, List.take_append_of_le_length hlen] at h1
          exact h1.symm
        exact bal_toBits_prefix b p ((toBits b).drop p.length)
          (by have h := (List.take_append_drop p.length (toBits b)).symm; rwa [← hp_take] at h) hp_ne
      · have hb_take : toBits b = p.take (toBits b).length := by
          have h1 := congrArg (List.take (toBits b).length) hpq
          rw [List.take_left, List.take_append_of_le_length (by omega)] at h1
          exact h1
        set p1 := p.drop (toBits b).length
        have hp_eq : p = toBits b ++ p1 := by
          conv_lhs => rw [← List.take_append_drop (toBits b).length p, ← hb_take]
        have hp1_ne : p1 ≠ [] := by
          intro hnil
          have : p.length ≤ (toBits b).length := by
            have := congrArg List.length hp_eq
            simp [hnil] at this
            omega
          omega
        have hpq1 : toBits a = p1 ++ q := by
          rw [hp_eq, List.append_assoc] at hpq
          exact List.append_cancel_left hpq
        have h1 := bal_toBits_prefix a p1 q hpq1 hp1_ne
        rw [hp_eq, bal_append, bal_toBits]
        omega
    simp only [List.length_nil, Nat.cast_zero]
    omega
  obtain ⟨happ, hlen, hw, hfork⟩ := scanBits_locality (toBits b ++ toBits a) heven [] hbal_pref
  have hlen1 : (scanBits (toBits b ++ toBits a) []).length = 1 := by
    simp only [List.length_nil, Nat.cast_zero, hbal_all] at hlen
    omega
  have hne : toBits b ++ toBits a ≠ [] := by
    obtain ⟨_, hr⟩ := toBits_head_false b
    simp [hr]
  obtain ⟨l, r, hs, hhs⟩ := hfork hne
  have hhs_nil : hs = [] := by
    rw [hhs] at hlen1
    simp only [List.length_cons] at hlen1
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hhs_nil
  refine ⟨l, r, ?_, ?_⟩
  · intro rest
    simpa [hhs] using happ rest
  · rw [hhs] at hw
    simp only [stackWidth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.length_append, hbal_all] at hw
    omega

/- ### Part 3: Exact `(Phi, Psi)` decomposition of `rowStep` and tree sequence `A` -/

private def Phi (R : BTree) : BTree :=
  reflectTree ((scanBits (toBits R).tail [pTree]).headD .leaf)

private def Psi : BTree → BTree
  | .leaf => .leaf
  | .fork a b => reflectTree ((scanBits (toBits b ++ toBits a) []).headD .leaf)

private lemma Phi_spec (R : BTree) :
    ∃ T : BTree,
      (∀ rest, scanBits (toBits R).tail (pTree :: rest) = T :: rest) ∧
      Phi R = reflectTree T ∧
      (toBits (Phi R)).length = (toBits R).length + 2 ∧
      (∃ a b, Phi R = .fork a b) := by
  obtain ⟨T, hT, hw, hfk⟩ := scanBits_toBits_tail R pTree
  have hscan1 : scanBits (toBits R).tail [pTree] = [T] := hT []
  have hPhi : Phi R = reflectTree T := by simp [Phi, hscan1]
  have hfk' : ∃ a b, T = .fork a b := hfk ⟨.leaf, .leaf, rfl⟩
  obtain ⟨a, b, rfl⟩ := hfk'
  refine ⟨.fork a b, hT, hPhi, ?_, ⟨reflectTree b, reflectTree a, by rw [hPhi]; rfl⟩⟩
  rw [hPhi, toBits_reflectTree_length, hw]
  simp [pTree, toBits]

private lemma Psi_spec (a b : BTree) :
    ∃ T : BTree,
      (∀ rest, scanBits (toBits b ++ toBits a) rest = T :: rest) ∧
      Psi (.fork a b) = reflectTree T ∧
      (toBits (Psi (.fork a b))).length = (toBits (.fork a b)).length := by
  obtain ⟨l, r, hT, hw⟩ := scanBits_two_trees a b
  have hscan1 : scanBits (toBits b ++ toBits a) [] = [.fork l r] := hT []
  have hPsi : Psi (.fork a b) = reflectTree (.fork l r) := by simp [Psi, hscan1]
  refine ⟨.fork l r, hT, hPsi, ?_⟩
  rw [hPsi, toBits_reflectTree_length, hw]
  simp only [toBits, List.length_append, List.length_singleton]

private lemma rowStep_encU (L R : BTree) (hL : ∃ a b, L = .fork a b) :
    rowStep (ofBits (toBits R ++ toBits L ++ [true, true])) =
      ofBits (toBits (Psi L) ++ toBits (Phi R) ++ [true, true]) := by
  obtain ⟨a, b, rfl⟩ := hL
  obtain ⟨rtail, hR⟩ := toBits_head_false R
  have hdiv : ofBits (toBits R ++ toBits (.fork a b) ++ [true, true]) / 2 =
      ofBits ((rtail ++ (toBits b ++ toBits a) ++ [true, true]) ++ [true]) := by
    rw [hR]
    simp only [List.cons_append, List.nil_append, ofBits_div_two, toBits, List.append_assoc]
  have heven_rtail : Even rtail.length := by
    have := toBits_tail_even R
    simpa [hR] using this
  have heven_ba : Even (toBits b ++ toBits a).length := by
    obtain ⟨mb, hmb⟩ := toBits_length_odd b
    obtain ⟨ma, hma⟩ := toBits_length_odd a
    exact ⟨mb + ma + 1, by simp [hmb, hma]; omega⟩
  have heven_all : Even (rtail ++ (toBits b ++ toBits a) ++ [true, true]).length := by
    obtain ⟨k1, hk1⟩ := heven_rtail
    obtain ⟨k2, hk2⟩ := heven_ba
    refine ⟨k1 + k2 + 1, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hk2 ⊢
    omega
  obtain ⟨TR, hTR, hPhi, _, _⟩ := Phi_spec R
  obtain ⟨TL, hTL, hPsi, _⟩ := Psi_spec a b
  have hscan_full :
      scanBits (rtail ++ (toBits b ++ toBits a) ++ [true, true]) [pTree] = [.fork TL TR] := by
    rw [scanBits_append_even (rtail ++ (toBits b ++ toBits a)) [true, true]
      (by obtain ⟨k1, hk1⟩ := heven_rtail; obtain ⟨k2, hk2⟩ := heven_ba
          refine ⟨k1 + k2, ?_⟩
          simp only [List.length_append] at hk2 ⊢
          omega)]
    rw [scanBits_append_even rtail (toBits b ++ toBits a) heven_rtail]
    have h1 : scanBits rtail [pTree] = [TR] := by
      have := hTR []
      simpa [hR] using this
    rw [h1, hTL [TR]]
    rfl
  unfold rowStep
  rw [hdiv]
  have hp_map : [fork leaf leaf] = ([pTree] : List BTree).map toWord := rfl
  rw [hp_map, baseFourScan_ofBits_append_true _ heven_all [pTree], hscan_full]
  simp only [List.map_cons, List.map_nil, List.headD_cons]
  rw [rowStep_after_scan (.fork TL TR)]
  simp only [reflectTree, toBits, hPhi, hPsi, List.append_assoc]
  rfl

private def A : ℕ → BTree
  | 0 => .leaf
  | k + 1 => if k % 2 = 0 then Phi (A k) else Psi (A k)

private lemma A_odd_isFork (m : ℕ) : ∃ a b, A (2 * m + 1) = .fork a b := by
  have h1 : A (2 * m + 1) = Phi (A (2 * m)) := by simp [A]
  rw [h1]
  obtain ⟨_, _, _, _, hfk⟩ := Phi_spec (A (2 * m))
  exact hfk

private lemma A_even_succ (m : ℕ) : A (2 * m + 1) = Phi (A (2 * m)) := by
  simp [A]

private lemma A_odd_succ (m : ℕ) : A (2 * m + 2) = Psi (A (2 * m + 1)) := by
  simp [A]

private lemma iter_rowStep_eq (r : ℕ) :
    (rowStep^[r]) 56 =
      if r % 2 = 0 then ofBits (toBits (A r) ++ toBits (A (r + 1)) ++ [true, true])
      else ofBits (toBits (A (r + 1)) ++ toBits (A r) ++ [true, true]) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mod, ↓reduceIte]
    have hA0 : A 0 = .leaf := rfl
    have hA1 : A 1 = pTree := rfl
    rw [hA0, hA1]
    rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hpar : r % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
      simp only [hpar, ↓reduceIte]
      have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      rw [rowStep_encU (A (2 * m + 1)) (A (2 * m)) (A_odd_isFork m),
        ← A_even_succ m, ← A_odd_succ m]
    · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
      simp only [hpar, ↓reduceIte]
      have hev : (2 * m + 2) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      rw [rowStep_encU (A (2 * m + 1)) (A (2 * m + 2)) (A_odd_isFork m),
        ← A_odd_succ m]
      have hnext : Phi (A (2 * m + 2)) = A (2 * m + 3) := by
        simpa [Nat.mul_add] using (A_even_succ (m + 1)).symm
      rw [hnext]

private lemma A_even_width (m : ℕ) : (toBits (A (2 * m))).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : A (2 * (m + 1)) = Psi (Phi (A (2 * m))) := by
      have ha := A_odd_succ m
      have hb := A_even_succ m
      rw [← hb]
      simpa [Nat.mul_add] using ha
    rw [h1]
    obtain ⟨_, _, _, hwPhi, a, b, hab⟩ := Phi_spec (A (2 * m))
    rw [hab] at hwPhi ⊢
    obtain ⟨_, _, _, hwPsi⟩ := Psi_spec a b
    rw [hwPsi, hwPhi, ih]
    omega

/- ### Part 5: Fast chunked kernel certification of `∃ X, A 660 = S0 X` -/

private def fuel2 {α : Type} (step : α → Option α) : ℕ → α → α × Bool
  | 0, x => match step x with | some y => (y, false) | none => (x, true)
  | k + 1, x =>
      match fuel2 step k x with
      | (y, true) => (y, true)
      | (y, false) => fuel2 step k y

private lemma fuel2_spec {α : Type} {step : α → Option α} {P : α → Prop}
    (hstep : ∀ x y, P x → step x = some y → P y) :
    ∀ k x, P x → P (fuel2 step k x).1 ∧ ((fuel2 step k x).2 = true → step (fuel2 step k x).1 = none) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    unfold fuel2
    cases h : step x with
    | none => exact ⟨hx, fun _ => h⟩
    | some y => exact ⟨hstep x y hx h, fun hc => by cases hc⟩
  | succ k ih =>
    intro x hx
    unfold fuel2
    have h1 := ih x hx
    cases hr : fuel2 step k x with
    | mk y done =>
      rw [hr] at h1
      cases done with
      | true => exact ⟨h1.1, fun _ => h1.2 rfl⟩
      | false => exact ih y h1.1

private def scan8Chunk (chunk : ℕ) (st : List BTree) : List BTree :=
  let s1 := baseFourStepB (chunk % 4) st
  let c1 := chunk / 4
  let s2 := baseFourStepB (c1 % 4) s1
  let c2 := c1 / 4
  let s3 := baseFourStepB (c2 % 4) s2
  let c3 := c2 / 4
  let s4 := baseFourStepB (c3 % 4) s3
  let c4 := c3 / 4
  let s5 := baseFourStepB (c4 % 4) s4
  let c5 := c4 / 4
  let s6 := baseFourStepB (c5 % 4) s5
  let c6 := c5 / 4
  let s7 := baseFourStepB (c6 % 4) s6
  let c7 := c6 / 4
  baseFourStepB (c7 % 4) s7

private def scanPairsFast : ℕ → ℕ → List BTree → List BTree
  | 0, _, st => st
  | c + 1, m, st =>
      if c >= 7 then
        scanPairsFast (c - 7) (m / 65536) (scan8Chunk (m % 65536) st)
      else
        scanPairsFast c (m / 4) (baseFourStepB (m % 4) st)

private def scanPairsRef : ℕ → ℕ → List BTree → List BTree
  | 0, _, st => st
  | c + 1, m, st => scanPairsRef c (m / 4) (baseFourStepB (m % 4) st)

private lemma scan8Chunk_eq (m : ℕ) (st : List BTree) :
    scanPairsRef 8 m st = scan8Chunk (m % 65536) st := by
  have hm0 : (m % 65536) % 4 = m % 4 := by omega
  have hm1 : (m % 65536 / 4) % 4 = (m / 4) % 4 := by omega
  have hm2 : (m % 65536 / 4 / 4) % 4 = (m / 4 / 4) % 4 := by omega
  have hm3 : (m % 65536 / 4 / 4 / 4) % 4 = (m / 4 / 4 / 4) % 4 := by omega
  have hm4 : (m % 65536 / 4 / 4 / 4 / 4) % 4 = (m / 4 / 4 / 4 / 4) % 4 := by omega
  have hm5 : (m % 65536 / 4 / 4 / 4 / 4 / 4) % 4 = (m / 4 / 4 / 4 / 4 / 4) % 4 := by omega
  have hm6 : (m % 65536 / 4 / 4 / 4 / 4 / 4 / 4) % 4 = (m / 4 / 4 / 4 / 4 / 4 / 4) % 4 := by omega
  have hm7 : (m % 65536 / 4 / 4 / 4 / 4 / 4 / 4 / 4) % 4 =
      (m / 4 / 4 / 4 / 4 / 4 / 4 / 4) % 4 := by omega
  simp only [scanPairsRef, scan8Chunk, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]

private lemma scanPairsRef_add (a b m : ℕ) (st : List BTree) :
    scanPairsRef (a + b) m st = scanPairsRef b (m / 4 ^ a) (scanPairsRef a m st) := by
  induction a generalizing m st with
  | zero => simp [scanPairsRef]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, scanPairsRef, ih (m / 4), Nat.div_div_eq_div_mul]
    simp [scanPairsRef, pow_succ, mul_comm]

private lemma scanPairsFast_eq_ref (c m : ℕ) (st : List BTree) :
    scanPairsFast c m st = scanPairsRef c m st := by
  induction c using Nat.strong_induction_on generalizing m st with
  | _ c ih =>
    cases c with
    | zero => simp [scanPairsFast, scanPairsRef]
    | succ c =>
      unfold scanPairsFast
      split_ifs with hc
      · have hlt : c - 7 < c + 1 := by omega
        rw [ih (c - 7) hlt]
        have heq : c + 1 = 8 + (c - 7) := by omega
        rw [heq, scanPairsRef_add 8 (c - 7) m st, scan8Chunk_eq]
        rfl
      · rw [ih c (by omega)]
        rfl

private lemma scanPairsRef_ofBits (bs cs : List Bool) (c : ℕ) (hc : bs.length = 2 * c)
    (st : List BTree) :
    scanPairsRef c (ofBits (bs ++ cs)) st = scanBits bs st := by
  induction c generalizing bs st with
  | zero =>
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs
    rfl
  | succ c ih =>
    match bs with
    | [] => simp at hc
    | [_] => simp at hc; omega
    | b0 :: b1 :: rest =>
      have hrest : rest.length = 2 * c := by simp at hc; omega
      simp only [List.cons_append, scanPairsRef, scanBits, ofBits_div_four, ofBits_mod_four]
      exact ih rest hrest _

private def emitAux : BTree → ℕ → ℕ
  | .leaf, acc => 2 * acc
  | .fork l r, acc => emitAux l (emitAux r (2 * acc + 1))

private lemma emitAux_eq (t : BTree) (acc : ℕ) :
    emitAux t acc = 2 ^ (toBits t).length * acc + ofBits (toBits (reflectTree t)) := by
  induction t generalizing acc with
  | leaf =>
    simp [emitAux, toBits, reflectTree, ofBits]
  | fork l r ihl ihr =>
    simp only [emitAux, ihl, ihr, reflectTree, toBits]
    rw [ofBits_append, ofBits_append]
    have h1 : ofBits [true] = 1 := rfl
    have hwl : (toBits (reflectTree l)).length = (toBits l).length := toBits_reflectTree_length l
    have hwr : (toBits (reflectTree r)).length = (toBits r).length := toBits_reflectTree_length r
    simp only [List.length_append, List.length_singleton, h1, hwl, hwr, pow_add, pow_one]
    ring

private def emitStack : List BTree → ℕ → ℕ
  | [], acc => acc
  | t :: st, acc => emitStack st (emitAux t acc)

private def emitChunk : ℕ → List BTree → ℕ → ℕ → List BTree × ℕ × ℕ
  | 0, st, ch, mul => (st, ch, mul)
  | _, [], ch, mul => ([], ch, mul)
  | k + 1, .leaf :: st, ch, mul => emitChunk k st (ch + ch) (mul + mul)
  | k + 1, .fork l r :: st, ch, mul => emitChunk k (r :: l :: st) (ch + ch + 1) (mul + mul)

private lemma emitChunk_spec (k : ℕ) (st : List BTree) (acc ch mul : ℕ) :
    let res := emitChunk k st ch mul
    emitStack res.1 (acc * res.2.2 + res.2.1) = emitStack st (acc * mul + ch) := by
  induction k generalizing st ch mul with
  | zero => rfl
  | succ k ih =>
    cases st with
    | nil => rfl
    | cons t st =>
      cases t with
      | leaf =>
        have h1 : acc * (mul + mul) + (ch + ch) = 2 * (acc * mul + ch) := by ring
        simpa [emitChunk, emitStack, emitAux, h1] using ih st (ch + ch) (mul + mul)
      | fork l r =>
        have h1 : acc * (mul + mul) + (ch + ch + 1) = 2 * (acc * mul + ch) + 1 := by ring
        simpa [emitChunk, emitStack, emitAux, h1] using ih (r :: l :: st) (ch + ch + 1) (mul + mul)

private def emitReflLoop : ℕ → List BTree → ℕ → Option ℕ
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | k + 1, st, acc =>
      let (st', ch, mul) := emitChunk 16 st 0 1
      let acc' := acc * mul + ch
      if acc' == 0 then none else emitReflLoop k st' acc'

private lemma emitReflLoop_spec (k : ℕ) (st : List BTree) (acc res : ℕ)
    (h : emitReflLoop k st acc = some res) :
    res = emitStack st acc := by
  induction k generalizing st acc with
  | zero =>
    cases st with
    | nil =>
      simp only [emitReflLoop, Option.some.injEq] at h
      exact h.symm
    | cons _ _ =>
      simp [emitReflLoop] at h
  | succ k ih =>
    cases st with
    | nil =>
      simp only [emitReflLoop, Option.some.injEq] at h
      exact h.symm
    | cons t st =>
      unfold emitReflLoop at h
      dsimp only at h
      split_ifs at h with hz
      have hrec := ih _ _ h
      have hch := emitChunk_spec 16 (t :: st) acc 0 1
      simpa [hrec] using hch

private def phiTree (pairs m : ℕ) : BTree :=
  (scanPairsFast pairs (m / 2) [pTree]).headD .leaf

private def psiTree (pairs m : ℕ) : BTree :=
  (scanPairsFast pairs m []).headD .leaf

private def emitReflOpt (t : BTree) : Option ℕ :=
  emitReflLoop 45 [t] 1

private lemma phiTree_spec (R : BTree) (j : ℕ) (hj : (toBits R).length = 2 * j + 1) :
    reflectTree (phiTree j (ofBits (toBits R ++ [true]))) = Phi R := by
  obtain ⟨rtail, hR⟩ := toBits_head_false R
  have hlen : rtail.length = 2 * j := by simp [hR] at hj; omega
  have hdiv : ofBits (toBits R ++ [true]) / 2 = ofBits (rtail ++ [true]) := by
    rw [hR, List.cons_append, ofBits_div_two]
  unfold phiTree Phi
  rw [scanPairsFast_eq_ref, hdiv, scanPairsRef_ofBits rtail [true] j hlen [pTree], hR]
  rfl

private lemma psiTree_spec (L : BTree) (hL : ∃ a b, L = .fork a b)
    (j : ℕ) (hj : (toBits L).length = 2 * j + 1) :
    reflectTree (psiTree j (ofBits (toBits L ++ [true]))) = Psi L := by
  obtain ⟨a, b, rfl⟩ := hL
  have hlen : (toBits b ++ toBits a).length = 2 * j := by
    simp only [toBits, List.length_append, List.length_singleton] at hj ⊢
    omega
  have hbits : toBits (.fork a b) ++ [true] = (toBits b ++ toBits a) ++ [true, true] := by
    simp [toBits, List.append_assoc]
  unfold psiTree Psi
  rw [scanPairsFast_eq_ref, hbits, scanPairsRef_ofBits (toBits b ++ toBits a) [true, true] j hlen []]

private lemma emitReflOpt_spec (t : BTree) (res : ℕ) (h : emitReflOpt t = some res) :
    res = ofBits (toBits (reflectTree t) ++ [true]) := by
  have h1 := emitReflLoop_spec 45 [t] 1 res h
  simp only [emitStack, emitAux_eq, mul_one] at h1
  rw [h1, ofBits_append, toBits_reflectTree_length]
  have ht : ofBits [true] = 1 := rfl
  rw [ht]
  ring

private def stepTwo : ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ)
  | (0, _, _) => none
  | (rem + 1, j, m) =>
      if m == 0 then none
      else
        match emitReflOpt (phiTree j m) with
        | none => none
        | some m1 =>
          match emitReflOpt (psiTree (j + 1) m1) with
          | none => none
          | some m2 => some (rem, j + 1, m2)

private lemma stepTwo_inv (s1 s2 : ℕ × ℕ × ℕ)
    (hinv : s1.2.2 = ofBits (toBits (A (2 * s1.2.1)) ++ [true]))
    (hstep : stepTwo s1 = some s2) :
    s2.2.2 = ofBits (toBits (A (2 * s2.2.1)) ++ [true]) ∧ s2.1 + s2.2.1 = s1.1 + s1.2.1 := by
  rcases s1 with ⟨rem, j, m⟩
  dsimp only at hinv ⊢
  cases rem with
  | zero => simp [stepTwo] at hstep
  | succ rem =>
    simp only [stepTwo] at hstep
    split_ifs at hstep with hz
    cases hm1 : emitReflOpt (phiTree j m) with
    | none => simp [hm1] at hstep
    | some m1 =>
      simp only [hm1] at hstep
      cases hm2 : emitReflOpt (psiTree (j + 1) m1) with
      | none => simp [hm2] at hstep
      | some m2 =>
        simp only [hm2, Option.some.injEq] at hstep
        subst hstep
        dsimp only
        have hm1_eq : m1 = ofBits (toBits (A (2 * j + 1)) ++ [true]) := by
          rw [emitReflOpt_spec _ _ hm1, hinv, phiTree_spec (A (2 * j)) j (A_even_width j),
            ← A_even_succ j]
        have hw1 : (toBits (A (2 * j + 1))).length = 2 * (j + 1) + 1 := by
          obtain ⟨_, _, _, hwPhi, _⟩ := Phi_spec (A (2 * j))
          rw [A_even_succ j, hwPhi, A_even_width j]
          omega
        have hm2_eq : m2 = ofBits (toBits (A (2 * (j + 1))) ++ [true]) := by
          rw [emitReflOpt_spec _ _ hm2, hm1_eq,
            psiTree_spec (A (2 * j + 1)) (A_odd_isFork j) (j + 1) hw1]
          have hsucc := A_odd_succ j
          simpa [Nat.mul_add] using congrArg (fun t => ofBits (toBits t ++ [true])) hsucc.symm
        exact ⟨hm2_eq, by omega⟩

/- ### Additions for steps H1 and H2: record bit 4 of every odd-indexed tree in one pass -/

private def enc (t : BTree) : ℕ := ofBits (toBits t ++ [true])

private lemma A_odd_width (j : ℕ) : (toBits (A (2 * j + 1))).length = 2 * (j + 1) + 1 := by
  obtain ⟨_, _, _, h2, _⟩ := Phi_spec (A (2 * j))
  rw [A_even_succ j, h2, A_even_width j]
  omega

private def stepAcc : ℕ × ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | (0, _, _, _) => none
  | (rem + 1, j, m, acc) =>
      if m == 0 then none
      else
        match emitReflOpt (phiTree j m) with
        | none => none
        | some m1 =>
          match emitReflOpt (psiTree (j + 1) m1) with
          | none => none
          | some m2 => some (rem, j + 1, m2, if m1.testBit 4 then acc ||| 2 ^ j else acc)

private def AccInv (s : ℕ × ℕ × ℕ × ℕ) : Prop :=
  s.2.2.1 = enc (A (2 * s.2.1)) ∧ s.1 + s.2.1 = 329 ∧
    ∀ k, s.2.2.2.testBit k = (decide (k < s.2.1) && (enc (A (2 * k + 1))).testBit 4)

private lemma stepAcc_inv (s1 s2 : ℕ × ℕ × ℕ × ℕ) (hinv : AccInv s1)
    (hstep : stepAcc s1 = some s2) : AccInv s2 := by
  rcases s1 with ⟨rem, j, m, acc⟩
  obtain ⟨hm, hsum, hacc⟩ := hinv
  dsimp only at hm hsum hacc
  cases rem with
  | zero => simp [stepAcc] at hstep
  | succ rem =>
    simp only [stepAcc] at hstep
    split_ifs at hstep with hz
    cases hm1 : emitReflOpt (phiTree j m) with
    | none => simp [hm1] at hstep
    | some m1 =>
      simp only [hm1] at hstep
      cases hm2 : emitReflOpt (psiTree (j + 1) m1) with
      | none => simp [hm2] at hstep
      | some m2 =>
        simp only [hm2, Option.some.injEq] at hstep
        subst hstep
        have hm1_eq : m1 = enc (A (2 * j + 1)) := by
          rw [emitReflOpt_spec _ _ hm1, hm, enc, phiTree_spec (A (2 * j)) j (A_even_width j),
            ← A_even_succ j]
          rfl
        have hm2_eq : m2 = enc (A (2 * (j + 1))) := by
          rw [emitReflOpt_spec _ _ hm2, hm1_eq, enc,
            psiTree_spec (A (2 * j + 1)) (A_odd_isFork j) (j + 1) (A_odd_width j)]
          have hsucc := A_odd_succ j
          simpa [Nat.mul_add, enc] using congrArg (fun t => ofBits (toBits t ++ [true])) hsucc.symm
        refine ⟨hm2_eq, by dsimp only; omega, ?_⟩
        intro k
        dsimp only
        subst hm1_eq
        by_cases hb : (enc (A (2 * j + 1))).testBit 4 = true
        · rw [if_pos hb, Nat.testBit_or, hacc k, Nat.testBit_two_pow]
          rcases lt_trichotomy k j with hk | rfl | hk
          · have h1 : k < j + 1 := by omega
            have h2 : ¬ j = k := by omega
            simp [hk, h1, h2]
          · simp [hb]
          · have h1 : ¬ k < j + 1 := by omega
            have h2 : ¬ j = k := by omega
            have h3 : ¬ k < j := by omega
            simp [h1, h2, h3]
        · rw [if_neg hb, hacc k]
          rcases lt_trichotomy k j with hk | rfl | hk
          · have h1 : k < j + 1 := by omega
            simp [hk, h1]
          · simp only [Bool.not_eq_true] at hb
            simp [hb]
          · have h1 : ¬ k < j + 1 := by omega
            have h3 : ¬ k < j := by omega
            simp [h1, h3]

private def MASK : ℕ :=
  89730230949009247295343188483666965380246001457737300402018269985101827169924400799533305682003490

private def checkAll : Bool :=
  match fuel2 stepAcc 9 (329, 0, 2, 0) with
  | ((0, 329, _, acc), true) => acc == MASK
  | _ => false

private lemma checkAll_true : checkAll = true := by decide +kernel

private lemma mask_spec (k : ℕ) (hk : k < 329) :
    MASK.testBit k = (enc (A (2 * k + 1))).testBit 4 := by
  have hchk := checkAll_true
  unfold checkAll at hchk
  have hfuel := fuel2_spec (P := AccInv) (fun s1 s2 h1 hst => stepAcc_inv s1 s2 h1 hst)
    9 (329, 0, 2, 0) ⟨rfl, rfl, fun k => by simp⟩
  cases hf : fuel2 stepAcc 9 (329, 0, 2, 0) with
  | mk state done =>
    rw [hf] at hchk hfuel
    rcases state with ⟨rem, j, m, acc⟩
    obtain ⟨⟨_, hsum, hacc⟩, _⟩ := hfuel
    dsimp only at hsum hacc
    cases rem with
    | succ _ => simp at hchk
    | zero =>
      cases done with
      | false => simp at hchk
      | true =>
        have hj : j = 329 := by omega
        subst hj
        simp only [beq_iff_eq] at hchk
        rw [← hchk, hacc k]
        simp [hk]

private lemma entry_eq (n : ℕ) (hn : 1 ≤ n) : entry n = (enc (A (4 * n + 1))).testBit 4 := by
  have h4n : 2 * (2 * n) = 4 * n := by omega
  unfold entry
  rw [iter_rowStep_eq (4 * n)]
  have hev : (4 * n) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte, testBit_ofBits]
  have hw : (toBits (A (4 * n))).length = 4 * n + 1 := by
    simpa [h4n] using A_even_width (2 * n)
  have hw1 : (toBits (A (4 * n + 1))).length = 4 * n + 3 := by
    have := A_odd_width (2 * n)
    rw [h4n] at this
    omega
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hw]
  have hsub : 4 * n + 5 - (4 * n + 1) = 4 := by omega
  rw [hsub, enc, testBit_ofBits, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
    List.getElem?_append_left (by omega)]

private lemma entry_mask (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 164) : entry n = MASK.testBit (2 * n) := by
  rw [entry_eq n hn, mask_spec (2 * n) (by omega)]
  congr 3
  omega

end OMA.P_oeis_a179831_R1_H2

theorem OMA.solution : OMA.R_oeis_a179831_R1.H2 := by
  show ((Finset.range 164).filter fun i => OMA.S_oeis_a179831.entry (i + 1) = false).card = 119
  have hc : (Finset.range 164).filter (fun i => OMA.S_oeis_a179831.entry (i + 1) = false) =
      (Finset.range 164).filter
        (fun i => OMA.P_oeis_a179831_R1_H2.MASK.testBit (2 * (i + 1)) = false) := by
    apply Finset.filter_congr
    intro i hi
    have hi' : i < 164 := Finset.mem_range.mp hi
    rw [OMA.P_oeis_a179831_R1_H2.entry_mask (i + 1) (by omega) (by omega)]
  rw [hc]
  decide +kernel

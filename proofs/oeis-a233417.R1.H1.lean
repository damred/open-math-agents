import OMAReductions.R_oeis_a233417_R1

-- Credit: @damred
-- The coefficient of X^n in the product of (1 + X^i) for 1 ≤ i ≤ k
-- counts partitions into distinct parts at most k. Evaluate this product
-- at 2^101. There are at most 2^k subsets, so no digit carries for k ≤ 100.

private def radix : Nat := 2 ^ 101

private def packed : Nat → Nat
  | 0 => 1
  | k+1 => packed k * (1 + radix ^ (k+1))

private def coeff (x i : Nat) := x / radix ^ i % radix

private theorem noCarry (x y : Nat) (h : ∀ i, coeff x i + coeff y i < radix) (i : Nat) :
    coeff (x+y) i = coeff x i + coeff y i := by
  have divsum (j : Nat) : (x+y) / radix^j = x / radix^j + y / radix^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, ← Nat.div_div_eq_div_mul x,
        ← Nat.div_div_eq_div_mul y]
      generalize hx : x / radix ^ j = a
      generalize hy : y / radix ^ j = b
      have small := h j
      unfold coeff at small
      rw [hx, hy] at small
      have eq : a + b = a % radix + b % radix + radix * (a / radix + b / radix) := by
        rw [Nat.mul_add]
        have := Nat.mod_add_div a radix
        have := Nat.mod_add_div b radix
        omega
      rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt small, Nat.zero_add]
  unfold coeff
  rw [divsum, Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i)

private theorem shift (x k i : Nat) :
    coeff (radix ^ k * x) i = if k ≤ i then coeff x (i-k) else 0 := by
  have pos : 0 < radix := by decide
  unfold coeff
  split
  next h =>
    rw [show radix^i = radix^k * radix^(i-k) by rw [← Nat.pow_add, Nat.add_sub_of_le h],
      Nat.mul_div_mul_left _ _ (Nat.pow_pos pos)]
  next h =>
    obtain ⟨z, hz⟩ := Nat.pow_dvd_pow radix (show i+1 ≤ k by omega)
    rw [hz, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    simp [Nat.mul_div_cancel_left _ (Nat.pow_pos pos : 0 < radix^i)]

private theorem packed_step (k i : Nat) (hk : k < 100) :
    coeff (packed (k+1)) i = coeff (packed k) i +
      if k+1 ≤ i then coeff (packed k) (i-(k+1)) else 0 := by
  have bound (j : Nat) (hj : j ≤ 100) : ∀ t, coeff (packed j) t ≤ 2 ^ j := by
    induction j with
    | zero =>
      intro t
      unfold coeff
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
    | succ j ih =>
      have h := ih (by omega)
      have est (t : Nat) :
          coeff (packed j) t + coeff (radix ^ (j+1) * packed j) t ≤ 2 ^ (j+1) := by
        rw [shift, Nat.pow_succ]
        have := h t
        have := h (t-(j+1))
        split <;> omega
      intro t
      rw [packed, Nat.mul_add, Nat.mul_one, Nat.mul_comm (packed j),
        noCarry _ _ (fun u => Nat.lt_of_le_of_lt (est u)
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (show j+1 < 101 by omega)))]
      exact est t
  have small (t : Nat) :
      coeff (packed k) t + coeff (radix ^ (k+1) * packed k) t < radix := by
    rw [shift]
    have := bound k (by omega) t
    have := bound k (by omega) (t-(k+1))
    have top : 2^(k+1) < radix := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at top
    split <;> omega
  rw [packed, Nat.mul_add, Nat.mul_one, Nat.mul_comm (packed k), noCarry _ _ small, shift]

open OMA.S_oeis_a233417

-- Partitions using each of the parts 1,...,k at most once.
private def choices (k n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter fun p => ∀ i ∈ p.parts, i ≤ k

private theorem memChoices {n k : ℕ} (p : Nat.Partition n) :
    p ∈ choices k n ↔ p.parts.Nodup ∧ ∀ i ∈ p.parts, i ≤ k := by
  simp [choices, Nat.Partition.distincts]

private theorem splitChoices (k n : ℕ) :
    (choices (k+1) n).card = (choices k n).card +
      if k+1 ≤ n then (choices k (n-(k+1))).card else 0 := by
  let S := choices (k+1) n
  let P := fun p : Nat.Partition n => k+1 ∈ p.parts
  have absent : S.filter (fun p => ¬ P p) = choices k n := by
    ext p
    simp only [S, P, Finset.mem_filter, memChoices]
    constructor
    · rintro ⟨⟨nd, le⟩, miss⟩
      refine ⟨nd, fun i hi => ?_⟩
      have ne : i ≠ k+1 := fun e => miss (e ▸ hi)
      have := le i hi
      omega
    · rintro ⟨nd, le⟩
      exact ⟨⟨nd, fun i hi => Nat.le.step (le i hi)⟩, fun h => Nat.not_succ_le_self k (le _ h)⟩
  have splitting := Finset.card_filter_add_card_filter_not (s := S) P
  rw [absent, Nat.add_comm] at splitting
  change S.card = _
  rw [← splitting]
  congr 1
  split
  next h =>
    let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) h
    have parts (p : Nat.Partition (n-(k+1))) :
        (e.symm p).val.parts = (k+1) ::ₘ p.parts :=
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
    have equiv (p : Nat.Partition (n-(k+1))) :
        (e.symm p).val ∈ S.filter P ↔ p ∈ choices k (n-(k+1)) := by
      rw [Finset.mem_filter, and_iff_left (show P (e.symm p).val from (e.symm p).property)]
      unfold S
      rw [memChoices, memChoices, parts, Multiset.nodup_cons]
      constructor
      · rintro ⟨⟨miss, nd⟩, le⟩
        refine ⟨nd, fun i hi => ?_⟩
        have ne : i ≠ k+1 := fun eq => miss (eq ▸ hi)
        have hi' := le i (Multiset.mem_cons_of_mem hi)
        omega
      · rintro ⟨nd, le⟩
        refine ⟨⟨fun h => Nat.not_succ_le_self k (le _ h), nd⟩, fun i hi => ?_⟩
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · exact le_rfl
        · exact Nat.le.step (le _ hi)
    symm
    refine Finset.card_bij (fun p _ => (e.symm p).val) (fun p hp => (equiv p).mpr hp) ?_ ?_
    · intro p _ q' _ eq
      exact e.symm.injective (Subtype.ext eq)
    · intro p hp
      let z : {p : Nat.Partition n // k+1 ∈ p.parts} := ⟨p, (Finset.mem_filter.mp hp).2⟩
      refine ⟨e z, (equiv _).mp ?_, ?_⟩ <;> rw [e.symm_apply_apply]
      · exact hp
  next h =>
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun p hp =>
      h (Nat.Partition.le_of_mem_parts (p := p) (Finset.mem_filter.mp hp).2)

private theorem countPacked (k : ℕ) (hk : k ≤ 100) (n : ℕ) :
    (choices k n).card = coeff (packed k) n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      have h : choices 0 0 = Finset.univ := by ext p; simp only [memChoices, Finset.mem_univ, iff_true]; simp
      rw [h, Finset.card_univ, Fintype.card_unique]
      decide
    | succ n =>
      have h : choices 0 (n+1) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        have he : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun _ hi =>
          Nat.not_le_of_lt (p.parts_pos hi) ((memChoices p).mp hp |>.2 _ hi)
        have eq := p.parts_sum
        simp [he] at eq
      have gt : 1 < radix^(n+1) := Nat.one_lt_pow (by omega) (by decide)
      simp [h, packed, coeff, Nat.div_eq_of_lt gt]
  | succ k ih =>
    rw [splitChoices, packed_step k n (by omega), ih (by omega), ih (by omega)]

private theorem qPacked {n : ℕ} (h : n ≤ 100) : q n = coeff (packed 100) n := by
  have eq : choices 100 n = Nat.Partition.distincts n := by
    apply Finset.filter_true_of_mem
    intro p _ i hi
    exact (Nat.Partition.le_of_mem_parts (p := p) hi).trans h
  rw [← countPacked 100 (by decide), eq]
  rfl

-- Trial division, with a square bound to keep each certificate small.
private def clearThrough (p : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => (p % (m+2) != 0) && clearThrough p m

private theorem tested {p m : ℕ} (h : clearThrough p m = true)
    (lo : 2 ≤ p) (hi : p < (m+2)*(m+2)) : Nat.Prime p := by
  have aux (k : ℕ) (hk : clearThrough p k = true) :
      ∀ d, 2 ≤ d → d ≤ k+1 → ¬ d ∣ p := by
    induction k with
    | zero => intros; omega
    | succ k ih =>
      rw [clearThrough, Bool.and_eq_true, bne_iff_ne] at hk
      intro d hd hdk
      by_cases he : d = k + 2
      · subst d
        exact fun hdiv => hk.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih hk.2 d hd (by omega)
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, fun d hd hle => aux m h d hd ?_⟩
  have := Nat.sqrt_lt.mpr hi
  omega

-- Each table entry records a witness k and a trial division cutoff m.
-- Index n is the original argument. Entries outside the stated ranges are unused.

private def plusData (n : ℕ) : ℕ × ℕ :=
  ([(1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0),
    (1, 1), (2, 1), (1, 1), (2, 1), (1, 2), (2, 2), (2, 2),
    (1, 3), (2, 3), (2, 3), (4, 5), (6, 6), (1, 5), (2, 5),
    (5, 8), (3, 9), (4, 9), (5, 11), (3, 12), (4, 12), (13, 18),
    (1, 12), (2, 12), (2, 13), (2, 15), (5, 23), (3, 23), (1, 20),
    (2, 20), (5, 30), (5, 33), (1, 26), (2, 26), (1, 30), (2, 30),
    (5, 46), (1, 36), (2, 36), (4, 49), (3, 55), (4, 55), (1, 49),
    (2, 49), (10, 104), (1, 59), (2, 59), (1, 66), (2, 66), (7, 119),
    (1, 78), (2, 78), (2, 83), (4, 111), (7, 159), (7, 168), (6, 167),
    (14, 266), (8, 205), (7, 208), (5, 189), (7, 232), (12, 325), (5, 221),
    (3, 209), (4, 209), (1, 180), (2, 180), (2, 189), (13, 490), (8, 383),
    (3, 295), (4, 295), (4, 310), (1, 264), (2, 264), (3, 374), (4, 374),
    (16, 885), (1, 332), (2, 332), (14, 937), (7, 649), (3, 515), (1, 415),
    (2, 415), (26, 1821), (7, 815), (5, 720), (8, 933), (8, 975), (1, 562),
    (2, 562), (10, 1316), (23, 2465)] : List (ℕ × ℕ)).getD n (0, 0)

private def minusData (n : ℕ) : ℕ × ℕ :=
  ([(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0),
    (2, 0), (2, 0), (1, 1), (2, 1), (2, 1), (1, 2), (2, 2),
    (1, 3), (2, 3), (4, 4), (1, 4), (2, 4), (2, 5), (1, 6),
    (2, 6), (3, 9), (4, 9), (1, 9), (2, 9), (5, 14), (9, 18),
    (1, 12), (2, 12), (3, 18), (4, 18), (4, 20), (1, 18), (2, 18),
    (5, 28), (5, 30), (11, 43), (6, 38), (1, 28), (2, 28), (5, 43),
    (1, 34), (2, 34), (1, 39), (2, 39), (4, 52), (3, 59), (4, 59),
    (1, 52), (2, 52), (4, 70), (17, 148), (7, 106), (1, 70), (2, 70),
    (2, 74), (7, 134), (5, 122), (1, 92), (2, 92), (2, 97), (3, 138),
    (4, 138), (3, 154), (4, 154), (1, 133), (2, 133), (4, 180), (5, 221),
    (8, 282), (7, 285), (5, 257), (5, 270), (3, 255), (4, 255), (3, 281),
    (4, 281), (5, 345), (5, 362), (1, 264), (2, 264), (4, 357), (1, 303),
    (2, 303), (7, 565), (8, 619), (1, 363), (2, 363), (2, 380), (7, 712),
    (7, 745), (9, 900), (12, 1126), (8, 892), (23, 1943), (7, 930), (8, 1019),
    (7, 1015), (8, 1113), (5, 934)] : List (ℕ × ℕ)).getD n (0, 0)

private def checkAt (n : ℕ) (data : ℕ × ℕ) (plus : Bool) : Bool :=
  let k := data.1
  let m := data.2
  let x := coeff (packed 100) k * coeff (packed 100) (n-k)
  let p := if plus then x+1 else x-1
  decide (1 ≤ k ∧ k ≤ n/2 ∧ 2 ≤ p ∧ p < (m+2)*(m+2)) && clearThrough p m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificates : ∀ n : Fin 101,
    (1 < n.val → checkAt n.val (plusData n.val) true = true) ∧
    (5 < n.val → checkAt n.val (minusData n.val) false = true) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a233417_R1.H1 := by
  intro n hn hmax
  obtain ⟨hp, hm⟩ := certificates ⟨n, by omega⟩
  constructor
  · specialize hp hn
    change checkAt n (plusData n) true = true at hp
    simp only [checkAt, if_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hl, hu, lo, hi⟩, test⟩ := hp
    unfold a
    apply Finset.card_pos.mpr
    refine ⟨(plusData n).1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, ?_⟩⟩
    rw [qPacked (show (plusData n).1 ≤ 100 by omega),
      qPacked (show n - (plusData n).1 ≤ 100 by omega)]
    exact tested test lo hi
  · intro hn'
    specialize hm hn'
    change checkAt n (minusData n) false = true at hm
    simp only [checkAt, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hl, hu, lo, hi⟩, test⟩ := hm
    refine ⟨(minusData n).1, hl, by omega, ?_⟩
    rw [qPacked (show (minusData n).1 ≤ 100 by omega),
      qPacked (show n - (minusData n).1 ≤ 100 by omega)]
    exact tested test lo hi

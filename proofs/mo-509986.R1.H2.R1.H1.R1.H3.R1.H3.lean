import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1

-- Credit: @damred
open Finset Polynomial

-- Every cyclotomic factor at 2 divides the corresponding Mersenne number.
private theorem factor_bound (d : ℕ) :
    ((cyclotomic d ℤ).eval 2).natAbs ∣ 2 ^ d - 1 := by
  have h := eval_dvd (x := (2 : ℤ)) (cyclotomic.dvd_X_pow_sub_one d ℤ)
  rw [eval_sub, eval_pow, eval_X, eval_one] at h
  have e : (2 : ℤ) ^ d - 1 = ((2 ^ d - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    push_cast
    rfl
  rw [e] at h
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

-- For a fixed exponent d, each prime square costs at least 32 bits.
-- The strict upper bound 2^d gives the saving of one in d - 1.
private theorem group_bound (d : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 65536 < q ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (d + 1) - 1) :
    32 * s.card ≤ d := by
  have hd : (∏ q ∈ s, q ^ 2) ∣ 2 ^ (d + 1) - 1 := by
    refine prod_dvd_of_isRelPrime ?_ (fun q hq => (hs q hq).2.2)
    intro q hq r hr hne
    exact Nat.coprime_iff_isRelPrime.mp
      (((Nat.coprime_primes (hs q hq).2.1 (hs r hr).2.1).mpr hne).pow 2 2)
  have hp : 1 < 2 ^ (d + 1) := Nat.one_lt_pow (by omega) (by decide)
  have strict : 2 ^ (32 * s.card) < 2 ^ (d + 1) := by
    calc
      _ = ∏ _q ∈ s, (65536 : ℕ) ^ 2 := by rw [pow_mul, prod_const]; rfl
      _ ≤ ∏ q ∈ s, q ^ 2 := prod_le_prod' fun q hq =>
        Nat.pow_le_pow_left (hs q hq).1.le 2
      _ ≤ 2 ^ (d + 1) - 1 := Nat.le_of_dvd (by omega) hd
      _ < _ := by omega
  by_contra! h
  exact strict.not_ge (Nat.pow_le_pow_right (by decide) h)

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H3 := by
  classical
  intro Y
  let L := Nat.log 2 (Nat.log 2 Y) + 1
  let D := Nat.sqrt (64 * L)
  let f (q : ℕ) := orderOf (2 : ZMod q) - 1
  let S := {q : ℕ | 65536 < q ∧ q ≤ Y ∧ q.Prime ∧
      0 < orderOf (2 : ZMod q) ∧ (orderOf (2 : ZMod q)) ^ 2 ≤ 64 * L ∧
      q ^ 2 ∣ ((cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}
  have fin : S.Finite := (Set.finite_Iic Y).subset fun _ h => h.2.1
  change S.ncard ≤ L
  rw [Set.ncard_eq_toFinset_card S fin]
  have maps : (↑fin.toFinset : Set ℕ).MapsTo f (range D) := by
    intro q hq
    have h := fin.mem_toFinset.mp hq
    have le : orderOf (2 : ZMod q) ≤ D := Nat.le_sqrt.mpr (by
      rw [← sq]; exact h.2.2.2.2.1)
    have pos := h.2.2.2.1
    exact mem_range.mpr (by unfold f; omega)
  have count : 32 * fin.toFinset.card ≤ ∑ i ∈ range D, i := by
    rw [card_eq_sum_card_fiberwise maps, Finset.mul_sum]
    refine sum_le_sum fun i _ => group_bound i _ ?_
    intro q hq
    obtain ⟨hq, hi⟩ := mem_filter.mp hq
    obtain ⟨lo, _, prime, pos, _, dvd⟩ := fin.mem_toFinset.mp hq
    have eq : i + 1 = orderOf (2 : ZMod q) := by unfold f at hi; omega
    rw [eq]
    exact ⟨lo, prime, dvd.trans (factor_bound _)⟩
  have total : (∑ i ∈ range D, i) * 2 ≤ 64 * L := by
    rw [sum_range_id_mul_two]
    exact (Nat.mul_le_mul_left D (Nat.sub_le D 1)).trans (Nat.sqrt_le _)
  omega

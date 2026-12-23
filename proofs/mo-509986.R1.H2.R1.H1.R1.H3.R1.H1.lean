import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1

-- Credit: @damred
open Polynomial Finset

-- The order d rules out q in every factor with index a proper divisor of d.
private theorem lift_square {q d : ℕ} (hp : q.Prime) (hd : 0 < d)
    (ord : orderOf (2 : ZMod q) = d) (hs : q ^ 2 ∣ 2 ^ d - 1) :
    q ^ 2 ∣ ((cyclotomic d ℤ).eval 2).natAbs := by
  let F (i : ℕ) := (cyclotomic i ℤ).eval 2
  let absN : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  have prod : ∏ i ∈ d.divisors, absN (F i) = 2 ^ d - 1 := by
    rw [← map_prod]
    unfold F
    rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hd, eval_sub, eval_pow, eval_X, eval_one]
    change ((2 : ℤ) ^ d - 1).natAbs = _
    have cast : ((2 ^ d - 1 : ℕ) : ℤ) = 2 ^ d - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      push_cast
      rfl
    rw [← cast, Int.natAbs_natCast]
  have cop : q.Coprime (∏ i ∈ d.divisors.erase d, absN (F i)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    obtain ⟨hne, hmem⟩ := mem_erase.mp hi
    apply hp.coprime_iff_not_dvd.mpr
    intro hq
    have div : (q : ℤ) ∣ F i := Int.natAbs_dvd_natAbs.mp (by
      rw [Int.natAbs_natCast]; exact hq)
    have h := div.trans (eval_dvd (x := (2 : ℤ)) (cyclotomic.dvd_X_pow_sub_one i ℤ))
    rw [eval_sub, eval_pow, eval_X, eval_one] at h
    have cast : ((2 ^ i - 1 : ℕ) : ℤ) = 2 ^ i - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      push_cast
      rfl
    rw [← cast] at h
    have hn : q ∣ 2 ^ i - 1 := by exact_mod_cast h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hn
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero] at hz
    exact hne (Nat.dvd_antisymm (Nat.dvd_of_mem_divisors hmem)
      (ord ▸ orderOf_dvd_of_pow_eq_one hz))
  rw [← prod, ← mul_prod_erase _ _ (Nat.mem_divisors_self d hd.ne')] at hs
  exact (cop.pow_left 2).dvd_of_dvd_mul_right hs

-- Since d is odd, 2d is either 2 or 6 modulo 8.
private theorem residues {q d : ℕ} (lo : 5 ≤ q) (h : q % 8 = 1 ∨ q % 8 = 7)
    (odd : Odd d) (half : d ∣ (q - 1) / 2) :
    (q % 8 = 1 ∧ 8 * d ∣ q - 1) ∨
    (q % 8 = 7 ∧ (8 * d ∣ q + 2 * d - 1 ∨ 8 * d ∣ q - 2 * d - 1)) := by
  have cop : Nat.Coprime 8 d := (Nat.coprime_two_left.mpr odd).pow_left 3
  have sub : d ∣ q - 1 := by
    rw [show q - 1 = 2 * ((q - 1) / 2) by omega]
    exact dvd_mul_of_dvd_right half _
  have dbl : d ∣ 2 * d := dvd_mul_left _ _
  rcases h with h | h
  · exact Or.inl ⟨h, cop.mul_dvd_of_dvd_of_dvd (by omega) sub⟩
  refine Or.inr ⟨h, ?_⟩
  obtain ⟨k, hk⟩ := odd
  by_cases ha : 8 ∣ q + 2 * d - 1
  · left
    apply cop.mul_dvd_of_dvd_of_dvd ha
    rw [show q + 2 * d - 1 = q - 1 + 2 * d by omega]
    exact Nat.dvd_add sub dbl
  · right
    apply cop.mul_dvd_of_dvd_of_dvd (by omega)
    rw [show q - 2 * d - 1 = q - 1 - 2 * d by omega]
    exact Nat.dvd_sub sub dbl

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro q lo hp h odd half sq
  have pos : 0 < orderOf (2 : ZMod q) := by obtain ⟨k, hk⟩ := odd; omega
  exact ⟨lift_square hp pos rfl sq, residues lo h odd half⟩

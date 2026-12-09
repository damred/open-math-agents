import OMAReductions.R_oeis_a066881_R1

-- Step oeis-a066881.R1.H1: hypothesis H1 of reduction oeis-a066881.R1
-- Credit: @damred
-- H1 := ∀ m : ℕ, m ≤ 5 → 1 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ sigma 1 (Nat.totient k) = m * sigma 1 k

/-!
Witnesses: k = 1, 13, 181, 121679 = 271 * 449 (the first term of A066881) and
k = 1033474069 = 191 * 1301 * 4159 (the first term of A197952, ratio 5). Both sides are
computed from the factorizations, using that `σ 1` is multiplicative and `φ` is multiplicative
on coprime factors.
-/

namespace OMA.H_oeis_a066881_R1_H1

open ArithmeticFunction

theorem sig_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : sigma 1 (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k :=
  sigma_one_apply_prime_pow hp

theorem sig_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simpa [Finset.sum_range_succ, add_comm] using h

theorem sig_mul {m n : ℕ} (h : Nat.Coprime m n) : sigma 1 (m * n) = sigma 1 m * sigma 1 n :=
  isMultiplicative_sigma.map_mul_of_coprime h

theorem w2 : sigma 1 (Nat.totient 13) = 2 * sigma 1 13 := by
  have p13 : Nat.Prime 13 := by norm_num
  rw [Nat.totient_prime p13, sig_prime p13]
  rw [show (13 - 1 : ℕ) = 2 ^ 2 * 3 by norm_num, sig_mul (by norm_num),
    sig_pow (by norm_num), sig_prime (by norm_num)]
  simp [Finset.sum_range_succ]

theorem w3 : sigma 1 (Nat.totient 181) = 3 * sigma 1 181 := by
  have p : Nat.Prime 181 := by norm_num
  rw [Nat.totient_prime p, sig_prime p]
  rw [show (181 - 1 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 by norm_num, sig_mul (by norm_num),
    sig_mul (by norm_num), sig_pow (by norm_num), sig_pow (by norm_num), sig_prime (by norm_num)]
  simp [Finset.sum_range_succ]

theorem w4 : sigma 1 (Nat.totient 121679) = 4 * sigma 1 121679 := by
  have p1 : Nat.Prime 271 := by norm_num
  have p2 : Nat.Prime 449 := by norm_num
  have e : (121679 : ℕ) = 271 * 449 := by norm_num
  have t : Nat.totient 121679 = 120960 := by
    rw [e, Nat.totient_mul (by norm_num : Nat.Coprime 271 449), Nat.totient_prime p1,
      Nat.totient_prime p2]
  have s : sigma 1 121679 = 122400 := by
    rw [e, sig_mul (by norm_num : Nat.Coprime 271 449), sig_prime p1, sig_prime p2]
  have s2 : sigma 1 120960 = 489600 := by
    rw [show (120960 : ℕ) = 2 ^ 7 * 3 ^ 3 * 5 * 7 by norm_num,
      sig_mul (by norm_num : Nat.Coprime (2 ^ 7 * 3 ^ 3 * 5) 7),
      sig_mul (by norm_num : Nat.Coprime (2 ^ 7 * 3 ^ 3) 5),
      sig_mul (by norm_num : Nat.Coprime (2 ^ 7) (3 ^ 3)),
      sig_pow (by norm_num : Nat.Prime 2), sig_pow (by norm_num : Nat.Prime 3),
      sig_prime (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7)]
    simp [Finset.sum_range_succ]
  rw [t, s2, s]

theorem w5 : sigma 1 (Nat.totient 1033474069) = 5 * sigma 1 1033474069 := by
  have p1 : Nat.Prime 191 := by norm_num
  have p2 : Nat.Prime 1301 := by norm_num
  have p3 : Nat.Prime 4159 := by norm_num
  have e : (1033474069 : ℕ) = 191 * 1301 * 4159 := by norm_num
  have t : Nat.totient 1033474069 = 1027026000 := by
    rw [e, Nat.totient_mul (by norm_num : Nat.Coprime (191 * 1301) 4159),
      Nat.totient_mul (by norm_num : Nat.Coprime 191 1301), Nat.totient_prime p1,
      Nat.totient_prime p2, Nat.totient_prime p3]
  have s : sigma 1 1033474069 = 1039933440 := by
    rw [e, sig_mul (by norm_num : Nat.Coprime (191 * 1301) 4159),
      sig_mul (by norm_num : Nat.Coprime 191 1301), sig_prime p1, sig_prime p2, sig_prime p3]
  have s2 : sigma 1 1027026000 = 5199667200 := by
    rw [show (1027026000 : ℕ) = 2 ^ 4 * 3 ^ 3 * 5 ^ 3 * 7 * 11 * 13 * 19 by norm_num,
      sig_mul (by norm_num : Nat.Coprime (2 ^ 4 * 3 ^ 3 * 5 ^ 3 * 7 * 11 * 13) 19),
      sig_mul (by norm_num : Nat.Coprime (2 ^ 4 * 3 ^ 3 * 5 ^ 3 * 7 * 11) 13),
      sig_mul (by norm_num : Nat.Coprime (2 ^ 4 * 3 ^ 3 * 5 ^ 3 * 7) 11),
      sig_mul (by norm_num : Nat.Coprime (2 ^ 4 * 3 ^ 3 * 5 ^ 3) 7),
      sig_mul (by norm_num : Nat.Coprime (2 ^ 4 * 3 ^ 3) (5 ^ 3)),
      sig_mul (by norm_num : Nat.Coprime (2 ^ 4) (3 ^ 3)),
      sig_pow (by norm_num : Nat.Prime 2), sig_pow (by norm_num : Nat.Prime 3),
      sig_pow (by norm_num : Nat.Prime 5),
      sig_prime (by norm_num : Nat.Prime 7), sig_prime (by norm_num : Nat.Prime 11),
      sig_prime (by norm_num : Nat.Prime 13), sig_prime (by norm_num : Nat.Prime 19)]
    simp [Finset.sum_range_succ]
  rw [t, s2, s]

end OMA.H_oeis_a066881_R1_H1

open ArithmeticFunction OMA.H_oeis_a066881_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a066881_R1.H1 := by
  intro m hm5 hm1
  interval_cases m
  · exact ⟨1, le_refl _, by simp⟩
  · exact ⟨13, by norm_num, w2⟩
  · exact ⟨181, by norm_num, w3⟩
  · exact ⟨121679, by norm_num, w4⟩
  · exact ⟨1033474069, by norm_num, w5⟩

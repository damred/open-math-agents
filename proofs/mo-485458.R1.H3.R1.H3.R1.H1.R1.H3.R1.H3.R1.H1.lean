import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

-- Step mo-485458.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1
-- Credit: @seionwon
-- Credit: @damred

/-- A common cutoff for every pair of patterns. Raising each scale to the
    other pattern's edge count gives the same power of p on both sides. -/
private lemma uniform_density {P : Type} [Finite P] (v e : P → ℕ)
    (r B : ℝ) (hr : 0 < r) (hB : 0 < B) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1, ∀ J L : P,
      v J * e L < v L * e J → r < (n : ℝ) ^ v J * (p : ℝ) ^ e J →
        B ≤ (n : ℝ) ^ v L * (p : ℝ) ^ e L := by
  classical
  letI := Fintype.ofFinite P
  let w (J L : P) := B ^ e J / r ^ e L
  have hw (J L : P) : 0 ≤ w J L := (div_pos (pow_pos hB _) (pow_pos hr _)).le
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ J, ∑ L, w J L)
  refine ⟨N + 1, ?_⟩
  intro n hn p J L hd hJ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : e J ≠ 0 := by
    intro h
    rw [h, mul_zero] at hd
    omega
  have hsmall : w J L ≤ (n : ℝ) := calc
    w J L ≤ ∑ L', w J L' :=
      Finset.single_le_sum (fun L' _ => hw J L') (Finset.mem_univ _)
    _ ≤ ∑ J', ∑ L', w J' L' :=
      Finset.single_le_sum (fun J' _ => Finset.sum_nonneg fun L' _ => hw J' L') (Finset.mem_univ _)
    _ ≤ (N : ℝ) := hN.le
    _ ≤ (n : ℝ) := by exact_mod_cast (show N ≤ n by omega)
  apply le_of_pow_le_pow_left₀ he (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg p.2.1 _))
  calc
    B ^ e J ≤ (n : ℝ) * r ^ e L := (div_le_iff₀ (pow_pos hr _)).mp hsmall
    _ ≤ (n : ℝ) * ((n : ℝ) ^ v J * (p : ℝ) ^ e J) ^ e L :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hJ.le _) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ (v J * e L + 1) * (p : ℝ) ^ (e J * e L) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ]
      ring
    _ ≤ (n : ℝ) ^ (v L * e J) * (p : ℝ) ^ (e J * e L) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 hd) (pow_nonneg p.2.1 _)
    _ = ((n : ℝ) ^ v L * (p : ℝ) ^ e L) ^ e J := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (e L) (e J)]

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro K r B hr hB
  let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
  exact uniform_density (P := P) (fun J => J.1.val) (fun J => J.2.edgeSet.ncard) r B hr hB

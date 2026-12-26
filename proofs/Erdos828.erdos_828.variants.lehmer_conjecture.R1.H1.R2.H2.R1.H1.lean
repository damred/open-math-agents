import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1

-- Credit: @damred
-- A prime above all factors of m must be odd. Then m is odd too,
-- forcing that prime to be at least five. On the odd numbers through
-- 300 the totient exceeds 5/12 of its argument.

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem odd_bound : ∀ i : Fin 150,
    5*(2*i.val+1) < 12*(2*i.val+1).totient := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro m p c k hm hm' _ hp hmax _ hrel hk he
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hqp := hmax q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩)
  have hq2 := hq.two_le
  have hp2 := hp.eq_two_or_odd.resolve_left (by omega)
  have hd2 : 2 ∣ p-1 := by omega
  have hm2 : 2 ∣ m-1 := hrel.symm ▸ dvd_mul_of_dvd_left hd2 c
  have hq3 : 3 ≤ q := by
    by_cases h : q = 2
    · rw [h] at hd
      omega
    · omega
  have hp5 : 5 ≤ p := by omega
  have hc := Nat.mul_le_mul_right c (show 4 ≤ p-1 by omega)
  have hlo := odd_bound ⟨m/2, by omega⟩
  change 5*(2*(m/2)+1) < 12*(2*(m/2)+1).totient at hlo
  rw [show 2*(m/2)+1 = m by omega] at hlo
  have hkm := Nat.mul_le_mul_right m.totient hk
  omega

import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1.H1 := by
  intro N m a hN hmN _ ha q z hq _ hqz hEq
  have hNpos : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsum : ∑ i, 1 / (a i : ℚ) ≤ m / N := by
    calc ∑ i, 1 / (a i : ℚ) ≤ ∑ _i : Fin m, 1 / (N : ℚ) := by
          apply Finset.sum_le_sum
          intro i _
          exact one_div_le_one_div_of_le hNpos (by exact_mod_cast ha i)
      _ = m / N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hq' : 1 / (q : ℚ) ≤ 1 / N := one_div_le_one_div_of_le hNpos (by exact_mod_cast hq)
  have hz' : 1 / (z : ℚ) < 1 / N :=
    one_div_lt_one_div_of_lt hNpos (by exact_mod_cast (by omega : N < z))
  have hm : (m : ℚ) + 2 ≤ N := by exact_mod_cast hmN
  have e1 : (1 : ℚ) - m / N - 2 / N = (N - m - 2) / N := by field_simp
  have e2 : (2 : ℚ) / N = 1 / N + 1 / N := by ring
  have hnn : (0 : ℚ) ≤ (N - m - 2) / N := div_nonneg (by linarith) hNpos.le
  linarith

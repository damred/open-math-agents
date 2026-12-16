import OMAReductions.R_Erdos939_erdos_939_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos939_erdos_939_R1_H1_R1_H2_R1.H1 := by
  intro c m hc hm hlo hhi
  have hp : 0 < c ^ 4 := Nat.pow_pos hc
  have heq := Nat.mul_div_cancel' hlo
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm hlo) hp, ?_, heq⟩
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [heq, ← Nat.pow_add]
  exact hhi

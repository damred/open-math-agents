import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1

-- Credit: @damred
-- Test the two relevant residues in each block of eight. In this range the
-- exclusion holds even without a primality test.
private def excluded (q : ℕ) : Prop := ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks : ∀ i : Fin 112, ∀ j : Fin 64,
    let base := 8192 + 8 * (64 * i.val + j.val)
    excluded (base + 1) ∧ excluded (base + 7) := by
  unfold excluded
  decide +kernel

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro q lo hi _ residue
  let k := (q - 8192) / 8
  have hk : k < 7168 := by unfold k; omega
  have h := blocks ⟨k / 64, by omega⟩ ⟨k % 64, by omega⟩
  change excluded q
  dsimp only at h
  rcases residue with hq | hq
  · refine (show q = 8192 + 8 * (64 * (k / 64) + k % 64) + 1 from ?_) ▸ h.1
    unfold k
    omega
  · refine (show q = 8192 + 8 * (64 * (k / 64) + k % 64) + 7 from ?_) ▸ h.2
    unfold k
    omega

import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1

-- Credit: @damred
-- For an ordered factorization with both factors greater than one,
-- a ≤ 17 and b ≤ 150. The shifted product is determined by n.
open Arxiv.«1601.03081»

private def shifted (n : ℕ) : ℕ :=
  if n = 35 then 48 else if n = 119 then 144 else 320

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem small :
    ∀ i : Fin 18, ∀ j : Fin 151,
      1 < i.val ∧ i.val ≤ j.val ∧ i.val * j.val ≤ 300 ∧
        2 * (i.val+1) * (j.val+1) ∣ (i.val+j.val)^2 + (i.val*j.val+1)^2 →
      (i.val+1)*(j.val+1) = shifted (i.val*j.val) := by
  decide +kernel

private theorem value {n a b : ℕ} (hn : n ≤ 300) (h : IsCrystalWithComponents n a b)
    (hab : a ≤ b) : (a+1)*(b+1) = shifted n := by
  obtain ⟨_, ha, _, rfl, hd⟩ := h
  have ha' : a < 18 := by
    apply Nat.lt_of_not_ge
    intro hh
    have := Nat.mul_le_mul hh (Nat.le_trans hh hab)
    omega
  have hb' : b < 151 := by
    have := Nat.mul_le_mul_right b (show 2 ≤ a from ha)
    omega
  exact small ⟨a,ha'⟩ ⟨b,hb'⟩ ⟨ha,hab,hn,hd⟩

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1.H1 := by
  intro n a b c e hn h₁ h₂ hab hce _
  refine ⟨shifted n, ?_⟩
  rw [value hn h₁ hab, value hn h₂ hce, Nat.pow_two]

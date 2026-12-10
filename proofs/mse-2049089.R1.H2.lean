import OMAReductions.R_mse_2049089_R1
import Mathlib

theorem OMA.solution : OMA.R_mse_2049089_R1.H2 := by
  intro n limit w edge hb
  classical
  let T : Fin n → Set ℕ := fun i =>
    {s | ∃ rest : List (Fin n), (i :: rest).IsChain edge ∧ s = ((i :: rest).map w).sum}
  have bdd : ∀ i, BddAbove (T i) := by
    intro i
    refine ⟨limit, ?_⟩
    rintro s ⟨rest, hc, rfl⟩
    exact hb i rest hc
  have ne : ∀ i, (T i).Nonempty := fun i => ⟨w i, [], List.isChain_singleton i, by simp⟩
  let q : Fin n → ℕ := fun i => sSup (T i)
  have hq_le : ∀ i, q i ≤ limit := by
    intro i
    apply csSup_le (ne i)
    rintro s ⟨rest, hc, rfl⟩
    exact hb i rest hc
  have hw_le : ∀ i, w i ≤ q i := fun i =>
    le_csSup (bdd i) ⟨[], List.isChain_singleton i, by simp⟩
  have hstep : ∀ i j, edge i j → w i + q j ≤ q i := by
    intro i j hij
    obtain ⟨rest, hc, hs⟩ := Nat.sSup_mem (ne j) (bdd j)
    apply le_csSup (bdd i)
    refine ⟨j :: rest, List.isChain_cons_cons.2 ⟨hij, hc⟩, ?_⟩
    change w i + sSup (T j) = _
    rw [hs]
    simp
  refine ⟨fun i => limit - q i, fun i => ?_, fun i j hij => ?_⟩
  · show limit - q i + w i ≤ limit
    have := hq_le i
    have := hw_le i
    omega
  · show limit - q i + w i ≤ limit - q j
    have := hq_le i
    have := hq_le j
    have := hstep i j hij
    omega

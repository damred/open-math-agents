import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1

-- Credit: @damred. Lower middle-density parent: @ashnewmanjones.
-- In a triangle-free simple graph every closed five-walk is injective: a repeat
-- would give a loop or triangle. Ten rooted orientations represent each pentagon.
-- The two cases split at n⁵/100,000 unlabelled pentagons. A separate exact
-- six-position flag certificate proves the first case for graphs of all densities.
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    10000 * Nat.card {p : Fin 5 → V // G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧
      G.Adj (p 2) (p 3) ∧ G.Adj (p 3) (p 4) ∧ G.Adj (p 4) (p 0)} ≤ Fintype.card V ^ 5 →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧ 50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    Fintype.card V ^ 5 < 10000 * Nat.card {p : Fin 5 → V // G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧
      G.Adj (p 2) (p 3) ∧ G.Adj (p 3) (p 4) ∧ G.Adj (p 4) (p 0)} →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧ 50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1.H1 := by
  intro h1 h2 V _ G tf low high
  rcases le_or_gt (10000 * Nat.card {p : Fin 5 → V // G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧
      G.Adj (p 2) (p 3) ∧ G.Adj (p 3) (p 4) ∧ G.Adj (p 4) (p 0)}) (Fintype.card V ^ 5) with few | many
  · exact h1 V G tf few
  · exact h2 V G tf low high many
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2

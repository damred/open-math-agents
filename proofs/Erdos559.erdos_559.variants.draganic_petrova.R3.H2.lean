import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R3

-- Step Erdos559.erdos_559.variants.draganic_petrova.R3.H2: hypothesis H2 of reduction Erdos559.erdos_559.variants.draganic_petrova.R3
-- Credit: @damred
-- H2 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.maxDegree ≤ 3 →     ∃ H : SimpleGraph (Bool × Bool × Bool × Fin n),       H.IsRegularOfDegree 3 ∧ G.IsContained H

/-!
König's doubling. For a graph `K` on `V`, `dbl K` lives on `Bool × V`: two copies of `K`, and each
vertex of degree below 3 is joined to its twin. A vertex of degree `d` gets degree `d + 1` if
`d < 3` and keeps degree `d = 3` otherwise. Starting from degrees at most 3, three doublings make
every degree exactly 3, and `u ↦ (false, false, false, u)` embeds `G`.
-/

namespace OMA.H_Erdos559_R3_H2

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- König's doubling: two copies of `K`, each vertex of degree below 3 joined to its twin. -/
def dbl (K : SimpleGraph V) : SimpleGraph (Bool × V) where
  Adj x y := (x.1 = y.1 ∧ K.Adj x.2 y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ K.degree x.2 < 3)
  symm := ⟨by
    rintro ⟨b, u⟩ ⟨c, v⟩ (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨Ne.symm h1, h2.symm, h2 ▸ h3⟩⟩
  loopless := ⟨by
    rintro ⟨b, u⟩ (⟨_, h⟩ | ⟨h, _, _⟩)
    · exact K.loopless.irrefl u h
    · exact h rfl⟩

theorem dbl_adj (K : SimpleGraph V) (b c : Bool) (u v : V) :
    (dbl K).Adj (b, u) (c, v) ↔ (b = c ∧ K.Adj u v) ∨ (b ≠ c ∧ u = v ∧ K.degree u < 3) :=
  Iff.rfl

theorem neighborFinset_dbl (K : SimpleGraph V) (b : Bool) (u : V) :
    (dbl K).neighborFinset (b, u) =
      (K.neighborFinset u).map ⟨fun v => (b, v), fun _ _ h => (Prod.mk.inj h).2⟩ ∪
        (if K.degree u < 3 then {(!b, u)} else ∅) := by
  ext ⟨c, v⟩
  simp only [mem_neighborFinset, dbl_adj, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h1, rfl, h3⟩)
    · exact Or.inl ⟨v, by simpa using h, rfl⟩
    · right
      rw [if_pos h3]
      cases b <;> cases c <;> simp_all
  · rintro (⟨w, hw, h⟩ | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨rfl, by simpa using hw⟩
    · split_ifs at h with h3
      · rw [Finset.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨by cases b <;> simp, rfl, h3⟩
      · simp at h

theorem degree_dbl (K : SimpleGraph V) (b : Bool) (u : V) :
    (dbl K).degree (b, u) = K.degree u + if K.degree u < 3 then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_dbl, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, card_neighborFinset_eq_degree]
    split_ifs <;> simp
  · split_ifs
    · rw [Finset.disjoint_singleton_right, Finset.mem_map]
      rintro ⟨w, _, h⟩
      have h1 := congrArg Prod.fst h
      cases b <;> simp at h1
    · exact Finset.disjoint_empty_right _

end OMA.H_Erdos559_R3_H2

open SimpleGraph OMA.H_Erdos559_R3_H2 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H2 := by
  intro n G hG
  refine ⟨dbl (dbl (dbl G)), ?_, ?_⟩
  · rintro ⟨b1, b2, b3, u⟩
    have hu : G.degree u ≤ 3 := (G.degree_le_maxDegree u).trans hG
    rw [degree_dbl, degree_dbl, degree_dbl]
    generalize G.degree u = d at hu ⊢
    interval_cases d <;> simp
  · refine ⟨⟨⟨fun u => (false, false, false, u), fun h => ?_⟩, fun u v h => ?_⟩⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, h⟩⟩⟩
    · have h1 := congrArg (fun x => x.2.2.2) h
      exact h1

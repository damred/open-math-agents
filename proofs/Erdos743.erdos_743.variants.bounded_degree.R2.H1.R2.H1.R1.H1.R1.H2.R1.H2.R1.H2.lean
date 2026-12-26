import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @damred
-- Match each requested occurrence of a root to a distinct incident
-- edge. Applying the given inequality to the image of an index set
-- counts all occurrences of its roots, including repeated ones.
open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n ι _ R root h
  let T (j : ι) : Finset (Sym2 (Fin n)) :=
    univ.filter fun e => e ∈ R.edgeSet ∧ root j ∈ e
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion T).card := by
    intro s
    refine le_trans (card_le_card ?_) ((h (s.image root)).trans (card_le_card ?_))
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, mem_image_of_mem root hj⟩
    · intro e he
      obtain ⟨hedge, v, hv, hve⟩ := (mem_filter.mp he).2
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hedge, hve⟩⟩
  obtain ⟨f, hf, he⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have hi (j : ι) : f j ∈ R.edgeSet ∧ root j ∈ f j := (mem_filter.mp (he j)).2
  choose y hy using fun j => Sym2.mem_iff_exists.mp (hi j).2
  refine ⟨y, ?_, ?_⟩
  · intro j
    rw [← SimpleGraph.mem_edgeSet, ← hy j]
    exact (hi j).1
  · intro i j hij
    apply hf
    rw [hy i, hy j]
    exact hij

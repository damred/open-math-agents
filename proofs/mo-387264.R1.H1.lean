import OMAReductions.R_mo_387264_R1

open OMA.S_mo_387264 OMA.R_mo_387264_R1

private lemma reidx (N k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, N.choose (r - 1) = ∑ j ∈ Finset.range k, N.choose j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    simp

theorem OMA.solution : OMA.R_mo_387264_R1.H1 := by
  intro n k hnk
  by_cases hk : k = 0
  · subst hk
    refine ⟨{∅}, ⟨?_, ?_⟩, ?_⟩
    · intro A hA
      rw [Finset.mem_singleton] at hA
      simp [hA]
    · simp
    · simp [bound]
  · have hn : 0 < n := by omega
    let x : Fin n := ⟨0, hn⟩
    let G := (Finset.univ.erase x).powerset.filter (fun B => B.card < k)
    have hxG : ∀ B ∈ G, x ∉ B := by
      intro B hB hxB
      have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1) hxB
      simp at this
    refine ⟨G.image (insert x), ⟨?_, ?_⟩, ?_⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA
      have := (Finset.mem_filter.1 hB).2
      exact (Finset.card_insert_le _ _).trans (by omega)
    · intro A hA C hC _
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
      obtain ⟨D, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC)
      rw [Finset.not_disjoint_iff]
      exact ⟨x, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · rw [Finset.card_image_of_injOn]
      · simp only [bound, hk, if_false]
        rw [reidx, Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range k)]
        · apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          have : (G.filter fun B => B.card = j) = (Finset.univ.erase x).powersetCard j := by
            ext B
            simp only [G, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨h1, _⟩, h3⟩
              exact ⟨h1, h3⟩
            · rintro ⟨h1, h3⟩
              exact ⟨⟨h1, by omega⟩, h3⟩
          rw [this, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        · intro B hB
          rw [Finset.mem_coe] at hB
          rw [Finset.mem_coe, Finset.mem_range]
          exact (Finset.mem_filter.1 hB).2
      · intro B hB D hD h
        have hxB := hxG B (Finset.mem_coe.1 hB)
        have hxD := hxG D (Finset.mem_coe.1 hD)
        have h' : insert x B = insert x D := h
        rw [← Finset.erase_insert hxB, ← Finset.erase_insert hxD, h']

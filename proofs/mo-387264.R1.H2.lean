import OMAReductions.R_mo_387264_R1

open OMA.S_mo_387264 OMA.R_mo_387264_R1

theorem OMA.solution : OMA.R_mo_387264_R1.H2 := by
  intro n k hnk m ⟨F, ⟨hc, hp⟩, hm⟩
  subst hm
  by_cases h0 : ∅ ∈ F
  · have hsub : F ⊆ {∅} := by
      intro B hB
      rw [Finset.mem_singleton]
      by_contra hne
      exact hp (Finset.mem_coe.2 h0) (Finset.mem_coe.2 hB) (Ne.symm hne)
        (Finset.disjoint_empty_left B)
    calc F.card ≤ ({∅} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
      _ = 1 := rfl
      _ ≤ bound n k := by
        unfold bound
        split_ifs with hk
        · exact le_rfl
        · calc 1 = (n - 1).choose (1 - 1) := by simp
            _ ≤ _ := Finset.single_le_sum (f := fun r => (n - 1).choose (r - 1))
                (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  · have hI : (F : Set (Finset (Fin n))).Intersecting := by
      intro a ha b hb
      by_cases hab : a = b
      · subst hab
        rw [disjoint_self]
        intro h
        have h' : a = ∅ := h
        exact h0 (h' ▸ Finset.mem_coe.1 ha)
      · exact hp ha hb hab
    unfold bound
    split_ifs with hk
    · subst hk
      have : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        have hA0 : A = ∅ := Finset.card_eq_zero.1 (by have := hc A hA; omega)
        exact h0 (hA0 ▸ hA)
      simp [this]
    · rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc 1 k)]
      · apply Finset.sum_le_sum
        intro r hr
        apply Finset.erdos_ko_rado
        · exact Set.Intersecting.mono (fun x hx => by
            rw [Finset.coe_filter] at hx; exact Finset.mem_coe.2 hx.1) hI
        · intro A hA
          rw [Finset.coe_filter] at hA
          exact hA.2
        · rw [Finset.mem_Icc] at hr; omega
      · intro A hA
        rw [Finset.mem_coe] at hA
        rw [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨?_, hc A hA⟩
        rw [Nat.one_le_iff_ne_zero]
        intro h
        exact h0 (Finset.card_eq_zero.1 h ▸ hA)

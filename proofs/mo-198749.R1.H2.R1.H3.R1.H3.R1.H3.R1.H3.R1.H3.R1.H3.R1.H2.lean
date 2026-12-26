import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @damred

namespace OrbitTables

private theorem tabulate (n : Nat) (f : Nat → Nat) :
    ∃ t : List Nat, t.length = n ∧ ∀ i < n, t.getD i 0 = f i := by
  induction n generalizing f with
  | zero => exact ⟨[], rfl, fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ n ih =>
    obtain ⟨t, ht, h⟩ := ih (fun i => f (i + 1))
    refine ⟨f 0 :: t, congrArg Nat.succ ht, ?_⟩
    intro i hi
    cases i with
    | zero => exact List.getD_cons_zero
    | succ i =>
      rw [List.getD_cons_succ]
      exact h i (Nat.lt_of_succ_lt_succ hi)

private theorem shortest (F : List Bool → Nat) (i : Nat)
    (h : ∃ w, F w = i) :
    ∃ w, F w = i ∧ ∀ u, F u = i → w.length ≤ u.length := by
  have aux (k : Nat) : (∃ w, F w = i ∧ w.length ≤ k) →
      ∃ w, F w = i ∧ ∀ u, F u = i → w.length ≤ u.length := by
    induction k with
    | zero =>
      intro e
      obtain ⟨w, hw, hlen⟩ := e
      exact ⟨w, hw, fun u _ => Nat.le_trans hlen (Nat.zero_le _)⟩
    | succ k ih =>
      intro e
      by_cases prev : ∃ w, F w = i ∧ w.length ≤ k
      · exact ih prev
      obtain ⟨w, hw, hlen⟩ := e
      refine ⟨w, hw, fun u hu => Nat.le_trans hlen ?_⟩
      exact Nat.lt_of_not_ge (fun hle => prev ⟨u, hu, hle⟩)
  obtain ⟨w, hw⟩ := h
  exact aux w.length ⟨w, hw, Nat.le_refl _⟩

end OrbitTables

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n ta tc hn ha hc hr
  let F : List Bool → Nat := fun w =>
    w.foldr (fun bit acc => if bit then tc acc else ta acc) 0
  have inside (w : List Bool) : F w < n := by
    induction w with
    | nil => exact hn
    | cons b w ih =>
      cases b
      · exact ha _ ih
      · exact hc _ ih
  have existsWord (i : Nat) :
      ∃ w : List Bool, i < n → F w = i ∧ ∀ u, F u = i → w.length ≤ u.length := by
    by_cases hi : i < n
    · obtain ⟨w, hw⟩ := OrbitTables.shortest F i (hr i hi)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h => False.elim (hi h)⟩
  let path := fun i => Classical.choose (existsWord i)
  have spec (i : Nat) (hi : i < n) :
      F (path i) = i ∧ ∀ u, F u = i → (path i).length ≤ u.length :=
    Classical.choose_spec (existsWord i) hi
  obtain ⟨ds, hds, dist⟩ := OrbitTables.tabulate n (fun i => (path i).length)
  obtain ⟨ps, hps, pred⟩ := OrbitTables.tabulate n (fun i => F (path i).tail)
  refine ⟨ds, ps, hds, hps, ?_, ?_⟩
  · exact (dist 0 hn).trans (Nat.eq_zero_of_le_zero ((spec 0 hn).2 [] rfl))
  · intro i hi hne
    have reach := (spec i hi).1
    change ps.getD i 0 < n ∧ ds.getD (ps.getD i 0) 0 < ds.getD i 0 ∧
      (ta (ps.getD i 0) = i ∨ tc (ps.getD i 0) = i)
    rw [pred i hi, dist i hi]
    cases hw : path i with
    | nil =>
      rw [hw] at reach
      exact False.elim (hne reach.symm)
    | cons b w =>
      rw [hw] at reach
      change F w < n ∧ ds.getD (F w) 0 < w.length + 1 ∧ (ta (F w) = i ∨ tc (F w) = i)
      refine ⟨inside w, ?_, ?_⟩
      · rw [dist _ (inside w)]
        exact Nat.lt_succ_of_le ((spec _ (inside w)).2 w rfl)
      · cases b
        · exact Or.inl reach
        · exact Or.inr reach

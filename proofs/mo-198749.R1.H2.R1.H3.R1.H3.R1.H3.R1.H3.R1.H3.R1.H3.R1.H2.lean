import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @remuonageru
-- Credit: @damred
-- Source: https://mathoverflow.net/questions/198749
-- The predecessor of a nonzero vertex is reached by the tail of a shortest word.
theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro n ta tc hn ha hc hr
  let run : List Bool → ℕ :=
    fun w => w.foldr (fun bit acc => if bit then tc acc else ta acc) 0
  have closed (w : List Bool) : run w < n := by
    induction w with
    | nil => exact hn
    | cons b w ih =>
      cases b
      · exact ha _ ih
      · exact hc _ ih
  have lengths (i : ℕ) (hi : i < n) :
      ∃ d : ℕ, ∃ w : List Bool, run w = i ∧ w.length = d := by
    obtain ⟨w, hw⟩ := hr i hi
    exact ⟨w.length, w, hw, rfl⟩
  let D := fun i : ℕ => if hi : i < n then Nat.find (lengths i hi) else 0
  have shortest (i : ℕ) (hi : i < n) :
      ∃ w : List Bool, run w = i ∧ w.length = D i := by
    simp only [D, dif_pos hi]
    exact Nat.find_spec (lengths i hi)
  have minimal (i : ℕ) (hi : i < n) (w : List Bool) (hw : run w = i) :
      D i ≤ w.length := by
    simp only [D, dif_pos hi]
    exact Nat.find_min' (lengths i hi) ⟨w, hw, rfl⟩
  have parent (i : ℕ) : ∃ p : ℕ, i < n → i ≠ 0 →
      p < n ∧ D p < D i ∧ (ta p = i ∨ tc p = i) := by
    by_cases h : i < n ∧ i ≠ 0
    · obtain ⟨w, hw, hl⟩ := shortest i h.1
      cases w with
      | nil => exact (h.2 hw.symm).elim
      | cons b w =>
        refine ⟨run w, fun _ _ => ⟨closed w, ?_, ?_⟩⟩
        · apply lt_of_le_of_lt (minimal _ (closed w) w rfl)
          rw [← hl]
          simp
        · cases b
          · exact Or.inl hw
          · exact Or.inr hw
    · exact ⟨0, fun hi hne => (h ⟨hi, hne⟩).elim⟩
  choose par hp using parent
  have get (f : ℕ → ℕ) (i : ℕ) (hi : i < n) :
      ((List.range n).map f).getD i 0 = f i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    simp
  refine ⟨(List.range n).map D, (List.range n).map par, by simp, by simp, ?_, ?_⟩
  · rw [get D 0 hn]
    exact Nat.eq_zero_of_le_zero (minimal 0 hn [] rfl)
  · intro i hi hne
    have H := hp i hi hne
    dsimp only
    rw [get par i hi, get D _ H.1, get D i hi]
    exact H

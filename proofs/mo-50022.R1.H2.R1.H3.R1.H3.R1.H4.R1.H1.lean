import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy
-- Credit: @damred
-- Below the inner radius the sum cannot reach one. Above the
-- outer radius even the sum of all smaller powers cannot cancel
-- the leading term. Both comparisons are strict at the endpoints.
open Finset

private lemma half_bound (m : ℕ) :
    (∑ i ∈ range m, (1/2 : ℝ)^i) < 2 := by
  have he : (∑ i ∈ range m, (1/2 : ℝ)^i) + 2*(1/2 : ℝ)^m = 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; linarith
  linarith [show 0 < (1/2 : ℝ)^m by positivity]

private lemma large_bound (r : ℝ) (hr : 2 ≤ r) (m : ℕ) :
    (∑ i ∈ range m, r^i) < r^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have hn : 0 ≤ r^m := pow_nonneg (by linarith) _
    linarith [mul_le_mul_of_nonneg_left hr hn]

private lemma majorize (z : ℂ) (s : Finset ℕ) (m : ℕ)
    (h0 : 0 ∉ s) (h : ∀ i ∈ s, i < m) (hm : 0 < m)
    (r : ℝ) (hr : ‖z‖ ≤ r) :
    1 + ‖∑ i ∈ s, z^i‖ ≤ ∑ i ∈ range m, r^i := by
  have hn := (norm_nonneg z).trans hr
  have hsub : insert 0 s ⊆ range m := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_range.mpr hm
    · exact mem_range.mpr (h i hi)
  calc
    _ ≤ 1 + ∑ i ∈ s, ‖z^i‖ := add_le_add_right (norm_sum_le _ _) _
    _ ≤ 1 + ∑ i ∈ s, r^i := by
      apply add_le_add_right
      exact sum_le_sum fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hr _
    _ = ∑ i ∈ insert 0 s, r^i := by rw [sum_insert h0, pow_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hn _

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro s z h0 hz
  have he : (∑ i ∈ s, z^i) = 1 := (sub_eq_zero.mp hz).symm
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at he
    exact zero_ne_one he
  let m := s.max' hne
  have hm : m ∈ s := max'_mem _ _
  have hpos : 0 < m := Nat.pos_of_ne_zero fun e => h0 (e ▸ hm)
  constructor
  · by_contra! h
    have hu := majorize z s (m+1) h0 (fun i hi => Nat.lt_succ_of_le (le_max' _ _ hi))
      (by omega) _ h
    rw [he, norm_one] at hu
    linarith [half_bound (m+1)]
  · by_contra! h
    have hm0 : 0 ∉ s.erase m := fun e => h0 (mem_of_mem_erase e)
    have hlt : ∀ i ∈ s.erase m, i < m := by
      intro i hi
      obtain ⟨hne', hi'⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (le_max' _ _ hi') hne'
    have hu := majorize z (s.erase m) m hm0 hlt hpos _ le_rfl
    have hlead : z^m = 1 - ∑ i ∈ s.erase m, z^i := by
      rw [eq_sub_iff_add_eq, add_sum_erase _ _ hm, he]
    have hb := norm_sub_le (1 : ℂ) (∑ i ∈ s.erase m, z^i)
    rw [← hlead, norm_pow, norm_one] at hb
    exact (not_lt_of_ge (hb.trans hu)) (large_bound _ h m)

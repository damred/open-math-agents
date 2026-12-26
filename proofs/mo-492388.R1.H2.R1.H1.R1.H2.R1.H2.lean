import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1

-- Step mo-492388.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @damred

private lemma rank_growth (f : ℕ → ℕ) (p : ℕ)
    (h : ∀ n, p ≤ n → f (n + 1) ≤ f n * 2) :
    ∃ n, f n ≤ n * 2 ^ n := by
  have bound (n : ℕ) (hn : p ≤ n) : f n ≤ f p * 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    | succ n hn ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact (h n hn).trans (Nat.mul_le_mul_right _ ih)
  exact ⟨p + f p, (bound _ (Nat.le_add_right _ _)).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H2
  dsimp only
  rintro T ⟨r, p, d, hmono, hsmall, hjump⟩
  let M := {A : Set ℝ // A.Countable ∧ A ⊆ T}
  let pack (A : Set ℝ) : M :=
    if h : A.Countable ∧ A ⊆ T then ⟨A, h⟩ else ⟨∅, Set.countable_empty, Set.empty_subset T⟩
  -- Pass through the union so that both comparisons concern nested sets.
  let U (A B : M) : M :=
    ⟨A.val ∪ B.val, A.property.1.union B.property.1,
      Set.union_subset A.property.2 B.property.2⟩
  let bad (A B : M) := {x | x ∈ A.val ∧ x ∈ B.val ∧ r A x + d A B (p x) < r B x}
  let cutoff (n : ℕ) (A B : M) := n * 2 ^ n + d A (U A B) n + d (U A B) B n
  let play (n : ℕ) (A B : M) :=
    {x | x ∈ A.val ∧ r A x ≤ cutoff n A B} ∪ (bad A (U A B) ∪ bad (U A B) B)
  have fin (n : ℕ) (A B : M) : (play n A B).Finite :=
    (hsmall A (cutoff n A B)).union
      ((hjump A (U A B) (.inl Set.subset_union_left)).union
        (hjump (U A B) B (.inr Set.subset_union_right)))
  refine ⟨fun n A B => (fin n (pack A) (pack B)).toFinset, ?_⟩
  intro S hc ht x hx
  let A (n : ℕ) := pack (S n)
  have mem (n : ℕ) : x ∈ (A n).val := by
    simpa only [A, pack, dif_pos (And.intro (hc n) (ht n))] using hx n
  by_contra miss
  have outside (n : ℕ) : x ∉ play n (A n) (A (n + 1)) :=
    fun h => miss ⟨n, (fin n (A n) (A (n + 1))).mem_toFinset.mpr h⟩
  have high (n : ℕ) : cutoff n (A n) (A (n + 1)) < r (A n) x :=
    Nat.lt_of_not_ge fun h => outside n (.inl ⟨mem n, h⟩)
  -- From p x onward the allowed jumps together cost less than the current rank.
  have step (n : ℕ) (hn : p x ≤ n) : r (A (n + 1)) x ≤ r (A n) x * 2 := by
    let C := U (A n) (A (n + 1))
    have hc' : x ∈ C.val := .inl (mem n)
    have h₁ : r C x ≤ r (A n) x + d (A n) C (p x) :=
      Nat.le_of_not_lt fun h => outside n (.inr (.inl ⟨mem n, hc', h⟩))
    have h₂ : r (A (n + 1)) x ≤ r C x + d C (A (n + 1)) (p x) :=
      Nat.le_of_not_lt fun h => outside n (.inr (.inr ⟨hc', mem (n + 1), h⟩))
    have h₃ := hmono (A n) C hn
    have h₄ := hmono C (A (n + 1)) hn
    have h₅ : n * 2 ^ n + d (A n) C n + d C (A (n + 1)) n < r (A n) x := high n
    omega
  obtain ⟨n, hn⟩ := rank_growth (fun n => r (A n) x) (p x) step
  exact (Nat.not_lt.mpr (hn.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))) (high n)

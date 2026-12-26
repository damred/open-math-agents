import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1

-- Step mo-492388.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @bigdegenenergy
-- Credit: @damred

namespace Lift492388

-- Each vertex has a last occurrence. Leave it there to avoid revisiting it.
private lemma loopless {α : Type} (a : ℕ → α) (r : α → ℕ) (h : ∀ i, i < r (a i)) :
    ∃ g : ℕ → ℕ, (∀ i, i ≤ g i) ∧ Function.Injective (a ∘ g) ∧
      ∀ i, a (g i + 1) = a (g (i + 1)) := by
  classical
  let last (x : α) := Nat.findGreatest (fun j => a j = x) (r x)
  have spec (i : ℕ) : a (last (a i)) = a i :=
    Nat.findGreatest_spec (P := fun j => a j = a i) (h i).le rfl
  have large (i : ℕ) : i ≤ last (a i) :=
    Nat.le_findGreatest (P := fun j => a j = a i) (h i).le rfl
  let g : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (last (a 0))
    (fun _ j => last (a (j + 1)))
  have inc : StrictMono g := strictMono_nat_of_lt_succ fun i => large (g i + 1)
  have fixed (i : ℕ) : last (a (g i)) = g i := by
    cases i with
    | zero => exact congrArg last (spec 0)
    | succ i => exact congrArg last (spec (g i + 1))
  refine ⟨g, inc.id_le, ?_, fun i => (spec (g i + 1)).symm⟩
  intro i j hij
  exact inc.injective ((fixed i).symm.trans ((congrArg last hij).trans (fixed j)))

private abbrev Move (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}

variable {T : Set ℝ}

private def almost (A B : Move T) := (A.val \ B.val).Finite

private lemma chain {A B C : Move T} (h : almost A B) (k : almost B C) : almost A C := by
  apply (Set.Finite.union h k).subset
  rintro x ⟨ha, hc⟩
  by_cases hb : x ∈ B.val
  · exact .inr ⟨hb, hc⟩
  · exact .inl ⟨ha, hb⟩

private lemma includes {A B : Move T} (h : A.val ⊆ B.val) : almost A B := by
  apply Set.finite_empty.subset
  rintro x ⟨ha, hb⟩
  exact (hb (h ha)).elim

private def modFinite (T : Set ℝ) : Setoid (Move T) where
  r A B := almost A B ∧ almost B A
  iseqv := ⟨fun _ => ⟨includes (fun _ h => h), includes (fun _ h => h)⟩,
    fun h => ⟨h.2, h.1⟩, fun h k => ⟨chain h.1 k.1, chain k.2 h.2⟩⟩

-- Compare successive sets through their union, choosing one representative
-- per finite-difference class and covering lost points in each response.
private lemma liftMoves (F : ℕ → Move T → Move T → Finset ℝ)
    (win : ∀ A : ℕ → Move T,
      (∀ i j, almost (A i) (A j) → almost (A j) (A i) → A i = A j) →
      (∀ n, almost (A n) (A (n + 1)) ∨ almost (A (n + 1)) (A n)) →
      ∀ x, (∀ n, x ∈ (A n).val) → ∃ n, x ∈ F n (A n) (A (n + 1))) :
    ∃ G : ℕ → Set ℝ → Set ℝ → Finset ℝ,
      ∀ S : ℕ → Set ℝ, (∀ n, (S n).Countable) → (∀ n, S n ⊆ T) →
        ∀ x, (∀ n, x ∈ S n) → ∃ n, x ∈ G n (S n) (S (n + 1)) := by
  classical
  let pack (A : Set ℝ) : Move T :=
    if h : A.Countable ∧ A ⊆ T then ⟨A, h⟩ else ⟨∅, Set.countable_empty, Set.empty_subset T⟩
  let U (A B : Move T) : Move T :=
    ⟨A.val ∪ B.val, A.property.1.union B.property.1,
      Set.union_subset A.property.2 B.property.2⟩
  let rep (A : Move T) := (Quotient.mk (modFinite T) A).out
  have close (A : Move T) : almost (rep A) A ∧ almost A (rep A) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (modFinite T) A))
  have same {A B : Move T} (h : almost (rep A) (rep B)) (k : almost (rep B) (rep A)) :
      rep A = rep B := by
    have e : Quotient.mk (modFinite T) A = Quotient.mk (modFinite T) B :=
      Quotient.sound ⟨chain (close A).2 (chain h (close B).1),
        chain (close B).2 (chain k (close A).1)⟩
    exact congrArg Quotient.out e
  have sub {A B : Move T} (h : A.val ⊆ B.val) : almost (rep A) (rep B) :=
    chain (close A).1 (chain (includes h) (close B).2)
  let play (i : ℕ) (A B : Move T) :=
    (Set.Finite.toFinset (close A).2) ∪ F i (rep A) (rep B)
  refine ⟨fun n X Y =>
    play (2*n) (pack X) (U (pack X) (pack Y)) ∪
    play (2*n+1) (U (pack X) (pack Y)) (pack Y), ?_⟩
  intro S hc ht x hx
  let A (n : ℕ) := pack (S n)
  have mem (n : ℕ) : x ∈ (A n).val := by
    simpa only [A, pack, dif_pos (And.intro (hc n) (ht n))] using hx n
  let B (i : ℕ) := if i % 2 = 0 then A (i / 2) else U (A (i / 2)) (A (i / 2 + 1))
  have even (n : ℕ) : B (2*n) = A n := by
    simp only [B, if_pos (show 2*n % 2 = 0 by omega), show 2*n / 2 = n by omega]
  have odd (n : ℕ) : B (2*n+1) = U (A n) (A (n+1)) := by
    simp only [B, if_neg (show (2*n+1) % 2 ≠ 0 by omega), show (2*n+1) / 2 = n by omega]
  have cases' (i : ℕ) : ∃ n : ℕ, i = 2*n ∨ i = 2*n+1 := ⟨i / 2, by omega⟩
  have cmp (i : ℕ) : almost (rep (B i)) (rep (B (i+1))) ∨
      almost (rep (B (i+1))) (rep (B i)) := by
    obtain ⟨n, rfl | rfl⟩ := cases' i
    · rw [even, odd]
      exact .inl (sub Set.subset_union_left)
    · rw [odd, show 2*n+1+1 = 2*(n+1) by omega, even]
      exact .inr (sub Set.subset_union_right)
  by_contra miss
  have out (i : ℕ) : x ∉ play i (B i) (B (i+1)) := by
    obtain ⟨n, rfl | rfl⟩ := cases' i
    · rw [even, odd]
      exact fun h => miss ⟨n, Finset.mem_union.mpr (.inl h)⟩
    · rw [odd, show 2*n+1+1 = 2*(n+1) by omega, even]
      exact fun h => miss ⟨n, Finset.mem_union.mpr (.inr h)⟩
  have kept (i : ℕ) : x ∈ (rep (B i)).val := by
    have hb : x ∈ (B i).val := by
      obtain ⟨n, rfl | rfl⟩ := cases' i
      · rw [even]; exact mem n
      · rw [odd]; exact .inl (mem n)
    by_contra h
    exact out i (Finset.mem_union.mpr (.inl
      ((Set.Finite.mem_toFinset (close (B i)).2).mpr ⟨hb, h⟩)))
  obtain ⟨i, hi⟩ := win (fun i => rep (B i)) (fun _ _ => same) cmp x kept
  exact out i (Finset.mem_union.mpr (.inr hi))

-- A finite selection of codes pulls back to a finite selection of points.
private noncomputable def pull {A : Set ℝ} {β : Type} (f : A → β)
    (hf : Function.Injective f) (s : Finset β) : Finset ℝ :=
  ((s.finite_toSet.preimage hf.injOn).image Subtype.val).toFinset

private lemma mem_pull {A : Set ℝ} {β : Type} {f : A → β}
    {hf : Function.Injective f} {s : Finset β} {x : ℝ} (hx : x ∈ A)
    (h : f ⟨x, hx⟩ ∈ s) : x ∈ pull f hf s :=
  Set.Finite.mem_toFinset _ |>.mpr ⟨⟨x, hx⟩, h, rfl⟩

private noncomputable def small (S : Set ℝ) : Finset ℝ := by
  classical
  exact if h : S.Finite then h.toFinset else ∅

private lemma mem_small {S : Set ℝ} (h : S.Finite) {x : ℝ} (hx : x ∈ S) :
    x ∈ small S := by
  rw [small, dif_pos h]
  exact h.mem_toFinset.mpr hx

end Lift492388

open Lift492388 in
theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H1
  dsimp only
  rintro T U c ⟨G, hG⟩ ⟨F, hF⟩
  let e (A : Move T) := (Set.countable_iff_exists_injective.mp A.property.1).choose
  have he (A : Move T) : Function.Injective (e A) :=
    (Set.countable_iff_exists_injective.mp A.property.1).choose_spec
  let code (A : Move T) (z : A.val) : ℝ := (c A z).val
  have hi (A : Move T) : Function.Injective (code A) :=
    Subtype.val_injective.comp (c A).injective
  let image (A : Move T) := Set.range (code A)
  have hc (A : Move T) : (image A).Countable := by
    let : Countable A.val := Set.countable_coe_iff.mpr A.property.1
    exact Set.countable_range (code A)
  have hu (A : Move T) : image A ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact (c A z).property
  -- A surviving edge can occur earlier in the shortened play or in a tail.
  -- Include the two strategies at every round up to the present one.
  let piece (k : ℕ) (A B : Move T) :=
    F k A B ∪ pull (code A) (hi A) (G k (image A) (image B))
  let play (n : ℕ) (A B : Move T) :=
    (small (A.val ∩ B.val) ∪ pull (e A) (he A) (Finset.range (n+1))) ∪
      (Finset.range (n+1)).biUnion (fun k => piece k A B)
  apply liftMoves play
  intro A same cmp x hx
  by_contra miss
  have out (i : ℕ) : x ∉ play i (A i) (A (i+1)) := fun h => miss ⟨i, h⟩
  have high (i : ℕ) : i < e (A i) ⟨x, hx i⟩ := by
    apply Nat.lt_of_not_ge
    intro h
    exact out i (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inr (mem_pull (hx i) (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))))))
  have inf (i : ℕ) : ((A i).val ∩ (A (i+1)).val).Infinite := by
    intro h
    exact out i (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inl (mem_small h ⟨hx i, hx (i+1)⟩)))))
  let r (D : Move T) := if h : x ∈ D.val then e D ⟨x, h⟩ else 0
  have hr (i : ℕ) : i < r (A i) := by
    simpa only [r, dif_pos (hx i)] using high i
  obtain ⟨g, hge, hinj, link⟩ := loopless A r hr
  let B (i : ℕ) := A (g i)
  have mem (i : ℕ) : x ∈ (B i).val := hx (g i)
  have avoid (i k : ℕ) (hk : k ≤ i) : x ∉ piece k (B i) (B (i+1)) := by
    change x ∉ piece k (A (g i)) (A (g (i+1)))
    rw [← link]
    exact fun h => out (g i) (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans (hge i))), h⟩)))
  by_cases stable : ∃ k y, ∀ n ≥ k, c (B n) ⟨x, mem n⟩ = y
  · obtain ⟨k, y, hy⟩ := stable
    have common (i : ℕ) : y.val ∈ image (B (k+i)) :=
      ⟨⟨x, mem (k+i)⟩, congrArg Subtype.val (hy _ (Nat.le_add_right k i))⟩
    obtain ⟨i, hi'⟩ := hG (fun i => image (B (k+i))) (fun _ => hc _) (fun _ => hu _)
      y.val common
    have hit : code (B (k+i)) ⟨x, mem (k+i)⟩ ∈
        G i (image (B (k+i))) (image (B (k+i+1))) := by
      rw [show code (B (k+i)) ⟨x, mem (k+i)⟩ = y.val from
        congrArg Subtype.val (hy _ (Nat.le_add_right k i))]
      exact hi'
    exact avoid (k+i) i (Nat.le_add_left _ _) (Finset.mem_union.mpr
      (.inr (mem_pull (mem (k+i)) hit)))
  · have distinct (i j : ℕ) (hne : i ≠ j) :
        ¬ (almost (B i) (B j) ∧ almost (B j) (B i)) :=
      fun h => hne (hinj (same _ _ h.1 h.2))
    have comp (i : ℕ) : almost (B i) (B (i+1)) ∨ almost (B (i+1)) (B i) := by
      dsimp only [B]
      rw [← link]
      exact cmp _
    have infinite (i : ℕ) : ((B i).val ∩ (B (i+1)).val).Infinite := by
      dsimp only [B]
      rw [← link]
      exact inf _
    obtain ⟨i, he'⟩ := hF B distinct comp infinite x mem
      (fun i => (hge i).trans_lt (high (g i))) stable
    exact avoid i i le_rfl (Finset.mem_union.mpr (.inl he'))

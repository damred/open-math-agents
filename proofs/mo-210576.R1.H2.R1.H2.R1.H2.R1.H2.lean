import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1

-- Step mo-210576.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction mo-210576.R1.H2.R1.H2.R1.H2.R1
-- Credit: @damred
-- Reverse darts and swap the two darts leaving a vertex. The composite runs
-- around each cycle. Its orbits occur in distinct pairs, one for each direction.

namespace OMA.DartOrientation

open Function

def forward {D : Type} (p : D → D) (x y : D) : Prop := ∃ k : ℕ, p^[k] x = y

lemma shift {D : Type} [Finite D] (p : D → D) (hp : Injective p) (x : D) :
    forward p (p x) = forward p x := by
  let S := {y : D // forward p x y}
  have closed (y : S) : forward p x (p y.val) := by
    obtain ⟨k, hk⟩ := y.property
    exact ⟨k+1, by rw [iterate_succ_apply', hk]⟩
  let f : S → S := fun y => ⟨p y.val, closed y⟩
  have hf : Injective f := by
    intro a b hab
    exact Subtype.ext (hp (congrArg Subtype.val hab))
  funext y
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k+1, hk⟩
  · intro hy
    obtain ⟨z, hz⟩ := Finite.surjective_of_injective hf ⟨y, hy⟩
    have hzy : p z.val = y := congrArg Subtype.val hz
    obtain ⟨k, hk⟩ := z.property
    refine ⟨k, ?_⟩
    rw [← iterate_succ_apply, iterate_succ_apply', hk, hzy]

lemma separate {D : Type} (s t : D → D) (hs : Involutive s) (ht : Involutive t)
    (fs : ∀ x, s x ≠ x) (ft : ∀ x, t x ≠ x) :
    ∀ k : ℕ, ∀ x : D, (t ∘ s)^[k] x ≠ s x
  | 0, x => fun h => fs x h.symm
  | 1, x => ft (s x)
  | k+2, x => by
    intro h
    rw [iterate_succ_apply, iterate_succ_apply'] at h
    have h' := congrArg t h
    simp only [comp_apply, ht _] at h'
    have h'' := congrArg s h'
    rw [hs _] at h''
    exact separate s t hs ht fs ft k ((t ∘ s) x) h''

lemma prefer {A : Type} : ∃ P : A → A → Prop, ∀ a b, a ≠ b → (P b a ↔ ¬ P a b) := by
  classical
  let select (S : Set A) (h : S.Nonempty) := Classical.choose h
  let pick (a b : A) := select {a, b} ⟨a, Set.mem_insert _ _⟩
  refine ⟨fun a b => pick a b = a, ?_⟩
  intro a b hab
  have swap : pick b a = pick a b := by
    unfold pick
    congr 1
    exact Set.pair_comm b a
  change pick b a = b ↔ ¬ pick a b = a
  rw [swap]
  have h : pick a b ∈ ({a, b} : Set A) := Classical.choose_spec
    (show ({a, b} : Set A).Nonempty from ⟨a, Set.mem_insert _ _⟩)
  rcases h with ha | hb
  · exact ⟨fun he => False.elim (hab (ha.symm.trans he)), fun hn => False.elim (hn ha)⟩
  · have eq : pick a b = b := hb
    exact ⟨fun _ h => hab (h.symm.trans eq), fun _ => eq⟩

lemma alternate {D : Type} [Finite D] (s t : D → D) (hs : Involutive s) (ht : Involutive t)
    (fs : ∀ x, s x ≠ x) (ft : ∀ x, t x ≠ x) :
    ∃ A : D → Prop, ∀ x, (A (s x) ↔ ¬ A x) ∧ (A (t x) ↔ ¬ A x) := by
  let p := t ∘ s
  have sh := shift p (ht.injective.comp hs.injective)
  obtain ⟨P, hp⟩ := prefer (A := D → Prop)
  refine ⟨fun x => P (forward p x) (forward p (s x)), ?_⟩
  intro x
  have ne : forward p x ≠ forward p (s x) := by
    intro he
    have h : forward p x (s x) := by rw [he]; exact ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := h
    exact separate s t hs ht fs ft k x hk
  have htx : forward p (t x) = forward p (s x) := by
    have h := sh (s x)
    rwa [show p (s x) = t x from congrArg t (hs x)] at h
  have hst : forward p (s (t x)) = forward p x := by
    have h := sh (s (t x))
    rw [show p (s (t x)) = x from (congrArg t (hs (t x))).trans (ht x)] at h
    exact h.symm
  dsimp only
  constructor
  · rw [hs]; exact hp _ _ ne
  · rw [htx, hst]; exact hp _ _ ne

lemma orient {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V)
    (two : ∀ v, (N v).card = 2) (sym : ∀ u v, v ∈ N u → u ∈ N v)
    (free : ∀ u v, v ∈ N u → u ≠ v) :
    ∃ n : Equiv.Perm V, ∀ v, n v ∈ N v ∧ n (n v) ≠ v := by
  classical
  let D := {e : V × V // e.2 ∈ N e.1}
  let s : D → D := fun d => ⟨(d.val.2, d.val.1), sym _ _ d.property⟩
  have hs : Involutive s := fun d => rfl
  have fs (d : D) : s d ≠ d := by
    intro he
    exact free _ _ d.property (congrArg (fun e : D => e.val.2) he)
  have ex (d : D) : ∃! w, w ∈ (N d.val.1).erase d.val.2 := by
    apply Finset.card_eq_one_iff_existsUnique.mp
    rw [Finset.card_erase_of_mem d.property, two]
  let w (d : D) := Classical.choose (ex d)
  have hw (d : D) : w d ∈ (N d.val.1).erase d.val.2 := (Classical.choose_spec (ex d)).1
  let t : D → D := fun d => ⟨(d.val.1, w d), (Finset.mem_erase.mp (hw d)).2⟩
  have ft (d : D) : t d ≠ d := by
    intro he
    exact (Finset.mem_erase.mp (hw d)).1 (congrArg (fun e : D => e.val.2) he)
  have mate (d e : D) (same : d.val.1 = e.val.1) (diff : e ≠ d) : e = t d := by
    have ne : e.val.2 ≠ d.val.2 := fun h => diff (Subtype.ext (Prod.ext same.symm h))
    have mem : e.val.2 ∈ N d.val.1 := same.symm ▸ e.property
    exact Subtype.ext (Prod.ext same.symm
      ((Classical.choose_spec (ex d)).2 _ (Finset.mem_erase.mpr ⟨ne, mem⟩)))
  have ht : Involutive t := fun d => (mate (t d) d rfl (ft d).symm).symm
  obtain ⟨A, alt⟩ := alternate s t hs ht fs ft
  have out (v : V) : ∃ d : D, d.val.1 = v ∧ A d := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (N v).card by rw [two]; decide)
    let e : D := ⟨(v, u), hu⟩
    by_cases h : A e
    · exact ⟨e, rfl, h⟩
    · exact ⟨t e, rfl, (alt e).2.mpr h⟩
  let d (v : V) := Classical.choose (out v)
  have src (v) : (d v).val.1 = v := (Classical.choose_spec (out v)).1
  have good (v) : A (d v) := (Classical.choose_spec (out v)).2
  have bad (v) : ¬ A (s (d v)) := fun h => (alt (d v)).1.mp h (good v)
  let n (v : V) := (d v).val.2
  have inj : Injective n := by
    intro x y he
    have eq : s (d y) = s (d x) := by
      by_contra hne
      have h := mate (s (d x)) (s (d y)) he hne
      exact bad y (h.symm ▸ (alt (s (d x))).2.mpr (bad x))
    exact (src x).symm.trans ((congrArg (fun e : D => e.val.1)
      (hs.injective eq.symm)).trans (src y))
  refine ⟨Equiv.ofBijective n (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro v
  change n v ∈ N v ∧ n (n v) ≠ v
  constructor
  · have h : n v ∈ N (d v).val.1 := (d v).property
    rwa [src v] at h
  · intro back
    have eq : d (n v) = s (d v) :=
      Subtype.ext (Prod.ext (src (n v)) (back.trans (src v).symm))
    exact bad v (eq ▸ good (n v))

end OMA.DartOrientation

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G _ cubic m hm adj
  let N (v : V) := (G.neighborFinset v).erase (m v)
  have mem (u v) : v ∈ N u ↔ G.Adj u v ∧ v ≠ m u := by
    unfold N
    rw [Finset.mem_erase, G.mem_neighborFinset, and_comm]
  have two (v) : (N v).card = 2 := by
    have h := (G.mem_neighborFinset v (m v)).mpr (adj v)
    unfold N
    rw [Finset.card_erase_of_mem h, G.card_neighborFinset_eq_degree, cubic.degree_eq]
  have sym (u v) (h : v ∈ N u) : u ∈ N v := by
    obtain ⟨huv, hn⟩ := (mem u v).mp h
    exact (mem v u).mpr ⟨huv.symm, fun he => hn (by rw [he, hm v])⟩
  obtain ⟨n, hn⟩ := OMA.DartOrientation.orient N two sym
    (fun u v h => ((mem u v).mp h).1.ne)
  refine ⟨n, fun v => ?_⟩
  obtain ⟨he, hne⟩ := (mem v (n v)).mp (hn v).1
  exact ⟨he, hne, (hn v).2⟩

import OMAReductions.R_mo_506971_R1_H2_R1

-- Step mo-506971.R1.H2.R1.H3
-- Credit: @damred
-- The second-order Peano axioms characterize the successor graph up to a bijection.

open OMA.S_mo_506971

namespace OMA.SuccessorGraph

def both {n : ℕ} {a : List ℕ} (p q : Formula [] n a) : Formula [] n a :=
  .implies (.implies p (.implies q .falsum)) .falsum

def somePoint {n : ℕ} {a : List ℕ} (p : Formula [] (n + 1) a) : Formula [] n a :=
  .implies (.allIndividuals (.implies p .falsum)) .falsum

def edge {n : ℕ} (i j : Fin n) : Formula [] n [2] :=
  .boundRelation 0 ![i, j]

def edgeUnderSet {n : ℕ} (i j : Fin n) : Formula [] n [1, 2] :=
  .boundRelation 1 ![i, j]

def memberOfSet {n : ℕ} (i : Fin n) : Formula [] n [1, 2] :=
  .boundRelation 0 ![i]

-- Individual binders prepend their argument. In the induction clause the set
-- variable has index zero and the successor graph has index one.
def sentence : Formula [] 0 [2] :=
  somePoint (
    both (.allIndividuals (somePoint (edge 1 0))) (
    both (.allIndividuals (.allIndividuals (.allIndividuals
      (.implies (edge 2 1) (.implies (edge 2 0) (.equal 1 0)))))) (
    both (.allIndividuals (.allIndividuals (.allIndividuals
      (.implies (edge 2 0) (.implies (edge 1 0) (.equal 2 1)))))) (
    both (.allIndividuals (.implies (edge 0 1) .falsum))
      (.allRelations 1 (.implies (memberOfSet 0) (.implies
        (.allIndividuals (.allIndividuals (.implies (edgeUnderSet 1 0)
          (.implies (memberOfSet 1) (memberOfSet 0)))))
        (.allIndividuals (memberOfSet 0)))))))))

def empty : Relations ℕ [] := fun i => Fin.elim0 i

lemma holds_both {n : ℕ} {a : List ℕ} (p q : Formula [] n a)
    (v : Fin n → ℕ) (r : Relations ℕ a) :
    (both p q).holds empty v r ↔ p.holds empty v r ∧ q.holds empty v r := by
  change (¬ (p.holds empty v r → ¬ q.holds empty v r)) ↔ _
  exact Classical.not_imp.trans (and_congr_right fun _ => Classical.not_not)

lemma holds_somePoint {n : ℕ} {a : List ℕ} (p : Formula [] (n+1) a)
    (v : Fin n → ℕ) (r : Relations ℕ a) :
    (somePoint p).holds empty v r ↔ ∃ x, p.holds empty (Fin.cons x v) r := by
  change (¬ ∀ x, ¬ p.holds empty (Fin.cons x v) r) ↔ _
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h fun x hx => hn ⟨x, hx⟩
  · rintro ⟨x, hx⟩ hn
    exact hn x hx

lemma pair_comp {n : ℕ} (v : Fin n → ℕ) (i j : Fin n) :
    v ∘ ![i, j] = ![v i, v j] := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun m => Fin.elim0 m) l
    rfl

lemma single_comp {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    v ∘ ![i] = ![v i] := by
  funext k
  refine Fin.cases ?_ (fun l => Fin.elim0 l) k
  rfl

lemma holds_edge {n : ℕ} (i j : Fin n) (v : Fin n → ℕ) (s : (Fin 2 → ℕ) → Prop) :
    (edge i j).holds empty v (pushRelation s empty) ↔ s ![v i, v j] := by
  change s (v ∘ ![i, j]) ↔ _
  rw [pair_comp]

lemma holds_edgeUnderSet {n : ℕ} (i j : Fin n) (v : Fin n → ℕ) (s : (Fin 2 → ℕ) → Prop)
    (P : (Fin 1 → ℕ) → Prop) :
    (edgeUnderSet i j).holds empty v (pushRelation P (pushRelation s empty)) ↔ s ![v i, v j] := by
  change s (v ∘ ![i, j]) ↔ _
  rw [pair_comp]

lemma holds_memberOfSet {n : ℕ} (i : Fin n) (v : Fin n → ℕ) (s : (Fin 2 → ℕ) → Prop)
    (P : (Fin 1 → ℕ) → Prop) :
    (memberOfSet i).holds empty v (pushRelation P (pushRelation s empty)) ↔ P ![v i] := by
  change P (v ∘ ![i]) ↔ _
  rw [single_comp]

def peano (s : (Fin 2 → ℕ) → Prop) : Prop :=
  ∃ z : ℕ, (∀ x, ∃ y, s ![x, y]) ∧
    (∀ x y w, s ![x, y] → s ![x, w] → y = w) ∧
    (∀ x y w, s ![x, w] → s ![y, w] → x = y) ∧
    (∀ x, ¬ s ![x, z]) ∧
    ∀ P : (Fin 1 → ℕ) → Prop, P ![z] →
      (∀ x y, s ![x, y] → P ![x] → P ![y]) → ∀ x, P ![x]

lemma holds_sentence (s : (Fin 2 → ℕ) → Prop) :
    sentence.holds empty Fin.elim0 (pushRelation s empty) ↔ peano s := by
  unfold sentence peano
  simp only [holds_somePoint, holds_both, holds_edge, holds_edgeUnderSet, holds_memberOfSet,
    Formula.holds]
  rfl

lemma enumerate (s : (Fin 2 → ℕ) → Prop) (h : peano s) :
    ∃ e : ℕ ≃ ℕ, ∀ n m, s ![e n, e m] ↔ m = n + 1 := by
  obtain ⟨z, total, single, uniquePred, root, inductionSet⟩ := h
  let nextPoint := fun x => Classical.choose (total x)
  let f : ℕ → ℕ := Nat.rec z (fun _ x => nextPoint x)
  have step (n : ℕ) : s ![f n, f (n + 1)] := Classical.choose_spec (total (f n))
  have avoids (n : ℕ) : f (n+1) ≠ f 0 := by
    intro he
    have hs := step n
    rw [he] at hs
    exact root (f n) hs
  have inj : Function.Injective f := by
    intro i j
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact fun _ => rfl
      | succ j => exact fun h => False.elim (avoids j h.symm)
    | succ i ih =>
      cases j with
      | zero => exact fun h => False.elim (avoids i h)
      | succ j =>
        intro h
        have hi := step i
        rw [h] at hi
        exact congrArg Nat.succ (ih (uniquePred _ _ _ hi (step j)))
  have surj : Function.Surjective f := by
    refine inductionSet (fun t => ∃ n, f n = t 0) ⟨0, rfl⟩ ?_
    rintro x y hxy ⟨n, hn⟩
    change f n = x at hn
    subst x
    exact ⟨n+1, single _ _ _ (step n) hxy⟩
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, ?_⟩
  intro n m
  change s ![f n, f m] ↔ m = n + 1
  constructor
  · intro hm
    exact inj (single _ _ _ hm (step n))
  · rintro rfl
    exact step n

lemma transport (s : (Fin 2 → ℕ) → Prop) (e : ℕ ≃ ℕ)
    (he : ∀ n m, s ![e n, e m] ↔ m = n + 1) : peano s := by
  refine ⟨e 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, rfl⟩ := e.surjective x
    exact ⟨_, (he n (n + 1)).mpr rfl⟩
  · intro x y w
    obtain ⟨n, rfl⟩ := e.surjective x
    obtain ⟨m, rfl⟩ := e.surjective y
    obtain ⟨k, rfl⟩ := e.surjective w
    exact fun h g => congrArg e (((he n m).mp h).trans ((he n k).mp g).symm)
  · intro x y w
    obtain ⟨n, rfl⟩ := e.surjective x
    obtain ⟨m, rfl⟩ := e.surjective y
    obtain ⟨k, rfl⟩ := e.surjective w
    exact fun h g => congrArg e (Nat.succ.inj (((he n k).mp h).symm.trans ((he m k).mp g)))
  · intro x
    obtain ⟨n, rfl⟩ := e.surjective x
    exact fun h => Nat.succ_ne_zero n ((he n 0).mp h).symm
  · intro P hz hs x
    obtain ⟨n, rfl⟩ := e.surjective x
    induction n with
    | zero => exact hz
    | succ n ih => exact hs _ _ ((he n (n+1)).mpr rfl) ih

end OMA.SuccessorGraph

theorem OMA.solution : OMA.R_mo_506971_R1_H2_R1.H3 := by
  refine ⟨OMA.SuccessorGraph.sentence, ?_⟩
  intro s
  refine (OMA.SuccessorGraph.holds_sentence s).trans ⟨OMA.SuccessorGraph.enumerate s, ?_⟩
  rintro ⟨e, he⟩
  exact OMA.SuccessorGraph.transport s e he

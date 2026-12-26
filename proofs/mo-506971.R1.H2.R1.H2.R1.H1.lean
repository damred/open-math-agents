import OMAReductions.R_mo_506971_R1_H2_R1_H2_R1

-- Step mo-506971.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-506971.R1.H2.R1.H2.R1
-- Credit: @bigdegenenergy
-- Credit: @damred
-- With successor fixed, the zero and recursion laws determine both graphs.

open OMA.S_mo_506971
namespace OMA.ArithmeticGraphs

abbrev PairRel := (Fin 2 → ℕ) → Prop
abbrev TripleRel := (Fin 3 → ℕ) → Prop
abbrev F (n : ℕ) := Formula [] n [3, 3, 2]

def noneR : Relations ℕ [] := fun i => Fin.elim0 i
def env (s : PairRel) (a m : TripleRel) : Relations ℕ [3, 3, 2] :=
  pushRelation m (pushRelation a (pushRelation s noneR))

def both {n : ℕ} (p q : F n) : F n :=
  .implies (.implies p (.implies q .falsum)) .falsum

def iffF {n : ℕ} (p q : F n) : F n :=
  both (.implies p q) (.implies q p)

def succF {n : ℕ} (i j : Fin n) : F n := .boundRelation 2 ![i, j]
def addF {n : ℕ} (i j k : Fin n) : F n := .boundRelation 1 ![i, j, k]
def mulF {n : ℕ} (i j k : Fin n) : F n := .boundRelation 0 ![i, j, k]

lemma holds_both {n : ℕ} (p q : F n) (v : Fin n → ℕ) (r : Relations ℕ [3, 3, 2]) :
    (both p q).holds noneR v r ↔ p.holds noneR v r ∧ q.holds noneR v r := by
  change (¬ (p.holds noneR v r → ¬ q.holds noneR v r)) ↔ _
  exact Classical.not_imp.trans (and_congr_right fun _ => Classical.not_not)

lemma holds_iffF {n : ℕ} (p q : F n) (v : Fin n → ℕ) (r : Relations ℕ [3, 3, 2]) :
    (iffF p q).holds noneR v r ↔ (p.holds noneR v r ↔ q.holds noneR v r) := by
  unfold iffF
  rw [holds_both]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

lemma holds_succF {n : ℕ} (i j : Fin n) (v : Fin n → ℕ) (s : PairRel) (a m : TripleRel) :
    (succF i j).holds noneR v (env s a m) ↔ s ![v i, v j] := by
  change s (v ∘ ![i, j]) ↔ _
  have h : v ∘ ![i, j] = ![v i, v j] := by
    funext l
    refine Fin.cases ?_ (fun u => ?_) l
    · rfl
    · refine Fin.cases ?_ (fun w => Fin.elim0 w) u
      rfl
  rw [h]

lemma triple {n : ℕ} (v : Fin n → ℕ) (i j k : Fin n) :
    v ∘ ![i, j, k] = ![v i, v j, v k] := by
  funext l
  refine Fin.cases ?_ (fun u => ?_) l
  · rfl
  · refine Fin.cases ?_ (fun w => ?_) u
    · rfl
    · refine Fin.cases ?_ (fun t => Fin.elim0 t) w
      rfl

lemma holds_addF {n : ℕ} (i j k : Fin n) (v : Fin n → ℕ) (s : PairRel) (a m : TripleRel) :
    (addF i j k).holds noneR v (env s a m) ↔ a ![v i, v j, v k] := by
  change a (v ∘ ![i, j, k]) ↔ _
  rw [triple]

lemma holds_mulF {n : ℕ} (i j k : Fin n) (v : Fin n → ℕ) (s : PairRel) (a m : TripleRel) :
    (mulF i j k).holds noneR v (env s a m) ↔ m ![v i, v j, v k] := by
  change m (v ∘ ![i, j, k]) ↔ _
  rw [triple]

-- Three binders for x,y,z at zero and five for x,y,z,t,u at a successor t of y.
def sentence : F 0 :=
  both
    (.allIndividuals (.allIndividuals (.allIndividuals
      (.implies (.allIndividuals (.implies (succF 0 2) .falsum))
        (both (iffF (addF 2 1 0) (.equal 0 2)) (iffF (mulF 2 1 0) (.equal 0 1)))))))
    (.allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals
      (.implies (succF 3 1)
        (both (.implies (addF 4 3 2) (iffF (addF 4 1 0) (succF 2 0)))
              (.implies (mulF 4 3 2) (iffF (mulF 4 1 0) (addF 2 4 0))))))))))

def laws (s : PairRel) (a m : TripleRel) : Prop :=
  (∀ x y z, (∀ t, ¬ s ![t, y]) → (a ![x, y, z] ↔ z = x) ∧ (m ![x, y, z] ↔ z = y)) ∧
  (∀ x y z t u, s ![y, t] →
    (a ![x, y, z] → (a ![x, t, u] ↔ s ![z, u])) ∧
    (m ![x, y, z] → (m ![x, t, u] ↔ a ![z, x, u])))

lemma specification (s : PairRel) (a m : TripleRel) :
    sentence.holds noneR Fin.elim0 (env s a m) ↔ laws s a m := by
  unfold sentence laws
  simp only [holds_both, holds_iffF, holds_succF, holds_addF, holds_mulF, Formula.holds]
  rfl

def canonical (s : PairRel) (a m : TripleRel) : Prop :=
  ∃ e : ℕ ≃ ℕ,
    (∀ x y, s ![x, y] ↔ e.symm y = e.symm x + 1) ∧
    (∀ x y z, a ![x, y, z] ↔ e.symm z = e.symm x + e.symm y) ∧
    (∀ x y z, m ![x, y, z] ↔ e.symm z = e.symm x * e.symm y)

lemma recognize (s : PairRel) (a m : TripleRel) (e : ℕ ≃ ℕ)
    (he : ∀ i j, s ![e i, e j] ↔ j = i + 1) (h : laws s a m) : canonical s a m := by
  have hs (x y) : s ![x, y] ↔ e.symm y = e.symm x + 1 := by
    simpa only [e.apply_symm_apply] using he (e.symm x) (e.symm y)
  have root (t) : ¬ s ![t, e 0] := by
    intro ht
    have := (hs _ _).mp ht
    rw [e.symm_apply_apply] at this
    exact Nat.succ_ne_zero _ this.symm
  have step (n) : s ![e n, e (n + 1)] := (he n (n + 1)).mpr rfl
  have addIndex (x n z : ℕ) : a ![x, e n, z] ↔ e.symm z = e.symm x + n := by
    induction n generalizing z with
    | zero =>
      rw [(h.1 x (e 0) z root).1, Nat.add_zero]
      exact ⟨congrArg e.symm, fun hzx => e.symm.injective hzx⟩
    | succ n ih =>
      let w := e (e.symm x + n)
      have hw : e.symm w = e.symm x + n := e.symm_apply_apply _
      have ha := (ih w).mpr hw
      rw [(h.2 x (e n) w (e (n + 1)) z (step n)).1 ha, hs, hw, Nat.add_assoc]
  have addGraph (x y z) : a ![x, y, z] ↔ e.symm z = e.symm x + e.symm y := by
    simpa only [e.apply_symm_apply] using addIndex x (e.symm y) z
  have mulIndex (x n z : ℕ) : m ![x, e n, z] ↔ e.symm z = e.symm x * n := by
    induction n generalizing z with
    | zero =>
      rw [(h.1 x (e 0) z root).2, Nat.mul_zero]
      exact ⟨fun hz => hz ▸ e.symm_apply_apply 0,
        fun hz => e.symm.injective (hz.trans (e.symm_apply_apply 0).symm)⟩
    | succ n ih =>
      let w := e (e.symm x * n)
      have hw : e.symm w = e.symm x * n := e.symm_apply_apply _
      have hm := (ih w).mpr hw
      rw [(h.2 x (e n) w (e (n + 1)) z (step n)).2 hm, addGraph, hw, Nat.mul_succ]
  refine ⟨e, hs, addGraph, ?_⟩
  intro x y z
  simpa only [e.apply_symm_apply] using mulIndex x (e.symm y) z

lemma validate (s : PairRel) (a m : TripleRel) (h : canonical s a m) : laws s a m := by
  obtain ⟨e, hs, ha, hm⟩ := h
  constructor
  · intro x y z root
    have hy : e.symm y = 0 := by
      cases hidx : e.symm y with
      | zero => rfl
      | succ n =>
        exact False.elim (root (e n) ((hs _ _).mpr (by rw [hidx, e.symm_apply_apply])))
    rw [ha, hm, hy, Nat.add_zero, Nat.mul_zero]
    exact ⟨⟨fun hzx => e.symm.injective hzx, congrArg e.symm⟩,
      ⟨fun hz => e.symm.injective (hz.trans hy.symm), fun hz => hz ▸ hy⟩⟩
  · intro x y z t u hyt
    have ht := (hs y t).mp hyt
    constructor
    · intro hz
      rw [ha, hs, ht, (ha _ _ _).mp hz, Nat.add_succ]
    · intro hz
      rw [hm, ha, ht, (hm _ _ _).mp hz, Nat.mul_succ]

end OMA.ArithmeticGraphs

open OMA.ArithmeticGraphs

theorem OMA.solution : OMA.R_mo_506971_R1_H2_R1_H2_R1.H1 := by
  refine ⟨sentence, ?_⟩
  intro s a m hs
  obtain ⟨e, he⟩ := hs
  exact (specification s a m).trans ⟨recognize s a m e he, validate s a m⟩

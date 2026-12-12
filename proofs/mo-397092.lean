import OMAStatements.S_mo_397092
import Mathlib

/-!
MathOverflow 397092: equational classes under an implicit expansion.
Terms commute with homomorphisms; the same fact for projections treats
products and for the identity on the reduct treats uniqueness. The three
counterexamples use additive monoids, ordinary rings and finite lattices.
-/

-- Credit: @damred

namespace ImplicitExpansion
open OMA.S_mo_397092
variable {L : Signature} {E : Type} {eqs : E → Equation L} {k : ℕ}

lemma natural {A B : Alg L} (f : AlgHom A B) {m : ℕ} (x : Fin m → A.carrier)
    (t : Term L m) : f.toFun (evalTerm A x t) = evalTerm B (fun i => f.toFun (x i)) t := by
  induction t with
  | var i => rfl
  | app op args ih => simp only [evalTerm, f.map_op, ih]

lemma spec_map {A B : Alg L} (f : AlgHom A B) {S : ImplicitOpSpec L k}
    {x : Fin k → A.carrier} {y : A.carrier} (h : SatisfiesSpec S A x y) :
    SatisfiesSpec S B (fun i => f.toFun (x i)) (f.toFun y) := by
  intro i
  have he : extendEnv (fun j => f.toFun (x j)) (f.toFun y) =
      fun j => f.toFun (extendEnv x y j) := by
    funext j
    unfold extendEnv
    split <;> rfl
  rw [he, ← natural, ← natural, h i]

def proj {I : Type} (F : I → Alg L) (i : I) : AlgHom (AlgProd I F) (F i) :=
  ⟨fun x => x i, fun _ _ => rfl⟩

lemma hsp (L : Signature) (E : Type) (eqs : E → Equation L) :
    IsHSPClosed (Variety L E eqs) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro A B h ⟨f,hf⟩ e x
    choose y hy using fun j => hf (x j)
    have he : x = (fun j => f.toFun (y j)) := funext fun j => (hy j).symm
    rw [he, ← natural, ← natural, h e y]
  · rintro A B h ⟨f,hf⟩ e x
    apply hf
    rw [natural, natural, h e]
  · intro I F h e x
    funext i
    change (proj F i).toFun _ = (proj F i).toFun _
    rw [natural, natural, h i e]

lemma full {V : Alg L → Prop} {S : ImplicitOpSpec L k} (h : IsFunctionalOn V S)
    (A B : Alg (ExpandSig L k)) (ha : ExpandedVariety V S A) (hb : ExpandedVariety V S B)
    (f : AlgHom (reduct A) (reduct B)) (xs : Fin k → A.carrier) :
    f.toFun (A.eval none xs) = B.eval none (fun i => f.toFun (xs i)) :=
  h _ hb.1 _ _ _ (spec_map f (ha.2 xs)) (hb.2 _)

lemma unique {V : Alg L → Prop} {S : ImplicitOpSpec L k} (h : IsFunctionalOn V S)
    (A B : Alg (ExpandSig L k)) (ha : ExpandedVariety V S A) (hb : ExpandedVariety V S B)
    (he : reduct A = reduct B) : A = B := by
  obtain ⟨X,a⟩ := A
  obtain ⟨Y,b⟩ := B
  have hc : X = Y := congrArg Alg.carrier he
  subst Y
  have ho : (fun (op : L.Op) (v : Fin (L.arity op) → X) => a (some op) v) =
      (fun (op : L.Op) (v : Fin (L.arity op) → X) => b (some op) v) := by
    simpa only [reduct, Alg.mk.injEq, heq_eq_eq, true_and] using he
  let hf : AlgHom (reduct (⟨X,a⟩ : Alg (ExpandSig L k))) (reduct (⟨X,b⟩ : Alg (ExpandSig L k))) :=
    ⟨id, fun op v => congrFun (congrFun ho op) v⟩
  have hfun : a = b := by
    funext op
    change Option L.Op at op
    cases op with
    | none => exact funext (full h _ _ ha hb hf)
    | some op => exact congrFun ho op
  rw [hfun]

lemma nearH (S : ImplicitOpSpec L k) : ClosedH (NearSubvariety (Variety L E eqs) S) := by
  rintro A B ⟨h,hs⟩ ⟨f,hf⟩
  refine ⟨(hsp L E eqs).1 A B h ⟨f,hf⟩, ?_⟩
  intro x
  choose y hy using fun j => hf (x j)
  obtain ⟨z,hz⟩ := hs y
  have he : x = (fun j => f.toFun (y j)) := funext fun j => (hy j).symm
  rw [he]
  exact ⟨_,spec_map f hz⟩

lemma nearP (S : ImplicitOpSpec L k) : ClosedP (NearSubvariety (Variety L E eqs) S) := by
  intro I F h
  refine ⟨(hsp L E eqs).2.2 I F (fun i => (h i).1), ?_⟩
  intro x
  choose y hy using fun i => (h i).2 (fun j => x j i)
  refine ⟨y, ?_⟩
  intro t
  funext i
  have he : (fun j => (proj F i).toFun (extendEnv x y j)) =
      extendEnv (fun j => x j i) (y i) := by
    funext j
    by_cases h' : j.val < k <;> simp [extendEnv, h', proj]
  change (proj F i).toFun _ = (proj F i).toFun _
  rw [natural, natural, he, hy i t]

lemma bin {m : ℕ} (A : Alg L) (x : Fin m → A.carrier) (op : L.Op)
    (h : L.arity op = 2) (u v : Term L m) :
    evalTerm A x (binTerm op h u v) =
    A.eval op (fun i => if i.val = 0 then evalTerm A x u else evalTerm A x v) := by
  rw [binTerm,evalTerm]
  congr 1
  funext i
  split <;> simp_all

lemma nul {m : ℕ} (A : Alg L) (x : Fin m → A.carrier) (op : L.Op) (h : L.arity op = 0) :
    evalTerm A x (nullTerm op h) = A.eval op (fun i => Fin.elim0 (h ▸ i)) := by
  rw [nullTerm,evalTerm]
  congr 1
  funext i
  exact Fin.elim0 (h ▸ i)

lemma mon_func : IsFunctionalOn monoidVariety groupSpec := by
  intro A h x y z hy hz
  let m := fun a b : A.carrier => A.eval .mul (fun i => if i.val = 0 then a else b)
  let e := A.eval .one (fun i => Fin.elim0 i)
  have assoc (a b c : A.carrier) : m (m a b) c = m a (m b c) := by
    have hh := h 0 ![a,b,c]
    simp only [monoidEqs] at hh
    erw [bin,bin,bin,bin] at hh
    exact hh
  have le (a : A.carrier) : m e a = a := by
    have hh := h 1 (fun _ => a)
    simp only [monoidEqs] at hh
    erw [bin,nul] at hh
    exact hh
  have ri (a : A.carrier) : m a e = a := by
    have hh := h 2 (fun _ => a)
    simp only [monoidEqs] at hh
    erw [bin,nul] at hh
    exact hh
  have yx : m y (x 0) = e := by
    have hh := hy (1 : Fin 2)
    simp only [groupSpec] at hh
    erw [bin,nul] at hh
    exact hh
  have xz : m (x 0) z = e := by
    have hh := hz (0 : Fin 2)
    simp only [groupSpec] at hh
    erw [bin,nul] at hh
    exact hh
  rw [← ri y, ← xz, ← assoc, yx, le]

abbrev mon (R : Type) [AddMonoid R] : Alg monoidSig where
  carrier := R
  eval
    | MonOp.mul, x => x (0 : Fin 2) + x (1 : Fin 2)
    | MonOp.one, _ => 0

lemma mon_fail : ¬ ClosedS (NearSubvariety monoidVariety groupSpec) := by
  intro h
  have hz : NearSubvariety monoidVariety groupSpec (mon ℤ) := by
    constructor
    · intro i
      fin_cases i <;> intro x
      · change Fin 3 → ℤ at x
        exact add_assoc (x 0) (x 1) (x 2)
      · change Fin 1 → ℤ at x
        exact zero_add (x 0)
      · change Fin 1 → ℤ at x
        exact add_zero (x 0)
    · intro x
      refine ⟨-(x 0 : ℤ), ?_⟩
      intro i
      change Fin 2 at i
      fin_cases i
      · exact add_neg_cancel (x 0 : ℤ)
      · exact neg_add_cancel (x 0 : ℤ)
  have hs : IsSubAlg (mon ℕ) (mon ℤ) := by
    refine ⟨⟨fun n : ℕ => (n : ℤ), ?_⟩, Int.ofNat_injective⟩
    intro op
    change MonOp at op
    cases op <;> intro v <;> rfl
  obtain ⟨y,hy⟩ := (h _ _ hz hs).2 (fun _ => (1 : ℕ))
  have hn : 1 + (y : ℕ) = 0 := hy (0 : Fin 2)
  exact Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 1) y) hn

lemma ring_func : IsFunctionalOn commRingVariety vnrSpec := by
  intro A h x y z hy hz
  let m := fun a b : A.carrier => A.eval .mul (fun i => if i.val = 0 then a else b)
  have assoc (a b c : A.carrier) : m (m a b) c = m a (m b c) := by
    have hh := h 4 ![a,b,c]
    simp only [commRingEqs] at hh
    erw [bin,bin,bin,bin] at hh
    exact hh
  have comm (a b : A.carrier) : m a b = m b a := by
    have hh := h 5 ![a,b]
    simp only [commRingEqs] at hh
    erw [bin,bin] at hh
    exact hh
  have rev (a b c : A.carrier) : m (m a b) c = m (m a c) b := by
    rw [assoc, comm b c, ← assoc]
  have revSpec (t : A.carrier) (ht : SatisfiesSpec vnrSpec A x t) :
      m (m (x 0) (x 0)) t = x 0 ∧ m (m t t) (x 0) = t := by
    have h0 := ht (0 : Fin 2)
    have h1 := ht (1 : Fin 2)
    simp only [vnrSpec] at h0 h1
    erw [bin,bin] at h0 h1
    exact ⟨h0,h1⟩
  obtain ⟨ay,by'⟩ := revSpec y hy
  obtain ⟨az,bz⟩ := revSpec z hz
  have e : m (x 0) y = m (x 0) z :=
    calc
      _ = m (m (m (x 0) (x 0)) z) y := by rw [az]
      _ = m (m (m (x 0) (x 0)) y) z := rev _ _ _
      _ = _ := by rw [ay]
  calc
    y = m (m (x 0) y) y := by rw [comm (x 0) y, rev, by']
    _ = m (m (x 0) z) y := by rw [e]
    _ = m (m (x 0) y) z := rev _ _ _
    _ = m (m (x 0) z) z := by rw [e]
    _ = z := by rw [comm (x 0) z, rev, bz]

abbrev cr (R : Type) [CommRing R] : Alg commRingSig where
  carrier := R
  eval
    | RingOp.add, x => x (0 : Fin 2) + x (1 : Fin 2)
    | RingOp.mul, x => x (0 : Fin 2) * x (1 : Fin 2)
    | RingOp.neg, x => -x (0 : Fin 1)
    | RingOp.zero, _ => 0
    | RingOp.one, _ => 1

lemma ring_fail : ¬ ClosedS (NearSubvariety commRingVariety vnrSpec) := by
  intro h
  have hq : NearSubvariety commRingVariety vnrSpec (cr ℚ) := by
    constructor
    · intro i
      fin_cases i <;> intro x
      · change Fin 3 → ℚ at x; exact add_assoc (x 0) (x 1) (x 2)
      · change Fin 2 → ℚ at x; exact add_comm (x 0) (x 1)
      · change Fin 1 → ℚ at x; exact zero_add (x 0)
      · change Fin 1 → ℚ at x; exact neg_add_cancel (x 0)
      · change Fin 3 → ℚ at x; exact mul_assoc (x 0) (x 1) (x 2)
      · change Fin 2 → ℚ at x; exact mul_comm (x 0) (x 1)
      · change Fin 1 → ℚ at x; exact one_mul (x 0)
      · change Fin 3 → ℚ at x; exact mul_add (x 0) (x 1) (x 2)
    · intro x
      change Fin 1 → ℚ at x
      refine ⟨(x 0)⁻¹, ?_⟩
      intro i
      change Fin 2 at i
      fin_cases i
      · change x 0 * x 0 * (x 0)⁻¹ = x 0
        by_cases hx : x 0 = 0 <;> simp [hx]
      · change (x 0)⁻¹ * (x 0)⁻¹ * x 0 = (x 0)⁻¹
        by_cases hx : x 0 = 0 <;> simp [hx]
  have hs : IsSubAlg (cr ℤ) (cr ℚ) := by
    refine ⟨⟨fun n : ℤ => (n : ℚ), ?_⟩, Int.cast_injective⟩
    intro op
    change RingOp at op
    cases op <;> intro v
    · exact Int.cast_add _ _
    · exact Int.cast_zero
    · exact Int.cast_neg _
    · exact Int.cast_mul _ _
    · exact Int.cast_one
  obtain ⟨y,hy⟩ := (h _ _ hq hs).2 (fun _ => (2 : ℤ))
  change ℤ at y
  have hn : 2 * 2 * y = 2 := hy (0 : Fin 2)
  omega

lemma bool_func : IsFunctionalOn bdlVariety boolSpec := by
  intro A h x y z hy hz
  let m := fun a b : A.carrier => A.eval .meet (fun i => if i.val = 0 then a else b)
  let j := fun a b : A.carrier => A.eval .join (fun i => if i.val = 0 then a else b)
  let bot := A.eval .bot (fun i => Fin.elim0 i)
  let top := A.eval .top (fun i => Fin.elim0 i)
  have dist (a b c : A.carrier) : m a (j b c) = j (m a b) (m a c) := by
    have hh := h 8 ![a,b,c]
    simp only [bdlEqs] at hh
    erw [bin,bin,bin,bin,bin] at hh
    exact hh
  have mc (a b : A.carrier) : m a b = m b a := by
    have hh := h 1 ![a,b]
    simp only [bdlEqs] at hh
    erw [bin,bin] at hh
    exact hh
  have jc (a b : A.carrier) : j a b = j b a := by
    have hh := h 4 ![a,b]
    simp only [bdlEqs] at hh
    erw [bin,bin] at hh
    exact hh
  have mt (a : A.carrier) : m a top = a := by
    have hh := h 9 ![a]
    simp only [bdlEqs] at hh
    erw [bin,nul] at hh
    exact hh
  have jb (a : A.carrier) : j a bot = a := by
    have hh := h 10 ![a]
    simp only [bdlEqs] at hh
    erw [bin,nul] at hh
    exact hh
  have aux (a b : A.carrier) (ha : SatisfiesSpec boolSpec A x a)
      (hb : SatisfiesSpec boolSpec A x b) : m a b = a := by
    have h0 := ha (0 : Fin 2)
    have h1 := hb (1 : Fin 2)
    simp only [boolSpec] at h0 h1
    erw [bin,nul] at h0 h1
    have hbot : m (x 0) a = bot := h0
    have htop : j (x 0) b = top := h1
    have he := dist a (x 0) b
    rw [htop, mt, mc a (x 0), hbot, jc, jb] at he
    exact he.symm
  exact (aux y z hy hz).symm.trans ((mc _ _).trans (aux z y hz hy))

abbrev B := Bool × Bool
abbrev C := {z : B // z.1 ≤ z.2}

abbrev square : Alg bdlSig where
  carrier := B
  eval
    | BdlOp.meet, x => x (0 : Fin 2) ⊓ x (1 : Fin 2)
    | BdlOp.join, x => x (0 : Fin 2) ⊔ x (1 : Fin 2)
    | BdlOp.bot, _ => ⊥
    | BdlOp.top, _ => ⊤

abbrev chain : Alg bdlSig where
  carrier := C
  eval
    | BdlOp.meet, x =>
        let a := x (0 : Fin 2)
        let b := x (1 : Fin 2)
        ⟨a.val ⊓ b.val, inf_le_inf a.property b.property⟩
    | BdlOp.join, x =>
        let a := x (0 : Fin 2)
        let b := x (1 : Fin 2)
        ⟨a.val ⊔ b.val, sup_le_sup a.property b.property⟩
    | BdlOp.bot, _ => ⟨⊥,le_rfl⟩
    | BdlOp.top, _ => ⟨⊤,le_rfl⟩

lemma bool_fail : ¬ ClosedS (NearSubvariety bdlVariety boolSpec) := by
  intro h
  have hb : NearSubvariety bdlVariety boolSpec square := by
    constructor
    · intro i
      fin_cases i <;> intro x
      · change Fin 3 → B at x; exact inf_assoc (x 0) (x 1) (x 2)
      · change Fin 2 → B at x; exact inf_comm (x 0) (x 1)
      · change Fin 1 → B at x; exact inf_idem (a := x 0)
      · change Fin 3 → B at x; exact sup_assoc (x 0) (x 1) (x 2)
      · change Fin 2 → B at x; exact sup_comm (x 0) (x 1)
      · change Fin 1 → B at x; exact sup_idem (a := x 0)
      · change Fin 2 → B at x; exact inf_sup_self
      · change Fin 2 → B at x; exact sup_inf_self
      · change Fin 3 → B at x; exact inf_sup_left (x 0) (x 1) (x 2)
      · change Fin 1 → B at x; exact inf_top_eq (x 0)
      · change Fin 1 → B at x; exact sup_bot_eq (x 0)
    · intro x
      change Fin 1 → B at x
      refine ⟨(x 0)ᶜ, ?_⟩
      intro i
      change Fin 2 at i
      fin_cases i
      · exact inf_compl_eq_bot
      · exact sup_compl_eq_top
  have hs : IsSubAlg chain square := by
    refine ⟨⟨Subtype.val, ?_⟩, Subtype.val_injective⟩
    intro op
    change BdlOp at op
    cases op <;> intro v <;> rfl
  let c : C := ⟨(false,true),by decide⟩
  obtain ⟨y,hy⟩ := (h _ _ hb hs).2 (fun _ => c)
  change C at y
  have hm : c.val ⊓ y.val = ⊥ := congrArg Subtype.val (hy (0 : Fin 2))
  have hj : c.val ⊔ y.val = ⊤ := congrArg Subtype.val (hy (1 : Fin 2))
  have notc : ∀ a b : Bool, a ≤ b →
      (false,true) ⊓ (a,b) = (⊥ : B) → (false,true) ⊔ (a,b) ≠ (⊤ : B) := by decide
  exact notc _ _ y.property hm hj

end ImplicitExpansion

open ImplicitExpansion OMA.S_mo_397092

theorem OMA.solution : type_of% @OMA.S_mo_397092.main := by
  refine ⟨hsp, ?_, ⟨mon_func,mon_fail⟩, ⟨ring_func,ring_fail⟩, ⟨bool_func,bool_fail⟩⟩
  intro L E eqs k S h
  exact ⟨full h, unique h, nearH S, nearP S,
    ⟨fun hsp' => hsp'.2.1, fun hs => ⟨nearH S,hs,nearP S⟩⟩⟩

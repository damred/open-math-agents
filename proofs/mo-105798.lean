import OMAStatements.S_mo_105798

-- Credit: @damred
-- The source answer points to complement duality. With duality given,
-- exactness also yields the converse and identifies the endpoint obstruction.
open OMA.S_mo_105798

namespace PairRange

variable {n : ℕ} (P : PairData n)
local instance (q : ℕ) : AddCommGroup (P.X q) := P.xg q
local instance (q : ℕ) : AddCommGroup (P.Y q) := P.yg q
local instance (q : ℕ) : AddCommGroup (P.R q) := P.rg q


lemma zeroCriterion {A : Type} [AddCommGroup A] :
    Subsingleton A ↔ ∀ z : A, z = 0 := by
  constructor
  · intro h z
    exact h.elim _ _
  · intro h
    exact ⟨fun x y => (h x).trans (h y).symm⟩

lemma right (q : ℕ) :
    Function.Injective (P.r q) ↔ ∀ z, P.i q z = 0 := by
  constructor
  · intro h z
    apply h
    rw [map_zero]
    exact (P.exX q _).mpr ⟨z,rfl⟩
  · intro h a b hab
    obtain ⟨z,hz⟩ := (P.exX q (a-b)).mp (by rw [map_sub, hab, sub_self])
    exact sub_eq_zero.mp (hz.symm.trans (h z))

lemma initial : Subsingleton (P.R 0) ↔ Function.Injective (P.r 0) := by
  rw [zeroCriterion, right]
  constructor
  · intro h z
    rw [h z, map_zero]
  · intro h z
    exact P.start ((h z).trans (map_zero _).symm)

lemma successor (q : ℕ) : Subsingleton (P.R (q+1)) ↔
    Function.Surjective (P.r q) ∧ Function.Injective (P.r (q+1)) := by
  rw [right]
  constructor
  · intro h
    exact ⟨fun y => (P.exY q y).mp (h.elim _ _),
      fun z => by rw [h.elim z 0, map_zero]⟩
  · rintro ⟨sur,zero⟩
    apply zeroCriterion.mpr
    intro z
    obtain ⟨y,rfl⟩ := (P.exR q z).mp (zero z)
    exact (P.exY q y).mpr (sur y)

lemma through (b : ℕ) : (∀ q ≤ b, Subsingleton (P.R q)) ↔
    (∀ q < b, Function.Bijective (P.r q)) ∧ Function.Injective (P.r b) := by
  have inj (q : ℕ) (h : Subsingleton (P.R q)) : Function.Injective (P.r q) :=
    (right P q).mpr fun z => by rw [h.elim z 0, map_zero]
  constructor
  · intro h
    exact ⟨fun q hq => ⟨inj q (h q (Nat.le_of_lt hq)), ((successor P q).mp (h _ hq)).1⟩,
      inj b (h b le_rfl)⟩
  · rintro ⟨below,last⟩
    have allInj (q : ℕ) (hq : q ≤ b) : Function.Injective (P.r q) := by
      rcases (show q = b ∨ q < b by omega) with rfl | lt
      · exact last
      · exact (below q lt).1
    rintro (_|q) hq
    · exact (initial P).mpr (allInj _ hq)
    · exact (successor P q).mpr ⟨(below q hq).2, allInj _ hq⟩

lemma transfer (q : ℕ) (h : q ≤ n) :
    Subsingleton (P.H (n-q)) ↔ Subsingleton (P.R q) := by
  let e := P.dual q h
  exact ⟨fun s => ⟨fun a b => e.injective (s.elim _ _)⟩,
    fun s => ⟨fun a b => e.symm.injective (s.elim _ _)⟩⟩

end PairRange

theorem OMA.solution : type_of% @OMA.S_mo_105798.main := by
  intro n k hk hn P b
  constructor
  · rw [← PairRange.through]
    constructor
    · intro h q hq
      apply (PairRange.transfer P q (by omega)).mp
      exact h (n-q) (by omega) (by omega)
    · intro h j hj hjn
      have e := (PairRange.transfer P (n-j) (by omega)).mpr (h (n-j) (by omega))
      rwa [Nat.sub_sub_self hjn] at e
  · rw [← PairRange.successor, ← PairRange.transfer P (b+1) (by omega),
      show n - (b+1) = 2*k-2 by omega]

import OMAStatements.S_mo_444961
import Mathlib.Data.Nat.Basic

/-!
# A Rado graph witness for the definable (p,q) question

Source: https://mathoverflow.net/questions/444961
James E Hanson suggested the random-graph formula E(x,a) ∧ ¬E(x,b)
in a comment on the question. Here we verify the concrete BIT graph
construction, including finite satisfiability and the obstruction for
every quantifier-free two-variable formula over a finite parameter set.
-/

open OMA.S_mo_444961

namespace RadoWitness

theorem swap_edge (u v : ℕ) : radoEdge u v ↔ radoEdge v u := by
  exact or_comm

/-- All the specified vertices have labels below a common cutoff. -/
theorem cutoff (L : List ℕ) : ∃ n : ℕ, ∀ i ∈ L, i < n := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (a+1) n, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact lt_of_lt_of_le (hn i hi) (le_max_right _ _)

/-- Write the desired neighborhood in the low bits and set a fresh high
bit. In particular the witness is strictly larger than the whole prefix. -/
theorem realize (n : ℕ) (P : ℕ → Prop) :
    ∃ x : ℕ, n < x ∧ ∀ i < n, radoEdge x i ↔ P i := by
  classical
  have aux (m : ℕ) : ∃ y : ℕ, ∀ i < m, y.testBit i = true ↔ P i := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y % (2^m) ||| (if P m then 2^m else 0), ?_⟩
      intro i hi
      by_cases h : i = m
      · subst i
        by_cases hp : P m <;> simp [hp]
      · have him : i < m := by omega
        by_cases hp : P m <;>
          simp [hp, him, Ne.symm h, hy i him]
  obtain ⟨y, hy⟩ := aux n
  let x := y ||| 2^n
  have hx : n < x := by
    have hbit : x.testBit n = true := by simp [x]
    apply lt_of_not_ge
    intro h
    rw [Nat.testBit_lt_two_pow (lt_of_le_of_lt h Nat.lt_two_pow_self)] at hbit
    contradiction
  refine ⟨x, hx, ?_⟩
  intro i hi
  have hs : i < x := lt_trans hi hx
  simp only [radoEdge, not_lt.mpr (le_of_lt hs), false_and, false_or, hs, true_and]
  simp [x, ne_of_gt hi, hy i hi]

theorem finite_extension (A B : List ℕ) (hd : ∀ a ∈ A, a ∉ B) :
    ∃ x : ℕ, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
  obtain ⟨n, hn⟩ := cutoff (A ++ B)
  obtain ⟨x, _, h⟩ := realize n (· ∈ A)
  refine ⟨x, fun a ha => (h a (hn a (List.mem_append_left _ ha))).mpr ha, ?_⟩
  intro b hb he
  exact hd b ((h b (hn b (List.mem_append_right _ hb))).mp he) hb

/-- A cross equality at any ordered pair of indices would hold at all
ordered pairs. Applying it at (0,1), (0,2) and (1,2) collapses pair 1. -/
theorem separated {s : ℕ → ℕ × ℕ} (h : IsPairIndiscernible s)
    (h0 : (s 0).1 ≠ (s 0).2) (i j : ℕ) : (s i).1 ≠ (s j).2 := by
  have ne (k : ℕ) : (s k).1 ≠ (s k).2 := fun e => h0 ((h.2 k 0).mp e)
  intro e
  rcases lt_trichotomy i j with hij | hij | hij
  · have cross (a b : ℕ) (hab : a < b) := (h.1 i j a b hij hab).2.2.1.mp e
    exact ne 1 ((cross 1 2 (by decide)).trans
      ((cross 0 2 (by decide)).symm.trans (cross 0 1 (by decide))))
  · subst j
    exact ne i e
  · have cross (a b : ℕ) (hab : a < b) := (h.1 j i a b hij hab).2.2.2.mp e.symm
    exact ne 1 ((cross 0 1 (by decide)).symm.trans
      ((cross 0 2 (by decide)).trans (cross 1 2 (by decide)).symm))

/-- If two vertices have no neighbors or equalities in M, then
the ordered pair and its reversal agree on every allowed formula. -/
theorem swap_type {M : List ℕ} {a b : ℕ}
    (ha : ∀ m ∈ M, a ≠ m ∧ ¬ radoEdge a m)
    (hb : ∀ m ∈ M, b ≠ m ∧ ¬ radoEdge b m)
    (θ : GraphFormula2) (hθ : paramsIn M θ) :
    evalFormula2 θ (a,b) ↔ evalFormula2 θ (b,a) := by
  induction θ with
  | varEq => exact eq_comm
  | varEdge => exact swap_edge _ _
  | eqParam1 m => exact iff_of_false (ha m hθ).1 (hb m hθ).1
  | eqParam2 m => exact iff_of_false (hb m hθ).1 (ha m hθ).1
  | edgeParam1 m => exact iff_of_false (ha m hθ).2 (hb m hθ).2
  | edgeParam2 m => exact iff_of_false (hb m hθ).2 (ha m hθ).2
  | not φ ih => exact not_congr (ih hθ)
  | and φ ψ ih jh => exact and_congr (ih hθ.1) (jh hθ.2)
  | or φ ψ ih jh => exact or_congr (ih hθ.1) (jh hθ.2)

end RadoWitness
open RadoWitness

theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  refine ⟨swap_edge, fun u => by simp [radoEdge], finite_extension, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Fin.val, ?_⟩
    intro S
    obtain ⟨b, _, h⟩ := realize n (fun j => ∃ i : Fin n, i.val = j ∧ S i = true)
    refine ⟨b, ?_⟩
    intro i
    rw [swap_edge, h i.val i.isLt]
    exact ⟨fun ⟨j, hj, hj'⟩ => Fin.ext hj ▸ hj', fun hi => ⟨i, rfl, hi⟩⟩
  · intro s hs h0 I
    have hd : ∀ a ∈ I.map (fun i => (s i).1), a ∉ I.map (fun i => (s i).2) := by
      intro a ha hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, he⟩ := List.mem_map.mp hb
      exact separated hs h0 i j he.symm
    obtain ⟨x, hA, hB⟩ := finite_extension _ _ hd
    exact ⟨x, fun i hi => ⟨hA _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
      hB _ (List.mem_map.mpr ⟨i, hi, rfl⟩)⟩⟩
  · intro M
    obtain ⟨n, hn⟩ := cutoff M
    obtain ⟨a, hna, ea⟩ := realize n (fun _ => False)
    obtain ⟨b, hab, eb⟩ := realize a (fun _ => False)
    have ha : ∀ m ∈ M, a ≠ m ∧ ¬ radoEdge a m := fun m hm =>
      ⟨ne_of_gt (lt_trans (hn m hm) hna), (ea m (hn m hm)).mp⟩
    have hb : ∀ m ∈ M, b ≠ m ∧ ¬ radoEdge b m := fun m hm =>
      ⟨ne_of_gt (lt_trans (lt_trans (hn m hm) hna) hab), (eb m (lt_trans (hn m hm) hna)).mp⟩
    refine ⟨(a,b), ne_of_lt hab, ?_⟩
    intro θ hθ hd
    exact ⟨(a,b), (b,a), hd, (swap_type ha hb θ hθ).mp hd,
      fun _ h => h.1.2 h.2.1⟩

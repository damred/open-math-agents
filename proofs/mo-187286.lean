import OMAStatements.S_mo_187286
import Mathlib

open OMA.S_mo_187286

/-- Cap the accumulator at the threshold. Only reaching that state accepts. -/
private def capMachine (b : ℕ) (hit : Option (Polynomial ℤ)) : Transducer where
  states := b + 1
  start := ⟨0, Nat.zero_lt_succ b⟩
  step := fun s bit => ⟨min b (2 * s.val + bit.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩
  output := fun s => if b ≤ s.val then hit else none

private theorem cap_run (b : ℕ) (hit : Option (Polynomial ℤ)) (bits : List Bool)
    (x : ℕ) :
    (capMachine b hit).runFrom ⟨min b x, Nat.lt_succ_of_le (min_le_left _ _)⟩ bits =
      (if b ≤ magnitude x bits then hit else none, bits.length) := by
  induction bits generalizing x with
  | nil => simp [Transducer.runFrom, capMachine, magnitude] <;> rfl
  | cons bit tail ih =>
    have h : min b (2 * min b x + bit.toNat) = min b (2 * x + bit.toNat) := by
      by_cases hx : x ≤ b
      · rw [min_eq_right hx]
      · simp only [min_eq_left (show b ≤ x by omega),
          min_eq_left (show b ≤ 2 * b + bit.toNat by omega),
          min_eq_left (show b ≤ 2 * x + bit.toNat by omega)]
    have hstep : (capMachine b hit).step
        ⟨min b x, Nat.lt_succ_of_le (min_le_left _ _)⟩ bit =
        ⟨min b (2 * x + bit.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩ :=
      Fin.ext h
    rw [Transducer.runFrom, hstep, ih]
    rfl

private theorem cap_start (b : ℕ) (hit : Option (Polynomial ℤ)) (bits : List Bool) :
    (capMachine b hit).runFrom (capMachine b hit).start bits =
      (if b ≤ magnitude 0 bits then hit else none, bits.length) := by
  have he : (capMachine b hit).start =
      ⟨min b 0, Nat.lt_succ_of_le (min_le_left _ _)⟩ := by
    apply Fin.ext
    simp [capMachine]
  rw [he, cap_run]

private theorem mono_bound {f g h : (Polynomial ℤ)} {a b : ℕ}
    (hab : a ≤ b) (ha : BoundedWitness f g a h) : BoundedWitness f g b h :=
  ⟨fun i => (ha.1 i).trans hab, ha.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_187286.main := by
  intro f g _
  classical
  by_cases ex : ∃ b : ℕ, ∃ h : (Polynomial ℤ), BoundedWitness f g b h
  · let b := Nat.find ex
    obtain ⟨h, hh⟩ := Nat.find_spec ex
    have threshold (n : ℕ) : (∃ h : (Polynomial ℤ), BoundedWitness f g n h) ↔ b ≤ n :=
      ⟨fun hn => Nat.find_min' ex hn, fun hn => ⟨h, mono_bound hn hh⟩⟩
    refine ⟨capMachine b (some h), fun bits => ?_⟩
    rw [cap_start]
    by_cases hn : b ≤ magnitude 0 bits
    · simp [hn, threshold, mono_bound hn hh]
    · simp [hn, threshold]
  · refine ⟨capMachine 0 none, fun bits => ?_⟩
    rw [cap_start]
    have no (x : Polynomial ℤ) : ¬ BoundedWitness f g (magnitude 0 bits) x :=
      fun hx => ex ⟨_, x, hx⟩
    simp [no]

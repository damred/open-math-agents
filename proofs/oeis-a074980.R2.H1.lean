import OMAReductions.R_oeis_a074980_R2

/-!
OEIS A074980, negative Mordell curves in step H1.
Credit: @damred. This uses the Lebesgue–Mordell descent and the lemmas
`apply_cert` and `bad_of_list` from the merged reduction R2.

Each row below gives x, t, c, D, the prime factors of d, r and q.
The search used c³ + t³ x = D d² and kept rows where the quadratic
factor takes a single residue r modulo 4|tD| on the locally possible
classes of m. The two small tests for n² are separate, so there is no
need to enumerate pairs modulo the full product 8q.
-/

open OMA.R_oeis_a074980_R2

namespace NegativeMordell

private theorem residue {m n x w q : ℕ} (h : m ^ 3 = n ^ 2 + x)
    (hw : w ≡ m [MOD q]) (hq : 0 < q) :
    ∃ j : Fin q, w ^ 3 % q = (j.val ^ 2 + x) % q := by
  refine ⟨⟨n % q, Nat.mod_lt _ hq⟩, ?_⟩
  calc
    w ^ 3 % q = m ^ 3 % q := hw.pow 3
    _ = (n ^ 2 + x) % q := by rw [h]
    _ = ((n % q) ^ 2 + x) % q := ((Nat.mod_modEq n q).symm.pow 2).add_right x

private theorem exclude (x : ℕ) (t c D : ℤ) (ps : List ℕ) (r q : ℕ)
    (hj : jacobiSym (-(t * D)) r = -1)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ jacobiSym (-(t * D)) p ≠ -1)
    (ok : let L := 4 * (-(t * D)).natAbs
          0 < q ∧ L ∣ 8*q ∧ r % 2 = 1 ∧
          c ^ 3 - D * (ps.prod : ℤ) ^ 2 = t ^ 3 * (-(x : ℤ)) ∧
          ∀ i : Fin (8*q),
            (∃ j : Fin 8, i.val ^ 3 % 8 = (j.val ^ 2 + x) % 8) →
            (∃ j : Fin q, i.val ^ 3 % q = (j.val ^ 2 + x) % q) →
            ((t * (i.val : ℤ)) ^ 2 - c * (t * i.val) + c ^ 2) % (L : ℤ) = r) :
    ∀ m n : ℕ, m ^ 3 ≠ n ^ 2 + x := by
  intro m n h
  obtain ⟨hq, hL, hr, hc, hcheck⟩ := ok
  let i : Fin (8*q) := ⟨m % (8*q), Nat.mod_lt _ (by omega)⟩
  have hi : i.val ≡ m [MOD 8*q] := Nat.mod_modEq _ _
  have check := hcheck i
    (residue h (hi.of_dvd (dvd_mul_right 8 q)) (by decide))
    (residue h (hi.of_dvd (dvd_mul_left q 8)) hq)
  have heq : (n : ℤ) ^ 2 = (m : ℤ) ^ 3 + (-(x : ℤ)) := by
    have hm : (m : ℤ) ^ 3 = (n : ℤ) ^ 2 + x := by exact_mod_cast h
    rw [hm, add_neg_cancel_right]
  exact apply_cert heq hc rfl _ rfl (i.val : ℤ)
    (by
      have hm : m % (4 * (-(t * D)).natAbs) = i.val % (4 * (-(t * D)).natAbs) :=
        (hi.of_dvd hL).symm
      exact_mod_cast hm) r check hr hj
    (bad_of_list ps rfl (fun p h => (hp p h).1) (fun p h => (hp p h).2))

end NegativeMordell

open NegativeMordell

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a074980_R2.H1 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude 6 1 (-2) (-2) [] 3 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 10 1 2 2 [3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 14 1 (-2) 6 [] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 34 2 (-5) 3 [7] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 42 2 3 3 [11] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 46 3 2 2 [5, 5] 19 3 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 58 2 (-7) 1 [11] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 62 1 (-4) (-2) [] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 66 1 (-4) 2 [] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 70 1 (-4) 6 [] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 78 1 6 6 [7] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 82 1 (-4) 2 [3] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 86 1 4 6 [5] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 114 7 54 6 [181] 151 63 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 134 2 (-7) 1 [3, 3, 3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 158 1 (-2) 6 [5] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 162 1 36 2 [3, 3, 17] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 166 2 (-11) (-3) [] 7 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 178 1 4 2 [11] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 194 2 11 3 [31] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 206 2 17 1 [3, 3, 3, 3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 210 1 (-6) (-6) [] 7 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 214 1 (-4) 6 [5] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 226 1 (-4) 2 [3, 3] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 230 1 4 6 [7] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 234 1 (-6) 2 [3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 250 3 (-20) (-2) [5, 5] 13 3 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 258 5 2 2 [127] 39 5 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 274 2 (-7) 1 [43] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 302 1 (-2) 6 [7] 19 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 306 1 (-4) 2 [11] 5 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 314 2 (-17) (-1) [7, 7] 3 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 338 2 (-17) (-1) [47] 3 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 358 1 (-4) 6 [7] 13 9 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)
  · exact exclude 378 1 (-6) 2 [3, 3] 7 1 (by norm_num)
      (by norm_num [List.mem_cons, or_imp, forall_and]) (by decide +kernel)

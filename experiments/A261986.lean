import OMAStatements.S_oeis_a261986

namespace A261986
open OMA.S_oeis_a261986

private abbrev Has (n r : Nat) := ∃ c, IsAdditionChain n r c

private theorem attain {n r} (h : Has n r) : Has n (additionChainLength n) :=
  Nat.sInf_mem (s := {r | Has n r}) ⟨r, h⟩

private theorem upper {n r} (h : Has n r) : additionChainLength n ≤ r :=
  Nat.sInf_le (s := {r | Has n r}) h

private theorem double {n r} (h : Has n r) : Has (2*n) (r+1) := by
  obtain ⟨c, h0, hr, hs⟩ := h
  let d := fun i => if i ≤ r then c i else 2*n
  refine ⟨d, by simpa [d] using h0, by simp [d], ?_⟩
  intro i hi hir
  by_cases h : i ≤ r
  · obtain ⟨j,hj,k,hk,e⟩ := hs i hi h
    have hjr : j ≤ r := by omega
    have hkr : k ≤ r := by omega
    exact ⟨j,hj,k,hk,by simpa [d,h,hjr,hkr] using e⟩
  · exact ⟨r,by omega,r,by omega,by simp [d,h,hr,Nat.two_mul]⟩

private theorem grows {n r} (h : Has n r) : n ≤ 2^r := by
  obtain ⟨c,h0,hr,hs⟩ := h
  have bound (i : Nat) : i ≤ r → c i ≤ 2^i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hir
      cases i with
      | zero => simp [h0]
      | succ i =>
        obtain ⟨j,hj,k,hk,e⟩ := hs _ (by omega) hir
        have aux (t : Nat) (ht : t < i+1) : c t ≤ 2^i :=
          Nat.le_trans (ih t ht (by omega))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        rw [e, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add (aux j hj) (aux k hk)
  exact hr ▸ bound r (by omega)

private theorem fromTable (c : Nat → Nat) (n : Nat) (first : c 0 = 1)
    (last : c 31 = n)
    (steps : ∀ i : Fin 31, ∃ j k : Fin (i.val+1),
      c (i.val+1) = c j.val + c k.val) : Has n 31 := by
  refine ⟨c,first,last,?_⟩
  intro t ht hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨j,k,e⟩ := steps ⟨i,by omega⟩
  exact ⟨j.val,j.isLt,k.val,k.isLt,e⟩

private def small : List Nat :=
  [1,2,3,6,9,15,24,39,63,102,204,408,471,942,1884,3768,7536,15072,30144,
   30207,60288,120576,241152,482304,964608,1929216,3858432,7716864,15433728,
   15463935,30927870,30958077]

private def large : List Nat :=
  [1,2,4,5,9,18,36,72,144,288,293,581,1162,1743,2036,3779,7558,15116,30232,
   60464,120928,241856,483712,967424,1934848,3869696,7739392,15478784,30957568,
   61915136,123830272,123832308]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallChain : Has 30958077 31 :=
  fromTable (fun i => small.getD i 0) _ rfl rfl (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem largeChain : Has 123832308 31 :=
  fromTable (fun i => large.getD i 0) _ rfl rfl (by decide)

/-- It suffices to exclude chains of length at most 30 for the smaller endpoint. -/
theorem disproof_of_lower_bound
    (exclude : ∀ r ≤ 30, ¬ ∃ c, IsAdditionChain 30958077 r c) :
    ¬ (type_of% @OMA.S_oeis_a261986.main) := by
  intro claim
  have hu := upper smallChain
  have hl : additionChainLength 30958077 = 31 := by
    by_contra hn
    exact exclude _ (by omega) (attain smallChain)
  have link {n r} (h : Has n r) := upper (double (attain h))
  have u2 := upper largeChain
  have u3 := link largeChain
  have u4 := link (double largeChain)
  have u5 := link (double (double largeChain))
  have u6 := link (double (double (double largeChain)))
  have cap := grows (attain (double (double (double (double largeChain)))))
  have lo : 31 ≤ additionChainLength 1981316928 := by
    change 1981316928 ≤ 2 ^ additionChainLength 1981316928 at cap
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show additionChainLength 1981316928 ≤ 30 by omega)
    omega
  have ne (k : Nat) (hk : 1 < k) := claim 30958077 k (by decide) hk
  have n2 := ne 2 (by decide)
  have n3 := ne 3 (by decide)
  have n4 := ne 4 (by decide)
  have n5 := ne 5 (by decide)
  have n6 := ne 6 (by decide)
  simp only [Nat.reducePow,Nat.reduceMul] at u3 u4 u5 u6 n2 n3 n4 n5 n6
  omega

end A261986

#print axioms A261986.disproof_of_lower_bound


namespace A261986.Search
open OMA.S_oeis_a261986

private def val (c : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: w => a * c w.length + val c w

private def addAt (a i : Nat) : List Nat → List Nat
  | [] => []
  | b :: w => if i = w.length then (b+a)::w else b::addAt a i w

@[simp] private theorem lenAdd (a i) (w : List Nat) :
    (addAt a i w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [addAt]; split <;> simp [ih]

private theorem valAdd (c a i) (w : List Nat) (hi : i < w.length) :
    val c (addAt a i w) = val c w + a*c i := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    simp only [addAt]
    split
    · rename_i h
      simp only [val, Nat.add_mul, h]
      omega
    · rename_i h
      have hh : i < w.length := by simp at hi; omega
      simp only [val, lenAdd, ih hh]
      omega

private def divisor : List Nat → Nat
  | [] => 0
  | a::w => a.gcd (divisor w)

private theorem divVal (c) (w : List Nat) : divisor w ∣ val c w := by
  induction w with
  | nil => exact dvd_refl _
  | cons a w ih =>
    exact Nat.dvd_add ((Nat.gcd_dvd_left ..).trans (Nat.dvd_mul_right ..))
      ((Nat.gcd_dvd_right ..).trans ih)

private def possible (n : Nat) : Nat → List Nat → Bool
  | 0, w => val (fun _ => 1) w == n
  | _+1, [] => false
  | d+1, a::w =>
    if a == 0 then possible n d w else
    let h := val (fun i => 2^i) w
    (n % divisor (a::w) == 0) &&
      (List.range (d+1)).any fun j =>
        n ≤ h+a*(2^j+2^j) && (List.range (j+1)).any fun k =>
          n ≤ h+a*(2^j+2^k) && possible n d (addAt a k (addAt a j w))

private theorem bounded (c w) (hc : ∀ i < List.length w, c i ≤ 2^i) :
    val c w ≤ val (fun i => 2^i) w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hc _ (by simp)))
      (ih (fun i hi => hc i (by simp; omega)))

private theorem accepts {c : Nat → Nat} (h0 : c 0 = 1) {r : Nat}
    (hs : ∀ i, 1 ≤ i → i ≤ r → ∃ j < i, ∃ k < i, c i = c j + c k)
    (hc : ∀ i ≤ r, c i ≤ 2^i)
    (d : Nat) (hd : d ≤ r) (w : List Nat) (hw : w.length = d+1) :
    possible (val c w) d w = true := by
  induction d generalizing w with
  | zero =>
    match w with
    | [a] => simp [possible, val, h0]
    | [] => contradiction
    | _::_::_ => simp at hw
  | succ d ih =>
    obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by intro h; simp [h] at hw)
    simp only [List.length_cons, Nat.succ.injEq] at hw
    have recurse := ih (by omega)
    by_cases hz : a = 0
    · simpa [hz, possible, val] using recurse w hw
    · simp only [possible, beq_iff_eq, hz, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true, List.mem_range]
      refine ⟨Nat.mod_eq_zero_of_dvd (divVal c (a::w)), ?_⟩
      obtain ⟨u,hu,v,hv,he⟩ := hs (d+1) (by omega) hd
      have ordered : ∃ j ≤ d, ∃ k ≤ j, c (d+1) = c j + c k := by
        by_cases h : v ≤ u
        · exact ⟨u,by omega,v,h,he⟩
        · exact ⟨v,by omega,u,by omega,he.trans (Nat.add_comm ..)⟩
      obtain ⟨j,hj,k,hk,e⟩ := ordered
      have eqn : val c (a::w) = val c (addAt a k (addAt a j w)) := by
        rw [valAdd, valAdd, val, hw, e, Nat.mul_add] <;> first | simp [hw]; omega | omega
      have hb := bounded c (addAt a k (addAt a j w))
        (fun i hi => hc i (by simp [hw] at hi; omega))
      rw [←eqn, valAdd, valAdd] at hb <;> try simp [hw] <;> try omega
      have last := recurse (addAt a k (addAt a j w)) (by simp [hw])
      rw [←eqn] at last
      have kj : 2^k ≤ 2^j := Nat.pow_le_pow_right (by decide) hk
      have kj' := Nat.mul_le_mul_left a kj
      refine ⟨j,by omega, ?_, k,by omega, ?_,last⟩ <;> rw [Nat.mul_add] <;> omega

private def initial (r : Nat) := 1 :: List.replicate r 0
private theorem zeroes (c : Nat → Nat) (r : Nat) : val c (List.replicate r 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, val, ih]

theorem test {n r c} (ch : IsAdditionChain n r c) : possible n r (initial r) := by
  obtain ⟨h0,hr,hs⟩ := ch
  have hc (i : Nat) : i ≤ r → c i ≤ 2^i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      cases i with
      | zero => simp [h0]
      | succ i =>
        obtain ⟨j,hj,k,hk,e⟩ := hs _ (by omega) hi
        have aux (t : Nat) (ht : t < i+1) : c t ≤ 2^i :=
          Nat.le_trans (ih t ht (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [e, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add (aux j hj) (aux k hk)
  simpa [initial,val,zeroes,hr] using
    accepts h0 hs hc r (Nat.le_refl _) (initial r) (by simp [initial])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem exclude26 {r : Nat} (hr : r ≤ 26) : ¬ ∃ c, IsAdditionChain 30958077 r c := by
  have small : ∀ i : Fin 27, possible 30958077 i.val (initial i.val) = false := by decide
  rintro ⟨c,h⟩
  have e := small ⟨r,by omega⟩
  simp [test h] at e

end A261986.Search
#print axioms A261986.Search.exclude26

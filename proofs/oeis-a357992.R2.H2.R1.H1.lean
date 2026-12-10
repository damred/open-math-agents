import OMAReductions.R_oeis_a357992_R2_H2_R1

-- Step oeis-a357992.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a357992.R2.H2.R1, which is the
-- statement of step oeis-a357992.R2.H1 (same proof)
-- Credit: @damred
-- H1 := ∀ (a : ℕ → ℕ), IsSeq a → ∀ n p : ℕ, p.Prime → 5 ≤ p →     (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) → p ∣ a (n+4) →     ∃ k ≤ n+7, a k = p

/-!
Write `a (n+3) = r * p` and `a (n+4) = s * p` (`joint_second_form`), with `r`, `s` the
incoming selectors. The second selector `s` is prime: otherwise `s = rad (a (n+2))`, every
prime of `a (n+2)` divides `r`, and both possibilities for `r` (a prime absent from
`a (n+2)`, or `rad (a (n+1))` with the primes of `a (n+1)` contained in those of `a (n+2)`)
give a contradiction with `r ≠ s`. Hence some prime `q ∣ r` does not divide `s * p`, and
`a (n+5)` is a multiple of such a `q`.

* If `p ∤ a (n+5)`, then `p` is eligible at `n+6`. The only other candidates are multiples
  of `s` below `p < s * p`, and these were all used before `a (n+4) = s * p`. So `a (n+6) = p`.
* If `p ∣ a (n+5)`, then `q * p ∣ a (n+5) ≤ q * t` for a prime `t ∈ (p, 2p)` that is still
  unused, so `a (n+5) = q * p`. Next, `s` is the only fresh prime, so `s ∣ a (n+6) ≤ s * t`,
  and `p ∤ a (n+6)` because `a (n+6) ≠ s * p`. Then `p` is eligible at `n+7`. The only other
  candidates are multiples of `q` below `q * p = a (n+5)`, all used earlier. So `a (n+7) = p`.
-/

namespace OMA.H_oeis_a357992_R2_H1

open OMA.S_oeis_a357992 Lag357992

theorem mem_newPrimes {x y q : ℕ} (hx : x ≠ 0) (hq : q.Prime) (hd : q ∣ x) (hn : ¬ q ∣ y) :
    q ∈ newPrimes x y :=
  Finset.mem_filter.mpr ⟨hq.mem_primeFactors hd hx, hn⟩

theorem of_mem_newPrimes {x y q : ℕ} (h : q ∈ newPrimes x y) : q.Prime ∧ q ∣ x ∧ ¬ q ∣ y := by
  obtain ⟨hm, hn⟩ := Finset.mem_filter.mp h
  exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm, hn⟩

theorem dvd_of_dvd_mul_prime {q u p : ℕ} (hq : q.Prime) (hp : p.Prime) (ne : q ≠ p)
    (d : q ∣ u * p) : q ∣ u :=
  (hq.dvd_mul.mp d).resolve_right (fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))

theorem not_mem_empty {x y q : ℕ} (e : newPrimes x y = ∅) (hm : q ∈ newPrimes x y) : False := by
  rw [e] at hm
  simp at hm

end OMA.H_oeis_a357992_R2_H1

open OMA.S_oeis_a357992 Lag357992 OMA.H_oeis_a357992_R2_H1 in
theorem OMA.H_oeis_a357992_R2_H1.main : OMA.R_oeis_a357992_R2.H1 := by
  intro a h n p hp p5 fresh d1 d2
  obtain ⟨y, rs, t, ht, pt, tlt, td0⟩ := joint_second_form h hp fresh d1 d2
  have x := first_factor_form h hp fresh d1
  have R := sel_spec h n
  have S := sel_spec h (n+1)
  generalize hr : (selector_exists h n).choose = r at x R rs
  generalize hs : (selector_exists h (n+1)).choose = s at y S rs
  have rp : ¬ p ∣ r := fun hd => fresh (n+1) (by omega) (hd.trans R.2.2.1)
  have sp : ¬ p ∣ s := fun hd => fresh (n+2) (by omega) (hd.trans S.2.2.1)
  -- the second selector is prime
  have sprime : s.Prime := by
    rcases S.2.2.2.2 with mem | ⟨empty, srad⟩
    · exact (of_mem_newPrimes mem).1
    · exfalso
      have key : ∀ q, q.Prime → q ∣ a (n+2) → q ∣ r := by
        intro q hq hd
        have hq3 : q ∣ a (n+3) := by
          by_contra hn
          exact not_mem_empty empty (mem_newPrimes (pos_term h _).ne' hq hd hn)
        rw [x] at hq3
        exact dvd_of_dvd_mul_prime hq hp (by rintro rfl; exact fresh (n+2) (by omega) hd) hq3
      rcases R.2.2.2.2 with memr | ⟨emptyr, rrad⟩
      · obtain ⟨rpr, _, rnd⟩ := of_mem_newPrimes memr
        have h2 := one_lt_term h (show 0 < n+2 by omega)
        have mq := Nat.minFac_prime (show a (n+2) ≠ 1 by omega)
        have e := (Nat.prime_dvd_prime_iff_eq mq rpr).mp (key _ mq (Nat.minFac_dvd _))
        exact rnd (e ▸ Nat.minFac_dvd _)
      · apply rs
        rw [rrad, srad]
        unfold rad
        congr 1
        ext q
        simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hd, _⟩
          refine ⟨hq, ?_, (pos_term h _).ne'⟩
          by_contra hn
          exact not_mem_empty emptyr (mem_newPrimes (pos_term h _).ne' hq hd hn)
        · rintro ⟨hq, hd, _⟩
          exact ⟨hq, (key q hq hd).trans R.2.2.1, (pos_term h _).ne'⟩
  -- a prime of `r` outside `s * p` divides `a (n+5)`
  obtain ⟨_, _, sel5⟩ : 0 < a (n+5) ∧ (∀ k ≤ n+4, a k ≠ a (n+5)) ∧
      ((∃ q ∈ newPrimes (a (n+3)) (a (n+4)), q ∣ a (n+5)) ∨
        (newPrimes (a (n+3)) (a (n+4)) = ∅ ∧ rad (a (n+3)) ∣ a (n+5))) := (h.2.2.2 (n+2)).1
  obtain ⟨q, hqN, hq5⟩ : ∃ q ∈ newPrimes (a (n+3)) (a (n+4)), q ∣ a (n+5) := by
    rcases sel5 with ok | ⟨empty, _⟩
    · exact ok
    · exfalso
      apply rs
      have allS : ∀ q, q.Prime → q ∣ r → q = s := by
        intro q hq hd
        have hq3 : q ∣ a (n+3) := x ▸ Dvd.dvd.mul_right hd p
        have hq4 : q ∣ a (n+4) := by
          by_contra hn
          exact not_mem_empty empty (mem_newPrimes (pos_term h _).ne' hq hq3 hn)
        rw [y] at hq4
        have qp : q ≠ p := by rintro rfl; exact rp hd
        exact (Nat.prime_dvd_prime_iff_eq hq sprime).mp (dvd_of_dvd_mul_prime hq hp qp hq4)
      have hr1 := R.1
      have ms : r.minFac = s := allS _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd r)
      obtain ⟨u, hu⟩ : s ∣ r := ms ▸ Nat.minFac_dvd r
      by_cases u1 : u = 1
      · rw [hu, u1, mul_one]
      · exfalso
        have mu := allS _ (Nat.minFac_prime u1) ((Nat.minFac_dvd u).trans (Dvd.intro_left s hu.symm))
        have ss : s * s ∣ r := hu ▸ Nat.mul_dvd_mul_left s (mu ▸ Nat.minFac_dvd u)
        exact sprime.one_lt.ne' (Nat.isUnit_iff.mp (R.2.1 s ss))
  obtain ⟨qprime, qd3, qn4⟩ := of_mem_newPrimes hqN
  rw [x] at qd3
  rw [y] at qn4
  have qp : q ≠ p := by rintro rfl; exact qn4 (dvd_mul_left _ _)
  have qr : q ∣ r := dvd_of_dvd_mul_prime qprime hp qp qd3
  have qs : ¬ q ∣ s := fun hd => qn4 (hd.mul_right p)
  have t4 : ¬ t ∣ a (n+4) := by
    rw [y]
    intro hd
    rcases ht.dvd_mul.mp hd with ts | tp
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq ht sprime).mp ts
      exact td0 (n+2) (by omega) S.2.2.1
    · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp tp
      omega
  by_cases p5d : p ∣ a (n+5)
  · -- `a (n+5) = q * p`, then `a (n+6)` is a multiple of `s` only, then `a (n+7) = p`
    have qt4 : ∀ k ≤ n+4, a k ≠ q * t := by
      intro k hk e
      rcases (show k ≤ n+3 ∨ k = n+4 by omega) with k3 | rfl
      · exact td0 k k3 (e ▸ dvd_mul_left t q)
      · exact t4 (e ▸ dvd_mul_left t q)
    have le5 : a (n+5) ≤ q * t :=
      (h.2.2.2 (n+2)).2 ⟨Nat.mul_pos qprime.pos ht.pos, qt4, Or.inl ⟨q, hqN, dvd_mul_right q t⟩⟩
    have e5 : a (n+5) = q * p := by
      obtain ⟨c, hc⟩ : q * p ∣ a (n+5) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes qprime hp).mpr qp) hq5 p5d
      have pos5 := pos_term h (n+5)
      have c0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
      by_cases c1 : c = 1
      · rw [hc, c1, mul_one]
      · exfalso
        have c2 : 2 ≤ c := by omega
        have m1 : q * p * 2 ≤ q * p * c := Nat.mul_le_mul_left _ c2
        have m2 : q * t < q * (2 * p) := Nat.mul_lt_mul_of_pos_left tlt qprime.pos
        nlinarith
    have sN : s ∈ newPrimes (a (n+4)) (a (n+5)) := by
      refine mem_newPrimes (pos_term h _).ne' sprime (y ▸ dvd_mul_right s p) ?_
      rw [e5]
      intro hd
      rcases sprime.dvd_mul.mp hd with sq | spp
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq sprime qprime).mp sq
        exact qs dvd_rfl
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq sprime hp).mp spp
        exact sp dvd_rfl
    have st5 : ∀ k ≤ n+5, a k ≠ s * t := by
      intro k hk e
      rcases (show k ≤ n+3 ∨ k = n+4 ∨ k = n+5 by omega) with k3 | rfl | rfl
      · exact td0 k k3 (e ▸ dvd_mul_left t s)
      · exact t4 (e ▸ dvd_mul_left t s)
      · rw [e5] at e
        have tq : t ∣ q * p := e ▸ dvd_mul_left t s
        rcases ht.dvd_mul.mp tq with tq | tp
        · exact td0 (n+1) (by omega) ((tq.trans qr).trans R.2.2.1)
        · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp tp
          omega
    have le6 : a (n+6) ≤ s * t :=
      (h.2.2.2 (n+3)).2 ⟨Nat.mul_pos sprime.pos ht.pos, st5, Or.inl ⟨s, sN, dvd_mul_right s t⟩⟩
    obtain ⟨_, nov6, sel6⟩ : 0 < a (n+6) ∧ (∀ k ≤ n+5, a k ≠ a (n+6)) ∧
        ((∃ q ∈ newPrimes (a (n+4)) (a (n+5)), q ∣ a (n+6)) ∨
          (newPrimes (a (n+4)) (a (n+5)) = ∅ ∧ rad (a (n+4)) ∣ a (n+6))) := (h.2.2.2 (n+3)).1
    have s6 : s ∣ a (n+6) := by
      rcases sel6 with ⟨q', hq'N, hq'd⟩ | ⟨empty, _⟩
      · obtain ⟨q'prime, q'd, q'n⟩ := of_mem_newPrimes hq'N
        rw [y] at q'd
        rw [e5] at q'n
        rcases q'prime.dvd_mul.mp q'd with q's | q'p
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq q'prime sprime).mp q's
          exact hq'd
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq q'prime hp).mp q'p
          exact absurd (dvd_mul_left _ _) q'n
      · exact (not_mem_empty empty sN).elim
    have p6 : ¬ p ∣ a (n+6) := by
      intro hd
      obtain ⟨c, hc⟩ : s * p ∣ a (n+6) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.coprime_primes sprime hp).mpr (by rintro rfl; exact sp dvd_rfl)) s6 hd
      have pos6 := pos_term h (n+6)
      have c0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
      by_cases c1 : c = 1
      · apply nov6 (n+4) (by omega)
        rw [y, hc, c1, mul_one]
      · have c2 : 2 ≤ c := by omega
        have m1 : s * p * 2 ≤ s * p * c := Nat.mul_le_mul_left _ c2
        have m2 : s * t < s * (2 * p) := Nat.mul_lt_mul_of_pos_left tlt sprime.pos
        nlinarith
    refine ⟨n+7, le_refl _, ?_⟩
    have pN7 : p ∈ newPrimes (a (n+5)) (a (n+6)) :=
      mem_newPrimes (pos_term h _).ne' hp (e5 ▸ dvd_mul_left p q) p6
    have novp : ∀ k ≤ n+6, a k ≠ p := by
      intro k hk e
      rcases (show k ≤ n+2 ∨ k = n+3 ∨ k = n+4 ∨ k = n+5 ∨ k = n+6 by omega)
        with k2 | rfl | rfl | rfl | rfl
      · exact fresh k k2 (e ▸ dvd_refl p)
      · rw [x] at e
        nlinarith [R.1, hp.pos]
      · rw [y] at e
        nlinarith [sprime.one_lt, hp.pos]
      · rw [e5] at e
        nlinarith [qprime.one_lt, hp.pos]
      · exact p6 (e ▸ dvd_refl p)
    have le7 : a (n+7) ≤ p := (h.2.2.2 (n+4)).2 ⟨hp.pos, novp, Or.inl ⟨p, pN7, dvd_refl p⟩⟩
    obtain ⟨_, nov7, sel7⟩ : 0 < a (n+7) ∧ (∀ k ≤ n+6, a k ≠ a (n+7)) ∧
        ((∃ q ∈ newPrimes (a (n+5)) (a (n+6)), q ∣ a (n+7)) ∨
          (newPrimes (a (n+5)) (a (n+6)) = ∅ ∧ rad (a (n+5)) ∣ a (n+7))) := (h.2.2.2 (n+4)).1
    rcases sel7 with ⟨q', hq'N, hq'd⟩ | ⟨empty, _⟩
    · obtain ⟨q'prime, q'd, _⟩ := of_mem_newPrimes hq'N
      rw [e5] at q'd
      rcases q'prime.dvd_mul.mp q'd with q'q | q'p
      · exfalso
        obtain rfl := (Nat.prime_dvd_prime_iff_eq q'prime qprime).mp q'q
        have lt : a (n+7) < a (n+5) := by
          rw [e5]
          nlinarith [q'prime.two_le, hp.pos]
        obtain ⟨k, hk, ek⟩ := smaller_seen (n := n+2) h (Or.inl hqN) (pos_term h _) hq'd lt
        exact nov7 k (by omega) ek
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq q'prime hp).mp q'p
        exact le_antisymm le7 (Nat.le_of_dvd (pos_term h _) hq'd)
    · exact (not_mem_empty empty pN7).elim
  · -- `p` is eligible at `n+6`
    refine ⟨n+6, by omega, ?_⟩
    have pN : p ∈ newPrimes (a (n+4)) (a (n+5)) :=
      mem_newPrimes (pos_term h _).ne' hp (y ▸ dvd_mul_left p s) p5d
    have novp : ∀ k ≤ n+5, a k ≠ p := by
      intro k hk e
      rcases (show k ≤ n+2 ∨ k = n+3 ∨ k = n+4 ∨ k = n+5 by omega) with k2 | rfl | rfl | rfl
      · exact fresh k k2 (e ▸ dvd_refl p)
      · rw [x] at e
        nlinarith [R.1, hp.pos]
      · rw [y] at e
        nlinarith [sprime.one_lt, hp.pos]
      · exact p5d (e ▸ dvd_refl p)
    have le6 : a (n+6) ≤ p := (h.2.2.2 (n+3)).2 ⟨hp.pos, novp, Or.inl ⟨p, pN, dvd_refl p⟩⟩
    obtain ⟨_, nov6, sel6⟩ : 0 < a (n+6) ∧ (∀ k ≤ n+5, a k ≠ a (n+6)) ∧
        ((∃ q ∈ newPrimes (a (n+4)) (a (n+5)), q ∣ a (n+6)) ∨
          (newPrimes (a (n+4)) (a (n+5)) = ∅ ∧ rad (a (n+4)) ∣ a (n+6))) := (h.2.2.2 (n+3)).1
    rcases sel6 with ⟨q', hq'N, hq'd⟩ | ⟨empty, _⟩
    · obtain ⟨q'prime, q'd, _⟩ := of_mem_newPrimes hq'N
      rw [y] at q'd
      rcases q'prime.dvd_mul.mp q'd with q's | q'p
      · exfalso
        obtain rfl := (Nat.prime_dvd_prime_iff_eq q'prime sprime).mp q's
        have lt : a (n+6) < a (n+4) := by
          rw [y]
          nlinarith [q'prime.two_le, hp.pos]
        obtain ⟨k, hk, ek⟩ := smaller_seen (n := n+1) h S.2.2.2.2 (pos_term h _) hq'd lt
        exact nov6 k (by omega) ek
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq q'prime hp).mp q'p
        exact le_antisymm le6 (Nat.le_of_dvd (pos_term h _) hq'd)
    · exact (not_mem_empty empty pN).elim

theorem OMA.solution : OMA.R_oeis_a357992_R2_H2_R1.H1 := OMA.H_oeis_a357992_R2_H1.main

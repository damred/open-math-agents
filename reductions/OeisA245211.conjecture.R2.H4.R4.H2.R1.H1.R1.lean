import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4_H2_R1
import Mathlib

/-!
For the unique exponent e that is 2 modulo 4, let U be the product of the
other divisor-count factors. At a fixed point, the exact 2-adic order of
U - 1 equals that of e/2 + 1. In particular U cannot be one.

In the exponent-six branch, rule out the cofactor products 5, 21, 69 and
the entire two-prime family q^6 r^(4*k) whenever 7*k+2 is a power of three.
The residual cases split by prime count for exponent six, and include
a separate case for larger exceptional exponents.

The local weighted-sum calculation is adapted from project PR #231022.
-/

-- Credit: @damred
namespace OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1

open OMA.R_OeisA245211_conjecture_R2_H4_R4 (W_pos master_prod v2_prod_finset card_prod T_eq_a_add T_mul_coprime T_prime_pow W_odd_iff)
open scoped BigOperators

private def pairedSum (p n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (p^2)^i * (p + 2*i*(p+1))

private theorem paired_sum_weighted (p m : ℕ) :
    pairedSum p (m+1) = p * ∑ j ∈ Finset.range (2*m+1), p^j * (j+1) := by
  induction m with
  | zero => simp [pairedSum]
  | succ m ih =>
    have hfirst : p * p^(2*m+1) = (p^2)^(m+1) := by
      rw [mul_comm, ← pow_succ, ← pow_mul]
      congr 1
    have hsecond : p * p^(2*m+2) = (p^2)^(m+1)*p := by
      rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ, ← mul_assoc, hfirst]
    have hPair : (p^2)^(m+1)*(p + 2*(m+1)*(p+1)) =
        p * (p^(2*m+1)*(2*m+2) + p^(2*m+2)*(2*m+3)) := by
      conv_rhs => rw [mul_add]
      rw [← mul_assoc p (p^(2*m+1)), ← mul_assoc p (p^(2*m+2)), hfirst, hsecond]
      ring
    calc
      pairedSum p (m+1+1) = pairedSum p (m+1) + (p^2)^(m+1) * (p + 2*(m+1)*(p+1)) := by
        exact Finset.sum_range_succ _ _
      _ = p * ∑ j ∈ Finset.range (2*(m+1)+1), p^j * (j+1) := by
        rw [ih, hPair]
        conv_rhs =>
          rw [show 2*(m+1)+1 = ((2*m+1)+1)+1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        rw [show (2*m+1)+1+1 = 2*m+3 by omega, show (2*m+1)+1 = 2*m+2 by omega]
        ring

private theorem paired_sum_double (p n : ℕ) :
    pairedSum p (2*n) = (1 + (p^2)^n) * pairedSum p n +
      2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
  rw [show 2*n = n+n by omega, pairedSum, Finset.sum_range_add]
  have hpart :
      (∑ j ∈ Finset.range n, (p^2)^(n+j) * (p + 2*(n+j)*(p+1))) =
        (p^2)^n * pairedSum p n + 2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
    calc
      _ = ∑ j ∈ Finset.range n, ((p^2)^n * ((p^2)^j * (p + 2*j*(p+1))) +
          (2*n*(p+1)*(p^2)^n) * (p^2)^j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, pairedSum]
  rw [hpart]
  change pairedSum p n + ((p^2)^n * pairedSum p n + _) = _
  ring

private theorem odd_square_congr {p : ℕ} (hp : Odd p) : p^2 ≡ 1 [MOD 4] := by
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hp
    omega
  rw [Nat.ModEq, pow_two, Nat.mul_mod p p 4]
  rcases hpmod with h | h <;> norm_num [h]

private theorem paired_sum_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    pairedSum p n ≡ p * n [MOD 2] := by
  have hp1 : p ≡ 1 [MOD 2] := by
    simpa [Nat.ModEq] using Nat.odd_iff.mp hp
  induction n with
  | zero => simp [pairedSum, Nat.ModEq]
  | succ n ih =>
    rw [pairedSum, Finset.sum_range_succ, ← pairedSum]
    conv_rhs => rw [Nat.mul_succ]
    apply ih.add
    have hpow : (p^2)^n ≡ 1 [MOD 2] := by simpa using (hp1.pow 2).pow n
    have ht : p + 2*n*(p+1) ≡ p [MOD 2] := by
      rw [show 2*n*(p+1) = 2*(n*(p+1)) by ring, Nat.ModEq]
      omega
    simpa only [one_mul] using hpow.mul ht

private theorem paired_sum_mod_pow {p : ℕ} (hp : Odd p) (k n : ℕ) :
    pairedSum p (2^k*n) ≡ p*(2^k*n) [MOD 2^(k+1)] := by
  induction k with
  | zero => simpa using paired_sum_mod_two hp n
  | succ k ih =>
    let N := 2^k*n
    have hN : 2^k ∣ p*N := by
      refine ⟨p*n, ?_⟩
      dsimp [N]
      ring
    have hdiv : 2^k ∣ pairedSum p N :=
      (ih.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr hN
    have hm : (2 : ℕ)^(k+2) = 4*2^k := by
      rw [pow_add]
      ring
    have hq : 1 + (p^2)^N ≡ 2 [MOD 4] := by
      simpa using (show (1 : ℕ) ≡ 1 [MOD 4] from .rfl).add
        (by simpa using (odd_square_congr hp).pow N : (p^2)^N ≡ 1 [MOD 4])
    have hmove : (1 + (p^2)^N)*pairedSum p N ≡ 2*pairedSum p N [MOD 2^(k+2)] := by
      obtain ⟨a, ha⟩ := hdiv
      rw [ha, hm]
      simpa only [mul_assoc] using (hq.mul_right' (2^k)).mul_right a
    have herr : 2*N*(p+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j) ≡
        0 [MOD 2^(k+2)] := by
      obtain ⟨u, hu⟩ := hp
      apply Nat.modEq_zero_iff_dvd.mpr
      refine ⟨n*(u+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j), ?_⟩
      rw [hm, show p+1 = 2*(u+1) by omega]
      change 2*(2^k*n)*(2*(u+1))*(p^2)^N * _ = _
      ring
    have hLift : 2*pairedSum p N ≡ 2*(p*N) [MOD 2^(k+2)] := by
      rw [show (2 : ℕ)^(k+2) = 2*2^(k+1) by rw [show k+2=k+1+1 by omega, pow_succ']]
      exact ih.mul_left' 2
    have hinput : 2^(k+1)*n = 2*N := by dsimp [N]; rw [pow_succ']; ring
    change pairedSum p (2^(k+1)*n) ≡ p*(2^(k+1)*n) [MOD 2^(k+2)]
    rw [hinput, paired_sum_double]
    simpa only [add_zero, mul_left_comm p 2 N] using (hmove.add herr).trans hLift

/-- The valuation of the even-degree weighted sum depends only on the degree. -/
theorem weighted_even_v2 {p : ℕ} (hp : Odd p) (m : ℕ) :
    padicValNat 2 (∑ j ∈ Finset.range (2*m+1), p^j*(j+1)) =
      padicValNat 2 (m+1) := by
  let k := padicValNat 2 (m+1)
  have hk : 2^k ∣ m+1 :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl
  obtain ⟨u, hu⟩ := hk
  let W := ∑ j ∈ Finset.range (2*m+1), p^j*(j+1)
  have hW : W ≠ 0 := (W_pos p (2*m)).ne'
  have he := paired_sum_mod_pow hp k u
  rw [← hu, paired_sum_weighted] at he
  have hcop : ((2 : ℕ)^(k+1)).Coprime p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr hp.not_two_dvd_nat).pow_left _
  have hmod : W ≡ m+1 [MOD 2^(k+1)] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one he
  have hlow : k ≤ padicValNat 2 W :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mp
      ((hmod.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr
        ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl))
  have hupper : ¬ k+1 ≤ padicValNat 2 W := by
    intro ht
    have hd := (hmod.dvd_iff dvd_rfl).mp
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mpr ht)
    exact Nat.not_succ_le_self k
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mp hd)
  have hle : padicValNat 2 W ≤ k :=
    Nat.le_of_not_gt (fun h => hupper (Nat.succ_le_of_lt h))
  exact le_antisymm hle hlow

/-- The divisor-count factor contributed by the primes other than q. -/
private def cofactor (n q : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)

private theorem tau_split {n q : ℕ} (hn : 0 < n) (hq : q ∈ n.primeFactors) :
    n.divisors.card = (n.factorization q + 1) * cofactor n q := by
  classical
  have hcop : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, a ≠ b →
      (a^n.factorization a).Coprime (b^n.factorization b) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have hp := Nat.prod_primeFactors_pow_factorization hn.ne'
  have ht : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
    conv_lhs => rw [hp]
    rw [card_prod _ _ hcop]
    exact Finset.prod_congr rfl fun p h => by
      rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors h), Finset.card_map,
        Finset.card_range]
  rw [ht, cofactor, ← Finset.mul_prod_erase _ _ hq]

private theorem w_order_even {p e : ℕ} (hp : Odd p) (he : 2 ∣ e) :
    padicValNat 2 (∑ j ∈ Finset.range (e+1), p^j*(j+1)) =
      padicValNat 2 (e/2+1) := by
  have h : 2*(e/2) = e := by omega
  simpa only [h] using weighted_even_v2 hp (e/2)

/-- The single contributing exponent determines the 2-adic order of
the divisor count plus one. -/
private theorem tau_order {n q : ℕ} (hn : 0 < n) (hodd : Odd n)
    (he : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p)
    (hq : n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q})
    (hfix : OeisA245211.a n = n) :
    padicValNat 2 (n.divisors.card + 1) = padicValNat 2 (n.factorization q/2+1) := by
  classical
  have hqmem : q ∈ n.primeFactors := by
    have h : q ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) := by rw [hq]; simp
    exact (Finset.mem_filter.mp h).1
  let F (p : ℕ) := ∑ j ∈ Finset.range (n.factorization p+1), p^j*(j+1)
  have heq : (∏ p ∈ n.primeFactors, F p) = n*(n.divisors.card+1) :=
    master_prod n hn hfix
  have hv := congrArg (padicValNat 2) heq
  rw [v2_prod_finset n.primeFactors F (fun p _ => (W_pos p (n.factorization p)).ne'),
    padicValNat.mul hn.ne' (Nat.succ_ne_zero _),
    padicValNat.eq_zero_of_not_dvd hodd.not_two_dvd_nat, zero_add] at hv
  have local_eq (p : ℕ) (hp : p ∈ n.primeFactors) :
      padicValNat 2 (F p) = padicValNat 2 (n.factorization p/2+1) :=
    w_order_even (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) (he p hp)
  have hz (p : ℕ) (hp : p ∈ n.primeFactors.erase q) : padicValNat 2 (F p) = 0 := by
    obtain ⟨hpq, hpm⟩ := Finset.mem_erase.mp hp
    have hf : n.factorization p % 4 ≠ 2 := by
      intro h
      have hh : p ∈ n.primeFactors.filter (fun r => n.factorization r % 4 = 2) :=
        Finset.mem_filter.mpr ⟨hpm, h⟩
      rw [hq] at hh
      exact hpq (Finset.mem_singleton.mp hh)
    have hodd' : Odd (n.factorization p/2+1) := by
      have h := he p hpm
      refine ⟨n.factorization p/4, ?_⟩
      omega
    rw [local_eq p hpm, padicValNat.eq_zero_of_not_dvd hodd'.not_two_dvd_nat]
  rw [← Finset.add_sum_erase _ _ hqmem, Finset.sum_eq_zero hz, add_zero, local_eq q hqmem] at hv
  exact hv.symm

/-- At every odd fixed point with exactly one exponent 2 mod 4, the
other divisor-count factors are constrained at the exact same power of two. -/
theorem cofactor_order {n q : ℕ} (hn : 0 < n) (hodd : Odd n)
    (he : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p)
    (hq : n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q})
    (hfix : OeisA245211.a n = n) :
    1 < cofactor n q ∧
      padicValNat 2 (cofactor n q - 1) = padicValNat 2 (n.factorization q/2+1) := by
  classical
  let t := padicValNat 2 (n.factorization q/2+1)
  let A := n.divisors.card + 1
  let U := cofactor n q
  have Upos : 0 < U := Finset.prod_pos (fun _ _ => by omega)
  have hqmem : q ∈ n.primeFactors := by
    have h : q ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) := by rw [hq]; simp
    exact (Finset.mem_filter.mp h).1
  have hA : padicValNat 2 A = t := tau_order hn hodd he hq hfix
  have hs : A + (U - 1) = (n.factorization q + 2)*U := by
    change n.divisors.card + 1 + (U-1) = _
    rw [tau_split hn hqmem]
    change (n.factorization q+1)*U+1+(U-1) = _
    rw [add_assoc, show 1+(U-1)=U by omega]
    ring
  have hd : 2^(t+1) ∣ A+(U-1) := by
    have hh := he q hqmem
    have hq' : n.factorization q+2 = 2*(n.factorization q/2+1) := by omega
    rw [hs, hq', pow_succ']
    apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl 2)
      (pow_padicValNat_dvd (p := 2) (n := n.factorization q/2+1))
  have hAnot : ¬2^(t+1) ∣ A := by
    rw [padicValNat_dvd_iff_le (by dsimp [A]; omega), hA]
    omega
  have hU : 1 < U := by
    by_contra! h
    exact hAnot (by simpa [show U-1=0 by omega] using hd)
  have hBnot : ¬2^(t+1) ∣ U-1 := by
    intro h
    exact hAnot ((Nat.dvd_add_iff_left h).mpr hd)
  have hAlow : 2^t ∣ A := by
    rw [padicValNat_dvd_iff_le (by dsimp [A]; omega), hA]
  have hBlow : 2^t ∣ U-1 :=
    (Nat.dvd_add_iff_right hAlow).mpr ((pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hd)
  refine ⟨hU, ?_⟩
  have hne : U-1 ≠ 0 := by omega
  rw [padicValNat_dvd_iff_le hne] at hBnot hBlow
  change padicValNat 2 (U-1) = t
  omega

private def W (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e+1), p^j*(j+1)

private theorem w_prime_coprime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p.Coprime (W p e) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  unfold W at hd
  rw [Finset.sum_range_succ'] at hd
  simp only [pow_zero, zero_add, mul_one] at hd
  have hs : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) * (i + 1 + 1) := by
    apply Finset.dvd_sum
    intro i hi
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hs).mpr hd)

private theorem w_six_cast (m q : ℕ) :
    (W q 6 : ZMod m) = ∑ j ∈ Finset.range 7, (q : ZMod m)^j * (j+1) := by
  simp only [W, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

private theorem w_six_no_three (q : ℕ) : ¬ 3 ∣ W q 6 := by
  have h : ∀ x : ZMod 3, (∑ j ∈ Finset.range 7, x ^ j * (j+1)) ≠ 0 := by
    decide +kernel
  intro hd
  exact h q ((w_six_cast 3 q).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))

private theorem w_six_no_eleven (q : ℕ) : ¬ 11 ∣ W q 6 := by
  have h : ∀ x : ZMod 11, (∑ j ∈ Finset.range 7, x ^ j * (j+1)) ≠ 0 := by
    decide +kernel
  intro hd
  exact h q ((w_six_cast 11 q).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))

private theorem w_six_no_thirtyseven (q : ℕ) : ¬ 37 ∣ W q 6 := by
  have h : ∀ x : ZMod 37, (∑ j ∈ Finset.range 7, x ^ j * (j+1)) ≠ 0 := by
    decide +kernel
  intro hd
  exact h q ((w_six_cast 37 q).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))

private theorem w_even_mod_four {r : ℕ} (hr : Odd r) (m : ℕ) :
    (W r (2*m) : ZMod 4) = (m : ZMod 4) + 1 := by
  have hr2 : (r : ZMod 4)^2 = 1 := by
    have hh := Nat.odd_iff.mp hr
    have hcases : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rw [← ZMod.natCast_mod r 4]
    rcases hcases with h | h <;> rw [h] <;> decide
  have htwice : (2 : ZMod 4) * (r : ZMod 4) = 2 := by
    obtain ⟨a, ha⟩ := hr
    rw [ha]
    push_cast
    ring_nf
    rw [show (4 : ZMod 4) = 0 by decide, mul_zero, add_zero]
  have hp (j : ℕ) : (r : ZMod 4)^(2*j) = 1 := by rw [pow_mul, hr2, one_pow]
  induction m with
  | zero => simp [W]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, W,
      show 2*m+2+1 = (2*m+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    rw [← W, ih, pow_succ _ (2*m), hp, one_mul,
      pow_succ _ (2*m+1), pow_succ _ (2*m), hp, one_mul, ← pow_two, hr2]
    have hterm : (r : ZMod 4) * (2*(m : ZMod 4)+1+1) =
        2*(m : ZMod 4)+2 := by
      calc
        _ = (2 * (r : ZMod 4))*((m : ZMod 4)+1) := by ring
        _ = _ := by rw [htwice]; ring
    push_cast
    rw [hterm]
    ring_nf
    rw [show (6 : ZMod 4) = 2 by decide, show (5 : ZMod 4) = 1 by decide, mul_one]

private theorem three_pow_order (t : ℕ) (h : 3^t % 7 = 2) : Even t := by
  have hh : (3^t : ℕ) ≡ 2 [MOD 7] := h
  have hc : (3^t : ℕ)^3 ≡ 1 [MOD 7] := by
    simpa using (hh.pow 3).trans (show (2 : ℕ)^3 ≡ 1 [MOD 7] by decide)
  rw [← pow_mul, Nat.mul_comm t 3, pow_mul] at hc
  have h6 : (3 : ℕ)^3 ≡ 6 [MOD 7] := by decide
  have ht := (h6.pow t).symm.trans hc
  by_contra ht'
  have htodd : Odd t := Nat.not_even_iff_odd.mp ht'
  obtain ⟨a, ha⟩ := htodd
  rw [ha, pow_succ, pow_mul] at ht
  have h36 : (6 : ℕ)^2 ≡ 1 [MOD 7] := by decide
  have hbad : 6 ≡ 1 [MOD 7] := by
    have hb := ((h36.pow a).mul (Nat.ModEq.refl 6)).symm.trans ht
    simpa using hb
  exact (by decide : ¬ 6 ≡ 1 [MOD 7]) hbad

private theorem three_pow_four (t : ℕ) (ht : Even t) :
    (3 : ZMod 4)^t = 1 := by
  obtain ⟨a, ha⟩ := ht
  rw [ha, ← two_mul, pow_mul, show (3 : ZMod 4)^2 = 1 by decide, one_pow]

/-- If the odd part of the target multiplier is one mod four and
coprime to the exponent-six factor, the two local factors cannot multiply
to the fixed-point identity. -/
private theorem six_two_prime_ne_of_coprime {q r k : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hqo : Odd q) (hro : Odd r)
    (hD : (7*k+2) % 4 = 1) (hcop : (W q 6).Coprime (7*k+2)) :
    OeisA245211.a (q^6 * r^(4*k)) ≠ q^6 * r^(4*k) := by
  intro hf
  let Q := q^6
  let R := r^(4*k)
  have hc : Q.Coprime R := ((Nat.coprime_primes hq hr).mpr hqr).pow _ _
  have hQ : 0 < Q := pow_pos hq.pos _
  have hR : 0 < R := pow_pos hr.pos _
  have hqp : Q.Coprime (W q 6) := (w_prime_coprime hq 6).pow_left 6
  have hrp : R.Coprime (W r (4*k)) := (w_prime_coprime hr (4*k)).pow_left _
  have hcard : (Q*R).divisors.card = 7*(4*k+1) := by
    rw [Nat.Coprime.card_divisors_mul hc]
    simp [Q, R, Nat.divisors_prime_pow hq, Nat.divisors_prime_pow hr]
  have hw : W q 6 * W r (4*k) = Q*R*(4*(7*k+2)) := by
    have ht := T_eq_a_add (Q*R) (Nat.mul_pos hQ hR)
    change OeisA245211.a (Q*R) = Q*R at hf
    rw [hf, T_mul_coprime _ _ hc, T_prime_pow _ _ hq, T_prime_pow _ _ hr, hcard] at ht
    change W q 6 * W r (4*k) = Q*R + Q*R*(7*(4*k+1)) at ht
    nlinarith only [ht]
  have hRdvd : R ∣ W q 6 := by
    apply hrp.dvd_of_dvd_mul_right
    rw [hw]
    exact ⟨Q*(4*(7*k+2)), by ring⟩
  have hQdvd : Q ∣ W r (4*k) := by
    apply hqp.dvd_of_dvd_mul_left
    rw [hw]
    exact ⟨R*(4*(7*k+2)), by ring⟩
  obtain ⟨x, hx⟩ := hRdvd
  obtain ⟨y, hy⟩ := hQdvd
  have hxy : x*y = 4*(7*k+2) := by
    rw [hx, hy, show (R*x)*(Q*y) = (Q*R)*(x*y) by ring] at hw
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hQ hR) hw
  have hxD : x.Coprime (7*k+2) := hcop.of_dvd_left ⟨R, by rw [hx]; ring⟩
  have hxd : x ∣ 4 := hxD.dvd_of_dvd_mul_right ⟨y, hxy.symm⟩
  have hko : Odd k := by
    apply Nat.odd_iff.mpr
    omega
  have hwr4 : (W r (4*k) : ZMod 4) = 3 := by
    have hm : (W r (4*k) : ZMod 4) = (2*k : ℕ) + 1 := by
      simpa only [show 2*(2*k) = 4*k by omega] using w_even_mod_four hro (2*k)
    obtain ⟨a, ha⟩ := hko
    rw [hm, ha]
    push_cast
    ring_nf
    rw [show (4 : ZMod 4) = 0 by decide, mul_zero, add_zero]
  have hyo : Odd y := by
    have hwodd : Odd (W r (4*k)) := (W_odd_iff r (4*k) hro).mpr (Or.inl (by omega))
    rw [hy] at hwodd
    exact (Nat.odd_mul.mp hwodd).2
  have hx4 : 4 ∣ x := by
    have hc4 : Nat.Coprime 4 y := by
      have hh := ((show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr hyo.not_two_dvd_nat).pow_left 2
      simpa using hh
    exact hc4.dvd_of_dvd_mul_right ⟨(7*k+2), hxy⟩
  have hx4eq : x = 4 := Nat.dvd_antisymm hxd hx4
  have hy3 : y = (7*k+2) := by rw [hx4eq] at hxy; omega
  have hQmod : (Q : ZMod 4) = 1 := by
    have hsq : (q : ZMod 4)^2 = 1 := by
      have hqo' := Nat.odd_iff.mp hqo
      have hc : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rw [← ZMod.natCast_mod q 4]
      rcases hc with h | h <;> rw [h] <;> decide
    simp only [Q, Nat.cast_pow]
    rw [show (6 : ℕ) = 2*3 by decide, pow_mul, hsq, one_pow]
  have hDcast : ((7*k+2 : ℕ) : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod (7*k+2) 4, hD, Nat.cast_one]
  rw [hy, Nat.cast_mul, hQmod, one_mul, hy3, hDcast] at hwr4
  exact (by decide : (1 : ZMod 4) ≠ 3) hwr4

/-- An unbounded family in the exponent-six branch. -/
theorem six_two_prime_ne {q r k t : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hqo : Odd q) (hro : Odd r) (hD : 7*k+2 = 3^t) :
    OeisA245211.a (q^6 * r^(4*k)) ≠ q^6 * r^(4*k) := by
  have ht : Even t := three_pow_order t (by rw [← hD]; omega)
  apply six_two_prime_ne_of_coprime hq hr hqr hqo hro
  · rw [hD]
    have hm : ((3^t : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using three_pow_four t ht
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff _ _ _).mp hm
  · rw [hD]
    exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (w_six_no_three q)).symm.pow_right t

private theorem find_profile {n q U : ℕ} (hn : 0 < n)
    (hq : q ∈ n.primeFactors) (heq : n.factorization q = 6)
    (he : ∀ p ∈ n.primeFactors.erase q, n.factorization p % 4 = 0)
    (hU : (∏ r ∈ n.primeFactors.erase q, (n.factorization r + 1)) = U)
    (hUp : 1 < U)
    (hindec : ∀ d : ℕ, 1 < d → d ∣ U → d % 4 = 1 → d = U) :
    ∃ r : ℕ, r ∈ n.primeFactors.erase q ∧ n = q^6 * r^(U-1) := by
  classical
  let s := n.primeFactors.erase q
  have hs : s.Nonempty := by
    by_contra hnil
    have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnil
    change (∏ r ∈ s, (n.factorization r + 1)) = U at hU
    rw [hz, Finset.prod_empty] at hU
    omega
  obtain ⟨r, hr⟩ := hs
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  have hsplit : (n.factorization r + 1) *
      (∏ p ∈ s.erase r, (n.factorization p + 1)) = U := by
    rw [Finset.mul_prod_erase s (fun p => n.factorization p + 1) hr]
    exact hU
  have hrU : n.factorization r + 1 = U := by
    have hrpos := hpos r (Finset.mem_of_mem_erase hr)
    have hmod := he r hr
    exact hindec _ (by omega) ⟨_, hsplit.symm⟩ (by omega)
  have hrem : (∏ p ∈ s.erase r, (n.factorization p + 1)) = 1 := by
    rw [hrU] at hsplit
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < U)
      (hsplit.trans (Nat.mul_one U).symm)
  have hno : s.erase r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpp := hpos p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hpd : n.factorization p + 1 ∣ 1 := by
      have hd := Finset.dvd_prod_of_mem (fun p => n.factorization p + 1) hp
      rwa [hrem] at hd
    have := Nat.dvd_one.mp hpd
    omega
  refine ⟨r, hr, ?_⟩
  have hf := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [← Finset.mul_prod_erase _ _ hq] at hf
  change n = q^(n.factorization q) * ∏ p ∈ s, p^(n.factorization p) at hf
  rw [← Finset.mul_prod_erase _ _ hr, hno, Finset.prod_empty, mul_one, heq,
    show n.factorization r = U-1 by omega] at hf
  exact hf

private theorem small_profile_indec (U d : ℕ) (hU : U = 5 ∨ U = 21 ∨ U = 69)
    (hd : 1 < d) (hdvd : d ∣ U) (hmod : d % 4 = 1) : d = U := by
  have hle : d ≤ U := Nat.le_of_dvd (by omega) hdvd
  rcases hU with h | h | h <;> subst U <;> interval_cases d <;> (revert hmod hdvd; decide)

/-- The smallest surviving exponent, retaining the exact cofactor restriction. -/
private def ExponentSix : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      n.factorization q = 6 → 1 < cofactor n q →
      padicValNat 2 (cofactor n q - 1) = 2 → OeisA245211.a n ≠ n

/-- The remaining two-prime case. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      n.factorization q = 6 → (n.primeFactors.erase q).card = 1 →
      let U := ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)
      5 < U → U ≠ 21 → U ≠ 69 → padicValNat 2 (U - 1) = 2 →
      (∀ r ∈ n.primeFactors.erase q, ∀ k t : ℕ, 7*k+2 = 3^t → n ≠ q^6*r^(4*k)) →
      OeisA245211.a n ≠ n

/-- Larger surviving exponents, retaining the exact cofactor restriction. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      14 ≤ n.factorization q → n.factorization q % 8 = 6 → 1 < cofactor n q →
      padicValNat 2 (cofactor n q - 1) = padicValNat 2 (n.factorization q/2+1) →
      OeisA245211.a n ≠ n

/-- The case with at least two other primes, giving a cofactor at least 25. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      n.factorization q = 6 → 2 ≤ (n.primeFactors.erase q).card →
      let U := ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)
      25 ≤ U → U ≠ 69 → padicValNat 2 (U - 1) = 2 → OeisA245211.a n ≠ n

theorem split_unique : ExponentSix → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1.H1 := by
  intro small large n hn ho hns he q hq hmod hfix
  obtain ⟨hU, ht⟩ := cofactor_order hn ho he hq hfix
  by_cases hs : n.factorization q = 6
  · have hsmall : padicValNat 2 (cofactor n q - 1) = 2 := by
      rw [ht, hs]
      change padicValNat 2 (2^2) = 2
      exact padicValNat.prime_pow (p := 2) 2
    exact small n hn ho hns he q hq hs hU hsmall hfix
  · exact large n hn ho hns he q hq (by omega) hmod hU ht hfix


private theorem solve_six : H1 → H3 → ExponentSix := by
  classical
  intro two many n hn hodd hns he q hq h6 hU hv hfix
  let U := ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)
  change 1 < U at hU
  change padicValNat 2 (U-1) = 2 at hv
  have hqmem : q ∈ n.primeFactors := by
    have h : q ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) := by
      rw [hq]
      simp
    exact (Finset.mem_filter.mp h).1
  have he' (p : ℕ) (hp : p ∈ n.primeFactors.erase q) : n.factorization p % 4 = 0 := by
    obtain ⟨hpq, hp'⟩ := Finset.mem_erase.mp hp
    have hnot : n.factorization p % 4 ≠ 2 := by
      intro h
      have hmem : p ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) :=
        Finset.mem_filter.mpr ⟨hp', h⟩
      rw [hq] at hmem
      exact hpq (Finset.mem_singleton.mp hmem)
    have hm := Nat.mod_eq_zero_of_dvd (he p hp')
    omega
  have hqp := Nat.prime_of_mem_primeFactors hqmem
  have hqo := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqmem)
  have hb (r : ℕ) (hr : r ∈ n.primeFactors.erase q) (k t : ℕ) (hd : 7*k+2 = 3^t) :
      n ≠ q^6*r^(4*k) := by
    intro heq
    have hrmem := Finset.mem_of_mem_erase hr
    rw [heq] at hfix
    exact six_two_prime_ne hqp
      (Nat.prime_of_mem_primeFactors hrmem) (Finset.mem_erase.mp hr).1.symm
      hqo (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrmem)) hd hfix
  have h5 : 5 ≤ U := by
    have h4 : 2^2 ∣ U-1 :=
      (padicValNat_dvd_iff_le (by omega : U-1 ≠ 0)).mpr hv.ge
    change 4 ∣ U-1 at h4
    have hle := Nat.le_of_dvd (by omega : 0 < U-1) h4
    omega
  have hsmall (u : ℕ) (hu : U = u) (hs : u = 5 ∨ u = 21 ∨ u = 69) : False := by
    obtain ⟨r, hr, hnr⟩ :=
      find_profile (U := u) hn hqmem h6 he' hu (by omega) (fun d => small_profile_indec u d hs)
    have hrmem := Finset.mem_of_mem_erase hr
    have hrp := Nat.prime_of_mem_primeFactors hrmem
    have hro := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrmem)
    have hqr := (Finset.mem_erase.mp hr).1.symm
    rcases hs with h | h | h <;> rw [h] at hnr
    · exact hb r hr 1 2 (by decide) hnr
    · have hD : (7*5+2) % 4 = 1 := by decide
      have hcop : (W q 6).Coprime (7*5+2) :=
        ((show Nat.Prime 37 by decide).coprime_iff_not_dvd.mpr (w_six_no_thirtyseven q)).symm
      rw [hnr] at hfix
      exact six_two_prime_ne_of_coprime hqp hrp hqr hqo hro hD hcop hfix
    · have hD : (7*17+2) % 4 = 1 := by decide
      have hcop : (W q 6).Coprime (7*17+2) :=
        ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr (w_six_no_eleven q)).symm.pow_right 2
      rw [hnr] at hfix
      exact six_two_prime_ne_of_coprime hqp hrp hqr hqo hro hD hcop hfix
  have h5ne : U ≠ 5 := fun h => hsmall 5 h (Or.inl rfl)
  have h69 : U ≠ 69 := fun h => hsmall 69 h (Or.inr (Or.inr rfl))
  let s := n.primeFactors.erase q
  by_cases hs : s.card = 1
  · exact two n hn hodd hns he q hq h6 hs (by omega)
      (fun h => hsmall 21 h (Or.inr (Or.inl rfl))) h69 hv hb hfix
  · have hsne : s.Nonempty := by
      by_contra hnil
      have hz := Finset.not_nonempty_iff_eq_empty.mp hnil
      change 1 < ∏ p ∈ s, (n.factorization p + 1) at hU
      rw [hz, Finset.prod_empty] at hU
      omega
    have hs2 : 2 ≤ s.card := by
      have := Finset.card_pos.mpr hsne
      omega
    have hbound : 25 ≤ U := by
      have hprod : (∏ _p ∈ s, (5 : ℕ)) ≤ U := by
        apply Finset.prod_le_prod'
        intro p hp
        have hmod := he' p hp
        have hpos : n.factorization p ≠ 0 := by
          have hm := Finset.mem_of_mem_erase hp
          rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
          exact hm
        omega
      rw [Finset.prod_const] at hprod
      exact (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 5) hs2).trans hprod
    exact many n hn hodd hns he q hq h6 hs2 hbound h69 hv hfix


theorem main : H1 → H2 → H3 → OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1.H1 := by
  intro two large many
  exact split_unique (solve_six two many) large

end OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1

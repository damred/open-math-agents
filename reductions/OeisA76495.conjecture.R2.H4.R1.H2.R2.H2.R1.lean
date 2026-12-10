import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R2
import Mathlib

/-!
# An abundance obstruction for A076495 at two-adic valuations 9 mod 10

The divisor sum of the two-part is divisible by 3, 11 and 31. Residue
tests force a quotient of at least 23 and exclude those primes from the
odd part of a candidate. A rational telescoping product, using only
the rank of the admissible odd factors, then forces at least 1968 prime
divisors. Neither residual hypothesis asserts that this valuation class
has been completely settled.
-/

open ArithmeticFunction Finset
namespace A076495Mersenne

private lemma residue {d a s k : ℕ} (hm : (2 : ZMod d) ^ 10 = 1)
    (ha : 10 ∣ a + 1) (hs : Nat.Coprime 2 s)
    (h : sigma 1 (2 ^ a * s ^ 2) = k * (2 ^ a * s ^ 2) + 5) :
    (k : ZMod d) * (s : ZMod d)^2 + 10 = 0 := by
  obtain ⟨j,hj⟩ := ha
  have hp : (2 : ZMod d) ^ (a+1) = 1 := by rw [hj, pow_mul, hm, one_pow]
  have hid : sigma 1 (2 ^ a) + 1 = 2 ^ (a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (a+1)
  have hz : (sigma 1 (2 ^ a) : ZMod d) = 0 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod d)) hid
    push_cast at hh
    rw [hp] at hh
    exact add_right_cancel (by simpa only [zero_add] using hh : _ + (1 : ZMod d) = 0 + 1)
  have hh := congrArg (fun x : ℕ => (x : ZMod d)) h
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hs.pow_left a).pow_right 2)] at hh
  push_cast at hh
  rw [hz, zero_mul] at hh
  calc
    _ = ((k : ZMod d) * (s : ZMod d)^2) * ((2 : ZMod d) ^ a * 2) + 10 := by
      rw [← pow_succ, hp, mul_one]
    _ = 2 * ((k : ZMod d) * (2 ^ a * (s : ZMod d) ^ 2) + 5) := by ring
    _ = 0 := by rw [← hh, mul_zero]

private lemma nonzero_residue {d : ℕ} [NeZero d] {k s : ℕ}
    (h10 : (10 : ZMod d) ≠ 0)
    (h : (k : ZMod d) * (s : ZMod d)^2 + 10 = 0) : ¬d ∣ s := by
  intro hd
  rw [(ZMod.natCast_eq_zero_iff s d).2 hd, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_add] at h
  exact h10 h

private lemma small_quotient_impossible (k s : ℕ) (hk : k < 23)
    (h3 : (k : ZMod 3) * (s : ZMod 3)^2 + 10 = 0)
    (h11 : (k : ZMod 11) * (s : ZMod 11)^2 + 10 = 0)
    (h31 : (k : ZMod 31) * (s : ZMod 31)^2 + 10 = 0) : False := by
  have check3 : ∀ x y : ZMod 3, x * y^2 + 10 = 0 → x.val = 2 := by decide
  have hkm := check3 _ _ h3
  rw [ZMod.val_natCast] at hkm
  have hcases : k = 2 ∨ k = 5 ∨ k = 8 ∨ k = 11 ∨ k = 14 ∨ k = 17 ∨ k = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ∀ s : ZMod 11, 2 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 5 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 11, 8 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 11, 11 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 14 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 11, 17 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 20 * s^2 + 10 ≠ 0) _ h31

theorem quotient_and_prime_exclusions {a s k : ℕ} (ha : 10 ∣ a+1)
    (hs : Nat.Coprime 2 s)
    (h : sigma 1 (2 ^ a * s ^ 2) = k * (2 ^ a * s ^ 2) + 5) :
    23 ≤ k ∧ ¬3 ∣ s ∧ ¬11 ∣ s ∧ ¬31 ∣ s := by
  have h3 := residue (d := 3) (by decide) ha hs h
  have h11 := residue (d := 11) (by decide) ha hs h
  have h31 := residue (d := 31) (by decide) ha hs h
  exact ⟨Nat.le_of_not_gt (fun hk => small_quotient_impossible k s hk h3 h11 h31),
    nonzero_residue (by decide) h3, nonzero_residue (by decide) h11,
    nonzero_residue (by decide) h31⟩

end A076495Mersenne

open ArithmeticFunction Finset
namespace A076495Mersenne

private def place (p : ℕ) : ℕ :=
  p / 3 - (if 11 < p then 1 else 0) - (if 31 < p then 1 else 0)

private lemma place_pos {p : ℕ} (hp : 5 ≤ p) : 1 ≤ place p := by
  unfold place
  split_ifs <;> omega

private lemma place_strict {p q : ℕ} (hp : 5 ≤ p) (hpo : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    (hp11 : p ≠ 11) (hp31 : p ≠ 31)
    (hq : 5 ≤ q) (hqo : q % 2 = 1) (hq3 : q % 3 ≠ 0)
    (hq11 : q ≠ 11) (hq31 : q ≠ 31) (hpq : p < q) :
    place p < place q := by
  unfold place
  split_ifs <;> omega

private def lower (i : ℕ) : ℕ :=
  if i < 8 then [5,7,13,17,19,23,25,29][i]! else 3*i+10

private lemma place_lower {p i : ℕ} (hp : 5 ≤ p) (ho : p % 2 = 1)
    (h3 : p % 3 ≠ 0) (h11 : p ≠ 11) (h31 : p ≠ 31)
    (hi : i + 1 ≤ place p) : lower i ≤ p := by
  unfold place at hi
  unfold lower
  split_ifs with h
  · interval_cases i <;> norm_num <;> split_ifs at hi <;> omega
  · split_ifs at hi <;> omega

private lemma lower_ge (i : ℕ) : 2 ≤ lower i := by
  unfold lower
  split_ifs with h
  · interval_cases i <;> decide
  · omega

private lemma rank_lower {s : Finset ℕ}
    (hs : ∀ p ∈ s, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≠ 11 ∧ p ≠ 31)
    (i : Fin s.card) : lower i.val ≤ s.orderEmbOfFin rfl i := by
  let f := s.orderEmbOfFin rfl
  have hf (j : Fin s.card) := hs (f j) (Finset.orderEmbOfFin_mem _ _ _)
  have hstr : StrictMono (fun j => place (f j)) := by
    intro j k hjk
    obtain ⟨hj1, hj2, hj3, hj11, hj31⟩ := hf j
    obtain ⟨hk1, hk2, hk3, hk11, hk31⟩ := hf k
    exact place_strict hj1 hj2 hj3 hj11 hj31 hk1 hk2 hk3 hk11 hk31 (f.strictMono hjk)
  have hc : (Finset.Iic i).card ≤ (Finset.Icc 1 (place (f i))).card := by
    apply Finset.card_le_card_of_injOn (fun j => place (f j))
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨place_pos (hf j).1, hstr.monotone (Finset.mem_Iic.mp hj)⟩
    · exact hstr.injective.injOn
  rw [Fin.card_Iic, Nat.card_Icc] at hc
  have hci : i.val + 1 ≤ place (f i) := by omega
  exact place_lower (hf i).1 (hf i).2.1 (hf i).2.2.1 (hf i).2.2.2.1
    (hf i).2.2.2.2 hci

private def weight (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private lemma weight_pos {p : ℕ} (hp : 2 ≤ p) : 0 < weight p := by
  unfold weight
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

private lemma weight_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  unfold weight
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact (le_div_iff₀ (show (0 : ℚ) < (p : ℚ) - 1 by linarith)).mpr (by linarith : 1 * ((p:ℚ)-1) ≤ p)

private lemma weight_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    weight q ≤ weight p := by
  unfold weight
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma weight_cube_upper (i : ℕ) (hi : 8 ≤ i) :
    weight (lower i)^3 ≤ (3*(i : ℚ) + 10) / (3*(i : ℚ) + 7) := by
  unfold lower weight
  rw [if_neg (by omega : ¬ i < 8)]
  push_cast
  let t : ℚ := 3 * (i : ℚ) + 10
  rw [show 3*(i : ℚ) + 7 = t - 3 by dsimp [t]; ring]
  change (t / (t - 1))^3 ≤ t / (t - 3)
  have ht : 10 ≤ t := by
    dsimp [t]
    have hiQ : (0 : ℚ) ≤ i := by positivity
    linarith
  rw [div_pow, div_le_div_iff₀ (pow_pos (by linarith) 3) (by linarith)]
  have he : t * (t - 1)^3 - t^3 * (t - 3) = t * (3*t - 1) := by ring
  have hpos : 0 ≤ t * (3*t - 1) := mul_nonneg (by linarith) (by linarith)
  linarith

private def leader : ℚ := (2450641375 : ℚ) / 1226244096

private lemma product_cube_upper (r : ℕ) (hr : 8 ≤ r) :
    (∏ i ∈ Finset.range r, weight (lower i))^3 ≤
      leader^3 * (3*(r : ℚ) + 7) / 31 := by
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num [Finset.prod_range_succ, weight, lower, leader]
  | succ r hr ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hn : 0 ≤ (∏ i ∈ Finset.range r, weight (lower i))^3 :=
      pow_nonneg (Finset.prod_nonneg (fun i _ => (weight_pos (lower_ge i)).le)) _
    calc
      _ ≤ (leader^3 * (3*(r : ℚ) + 7) / 31) *
          ((3*(r : ℚ) + 10) / (3*(r : ℚ) + 7)) :=
        mul_le_mul ih (weight_cube_upper r hr) (pow_nonneg (weight_pos (lower_ge r)).le _) (by
          unfold leader; positivity)
      _ = _ := by
        push_cast
        field_simp
        <;> ring

private lemma product_bound {s : Finset ℕ}
    (hs : ∀ p ∈ s, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≠ 11 ∧ p ≠ 31)
    (hsize : s.card ≤ 1966) :
    2 * (∏ p ∈ s, weight p) < 23 := by
  let f := s.orderEmbOfFin rfl
  have heq : (∏ p ∈ s, weight p) = ∏ j : Fin s.card, weight (f j) := by
    calc
      _ = ∏ p ∈ Finset.univ.map f.toEmbedding, weight p := by
        congr 1
        exact (Finset.map_orderEmbOfFin_univ s rfl).symm
      _ = _ := by rw [Finset.prod_map]; rfl
  have hle : (∏ p ∈ s, weight p) ≤ ∏ i ∈ Finset.range 1966, weight (lower i) := by
    rw [heq]
    calc
      _ ≤ ∏ j : Fin s.card, weight (lower j.val) :=
        prod_le_prod (fun j _ => (weight_pos ((by decide : 2 ≤ 5).trans
          (hs (f j) (Finset.orderEmbOfFin_mem _ _ _)).1)).le)
          (fun j _ => weight_anti (lower_ge j.val) (rank_lower hs j))
      _ = ∏ i ∈ Finset.range s.card, weight (lower i) := Fin.prod_univ_eq_prod_range (weight ∘ lower) s.card
      _ ≤ _ := prod_le_prod_of_subset_of_one_le (Finset.range_mono hsize)
        (fun i _ => (weight_pos (lower_ge i)).le) (fun i _ _ => weight_ge_one (lower_ge i))
  have hp : 0 ≤ ∏ i ∈ Finset.range 1966, weight (lower i) :=
    Finset.prod_nonneg fun i _ => (weight_pos (lower_ge i)).le
  have hc : (2 * (∏ i ∈ Finset.range 1966, weight (lower i)))^3 < (23 : ℚ)^3 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (product_cube_upper 1966 (by decide)) (by norm_num)).trans_lt
      (by norm_num [leader])
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_lt
    (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hc)

end A076495Mersenne

namespace A076495Mersenne

private lemma decomposition {n : ℕ} (hn : n ≠ 0) (ho : Odd (sigma 1 n)) (h2 : 2 ∈ n.primeFactors) :
    ∃ s : ℕ, n = 2 ^ n.factorization 2 * s^2 ∧ Nat.Coprime 2 s := by
  let S := n.primeFactors.erase 2
  let s := ∏ p ∈ S, p ^ (n.factorization p / 2)
  have heq : s^2 = ∏ p ∈ S, p ^ n.factorization p := by
    dsimp [s]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    rw [← pow_mul, Nat.div_two_mul_two_of_even (SigmaR2.factorizationEvenOfOddSigma ho p hp'.2 hp'.1)]
  have he : n = 2 ^ n.factorization 2 * s^2 := by
    rw [heq]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ = _ := (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2).symm
  refine ⟨s, he, ?_⟩
  have ha : 0 < 2 ^ n.factorization 2 := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hord : n / 2 ^ n.factorization 2 = s^2 := by
    calc
      _ = (2 ^ n.factorization 2 * s^2) / 2 ^ n.factorization 2 :=
        congrArg (fun x => x / 2 ^ n.factorization 2) he
      _ = _ := by rw [Nat.mul_div_cancel_left _ ha]
  have hc := Nat.coprime_ordCompl Nat.prime_two hn
  rw [hord] at hc
  exact hc.coprime_dvd_right (dvd_pow_self _ (by decide))

private lemma abundancy_le_product {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) / n ≤ ∏ p ∈ n.primeFactors, weight p := by
  have heq :
      (sigma 1 n : ℚ) / n =
        ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) : ℚ) / (p : ℚ)^n.factorization p := by
    rw [Finset.prod_div_distrib]
    have hprodS : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
      rw [isMultiplicative_sigma.multiplicative_factorization _ hn, Finsupp.prod, Nat.support_factorization]
    have hprodSQ : (∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) : ℚ)) =
        (sigma 1 n : ℚ) := by exact_mod_cast hprodS.symm
    have hprodNQ : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
    rw [hprodSQ, hprodNQ]
  rw [heq]
  refine Finset.prod_le_prod (fun p _ => by positivity) ?_
  intro p hp
  exact SigmaFive.Four.ratio_upper (Nat.prime_of_mem_primeFactors hp) _

/-- An unbounded family of valuation classes: if 10 divides v₂(n)+1, a
counterexample needs quotient at least 23 and at least 1968 prime divisors. -/
theorem valuation_nine_mod_ten {n : ℕ} (he : Even n) (ho : Odd (sigma 1 n))
    (ha : 10 ∣ n.factorization 2 + 1) (h : sigma 1 n % n = 5) :
    23 ≤ sigma 1 n / n ∧ 1968 ≤ n.primeFactors.card := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  obtain ⟨s, hns, hs⟩ := decomposition hn ho h2
  let k := sigma 1 n / n
  have hσ : sigma 1 n = k*n + 5 := by
    simpa [k, h, Nat.mul_comm] using (Nat.div_add_mod (sigma 1 n) n).symm
  have hkData := quotient_and_prime_exclusions ha hs (by simpa only [← hns] using hσ)
  refine ⟨hkData.1, ?_⟩
  have hpS (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) : p ∣ s := by
    have hp' := Finset.mem_erase.mp hp
    have hpP := Nat.prime_of_mem_primeFactors hp'.2
    have hpn := Nat.dvd_of_mem_primeFactors hp'.2
    rw [hns] at hpn
    rcases hpP.dvd_mul.mp hpn with hd | hd
    · have hpp := hpP.dvd_of_dvd_pow hd
      exact False.elim ((Nat.dvd_prime Nat.prime_two).mp hpp |>.elim hpP.ne_one hp'.1)
    · exact hpP.dvd_of_dvd_pow hd
  have hsData (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
      5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≠ 11 ∧ p ≠ 31 := by
    have hp' := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.2
    have hdiv := hpS p hp
    have hne3 : p ≠ 3 := by rintro rfl; exact hkData.2.1 hdiv
    have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two hp'.1)
    have h3 : p % 3 ≠ 0 := by
      intro hd
      exact ((Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hd)).elim
        (by decide) (fun h => hne3 h.symm)
    exact ⟨by have := hpp.two_le; omega, hodd, h3,
      by rintro rfl; exact hkData.2.2.1 hdiv,
      by rintro rfl; exact hkData.2.2.2 hdiv⟩
  by_contra! hsmall
  have hsmall' : (n.primeFactors.erase 2).card ≤ 1966 := by
    rw [Finset.card_erase_of_mem h2]
    omega
  have hprod := product_bound hsData hsmall'
  have hab := abundancy_le_product hn
  rw [← Finset.mul_prod_erase n.primeFactors weight h2, show weight 2 = 2 by norm_num [weight]] at hab
  have hkQ : (23 : ℚ) ≤ k := by exact_mod_cast hkData.1
  have hnQ : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlower : (k : ℚ) ≤ (sigma 1 n : ℚ) / n := by
    apply (le_div_iff₀ hnQ).2
    rw [hσ]
    push_cast
    linarith
  exact (not_lt_of_ge (hkQ.trans (hlower.trans hab))) hprod

end A076495Mersenne

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H2_R1

open ArithmeticFunction Finset

/-- In the valuation-nine class, only large prime support and a large quotient remain. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → Odd (sigma 1 n) → 4 ∣ n →
    10 ∣ n.factorization 2 + 1 → 1968 ≤ n.primeFactors.card → 23 ≤ sigma 1 n / n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card →
    sigma 1 n % n ≠ 5

/-- The remaining odd valuations outside the valuation-nine progression. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card →
    Odd (n.factorization 2) → ¬ 10 ∣ n.factorization 2 + 1 → sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2.H2 := by
  intro h1 h2 n he hn ho h4 hs hpc ht h
  by_cases hval : 10 ∣ n.factorization 2 + 1
  · have ⟨hq, hcard⟩ := A076495Mersenne.valuation_nine_mod_ten he ho hval h
    exact h1 n he ho h4 hval hcard hq hs hpc h
  · exact h2 n he hn ho h4 hs hpc ht hval h

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H2_R1

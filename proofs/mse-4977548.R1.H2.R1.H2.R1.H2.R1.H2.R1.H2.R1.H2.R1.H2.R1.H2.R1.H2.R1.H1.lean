import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred
-- Credit: @bigdegenenergy
-- Adapted the sieve and soundness proof from
-- proofs/mse-4977548.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean.
-- For 16171920 ≤ k ≤ 22463375 we use 48 new sets of prime shifts.
-- Each set covers an entire window of 131072 successive values of k.
-- We sieve only the progression 6*(L + i) + 5. Index i thus advances
-- by one for each six integers. A prime q congruent to 5 modulo 6
-- translates the bit index by q / 3 because 2*q = 6*(q/3) + 4.

namespace OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Bits at the multiples `q * j`, `j < 2 ^ t`, by doubling. -/
def mults (q t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i d => Nat.lor d (Nat.shiftLeft d (q * 2 ^ i))) t

def width (W q : Nat) : Nat := Nat.log2 (W / q) + 1

/-- Offset of the first multiple of `d` at or above `L`. -/
def off (L d : Nat) : Nat := (d - L % d) % d

-- For d coprime to 6, six times this correction is 5 modulo d.
def correction (d : Nat) : Nat :=
  if d % 6 = 1 then (d + 5) / 6 else (5 * d + 5) / 6

def pos (L d : Nat) : Nat := off (L + correction d) d

def good (d : Nat) : Bool := decide (d % 2 = 1) && decide (d % 3 ≠ 0)

/-- Mark offsets i where 6*(L+i)+5 has a divisor d coprime to 6 with 2 ≤ d ≤ n+1. -/
def sieveTo (L W n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => cond (good (i + 2))
      (Nat.lor a (Nat.shiftLeft (mults (i + 2) (width W (i + 2))) (pos L (i + 2)))) a) n

def uncovered (M S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) M
    (fun p _ a => Nat.land a (Nat.shiftRight S (p / 3))) l

def isZero (n : Nat) : Bool := Nat.beq n 0

theorem eq_zero_of (n : Nat) (h : isZero n = true) : n = 0 := Nat.eq_of_beq_eq_true h

/-- Trial division by `2, ..., 35`, enough for `p < 1296`. -/
def qPr (p : Nat) : Bool :=
  Nat.beq (p % 6) 5 && Nat.blt 2 p && Nat.blt p 1200 &&
    (List.range 36).all (fun m => Nat.blt m 2 || Nat.ble p m || !(Nat.beq (p % m) 0))

theorem mults_bit (q t : Nat) : ∀ j, j < 2 ^ t → (mults q t).testBit (q * j) = true := by
  induction t with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    subst this
    simp [mults]
  | succ t ih =>
    intro j hj
    have e : mults q (t + 1) = mults q t ||| (mults q t <<< (q * 2 ^ t)) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : j < 2 ^ t
    · simp [ih j h]
    · have h1 : 2 ^ t ≤ j := by omega
      have h2 : q * 2 ^ t ≤ q * j := Nat.mul_le_mul_left q h1
      have h3 : j - 2 ^ t < 2 ^ t := by rw [pow_succ] at hj; omega
      have h4 : q * j - q * 2 ^ t = q * (j - 2 ^ t) := (Nat.mul_sub q j (2 ^ t)).symm
      simp [h2, h4, ih _ h3]

theorem off_spec (L d i : Nat) (hd : 0 < d) (h : d ∣ L + i) : i = off L d + d * (i / d) := by
  have hb : L % d < d := Nat.mod_lt _ hd
  have he : i % d < d := Nat.mod_lt _ hd
  have hdiv := Nat.div_add_mod i d
  have hm : (L % d + i % d) % d = 0 := by
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h
  have hsum : L % d + i % d = 0 ∨ L % d + i % d = d := by
    by_cases hlt : L % d + i % d < d
    · left; rwa [Nat.mod_eq_of_lt hlt] at hm
    · right
      have h2 : L % d + i % d - d < d := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2] at hm
      omega
  have hoff : off L d = i % d := by
    unfold off
    rcases hsum with hs | hs
    · have h0 : L % d = 0 := by omega
      have h0' : i % d = 0 := by omega
      rw [h0, h0', Nat.sub_zero, Nat.mod_self]
    · have hpos : 0 < L % d := by omega
      have : d - L % d = i % d := by omega
      rw [this, Nat.mod_eq_of_lt he]
  rw [hoff]; omega

theorem pos_spec (L d i : Nat) (hp : d.Prime) (h2 : d % 2 = 1) (h3 : d % 3 ≠ 0)
    (h : d ∣ 6 * (L + i) + 5) : i = pos L d + d * (i / d) := by
  have ha : d ∣ 6 * (L + correction d + i) := by
    unfold correction
    split
    · rw [show 6 * (L + (d + 5) / 6 + i) = (6 * (L + i) + 5) + d by omega]
      exact Nat.dvd_add h (Nat.dvd_refl _)
    · have h5 : d % 6 = 5 := by
        have h6 : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
        rcases h6 with e | e | e | e | e | e <;> omega
      rw [show 6 * (L + (5 * d + 5) / 6 + i) = (6 * (L + i) + 5) + 5 * d by omega]
      exact Nat.dvd_add h (Nat.dvd_mul_left _ _)
  have hn : ¬ d ∣ 6 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    have := hp.two_le
    have he : d = 5 := by omega
    subst d
    exact (by decide : ¬ 5 ∣ 6) hd
  exact off_spec _ _ _ hp.pos ((hp.dvd_mul.mp ha).resolve_left hn)

theorem sieveTo_bit (L W n : Nat) : ∀ q i, q.Prime → q < n + 2 → q % 2 = 1 → q % 3 ≠ 0 →
    q ∣ (6 * (L + i) + 5) → i ≤ W → (sieveTo L W n).testBit i = true := by
  induction n with
  | zero => intro q i h1 h2; have := h1.two_le; omega
  | succ n ih =>
    intro q i h1 h2 hq2 hq3 hd hi
    have e : sieveTo L W (n + 1) =
        cond (good (n + 2))
          (sieveTo L W n ||| (mults (n + 2) (width W (n + 2)) <<< pos L (n + 2)))
          (sieveTo L W n) := rfl
    rw [e]
    by_cases h : q < n + 2
    · have hb := ih q i h1 h hq2 hq3 hd hi
      cases good (n + 2) with
      | false => exact hb
      | true => simp [Nat.testBit_or, hb]
    · have hq : q = n + 2 := by omega
      subst hq
      have hg : good (n + 2) = true := by simp [good, hq2, hq3]
      rw [hg]
      have hsp := pos_spec L (n + 2) i h1 hq2 hq3 hd
      have hj : i / (n + 2) ≤ W / (n + 2) := Nat.div_le_div_right hi
      have hj' : i / (n + 2) < 2 ^ width W (n + 2) := lt_of_le_of_lt hj Nat.lt_log2_self
      have hb := mults_bit (n + 2) _ _ hj'
      have hge : pos L (n + 2) ≤ i := by omega
      have hsub : i - pos L (n + 2) = (n + 2) * (i / (n + 2)) := by omega
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hge, hsub, hb]

theorem prime_of_clear (L W n i : Nat) (h6 : (6 * (L + i) + 5) % 6 = 5) (hi : i ≤ W)
    (hsq : 6 * (L + i) + 5 < (n + 2) ^ 2) (h : (sieveTo L W n).testBit i = false) :
    (6 * (L + i) + 5).Prime := by
  by_contra hp
  have hs1 : 2 ≤ 6 * (L + i) + 5 := by omega
  have hsq' := Nat.minFac_sq_le_self (by omega : 0 < 6 * (L + i) + 5) hp
  have hm : (Nat.minFac (6 * (L + i) + 5)).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd (6 * (L + i) + 5)
  have hle : Nat.minFac (6 * (L + i) + 5) < n + 2 := by
    by_contra hc
    have : (n + 2) ^ 2 ≤ Nat.minFac (6 * (L + i) + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm2 : Nat.minFac (6 * (L + i) + 5) % 2 = 1 := by
    by_contra hc
    have h2 : 2 ∣ 6 * (L + i) + 5 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hdv
    omega
  have hm3 : Nat.minFac (6 * (L + i) + 5) % 3 ≠ 0 := by
    intro hc
    have h3 : 3 ∣ 6 * (L + i) + 5 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc) hdv
    omega
  have hb := sieveTo_bit L W n _ i hm hle hm2 hm3 hdv hi
  rw [h] at hb
  exact Bool.noConfusion hb

theorem uncovered_bit (M S i : Nat) (hi : M.testBit i = true) : ∀ l : List Nat,
    (uncovered M S l).testBit i = false →
      ∃ p ∈ l, S.testBit (p / 3 + i) = false := by
  intro l
  induction l with
  | nil =>
    intro h
    have h' : M.testBit i = false := h
    rw [hi] at h'
    exact Bool.noConfusion h'
  | cons p l ih =>
    intro h
    have h' : (uncovered M S l &&& (S >>> (p / 3))).testBit i = false := h
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_false_iff] at h'
    rcases h' with h' | h'
    · obtain ⟨r, hr, hb⟩ := ih h'
      exact ⟨r, List.mem_cons_of_mem _ hr, hb⟩
    · exact ⟨p, List.mem_cons_self, h'⟩

theorem qPr_sound (p : Nat) (h : qPr p = true) : p.Prime ∧ p % 6 = 5 ∧ p < 1200 := by
  simp only [qPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, h1, h3⟩
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hp
  have hm : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hle : Nat.minFac p < 36 := by
    by_contra hc
    have : 36 ^ 2 ≤ Nat.minFac p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hlt : Nat.minFac p < p := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  have h2' := hm.two_le
  have hmod : p % Nat.minFac p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  have h5 := List.all_eq_true.1 h4 _ (List.mem_range.2 hle)
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, hmod] at h5
  rcases h5 with (h5 | h5) | h5
  · omega
  · omega
  · exact absurd h5 (by decide)

theorem cover_chunk (k0 W n : Nat) (pl : List Nat) (hW : 2 ^ 17 - 1 + 399 ≤ W)
    (hsq : 6 * (k0 + W) + 5 < (n + 2) ^ 2) (hpl : pl.all qPr = true)
    (hz : isZero (uncovered (mults 1 17) (sieveTo k0 W n) pl) = true)
    (k : Nat) (h1 : k0 ≤ k) (h2 : k < k0 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime := by
  have h0 := eq_zero_of _ hz
  have hj : k - k0 < 2 ^ 17 := by omega
  have hm := mults_bit 1 17 (k - k0) hj
  rw [one_mul] at hm
  obtain ⟨p, hp, hb⟩ := uncovered_bit _ _ _ hm pl (by rw [h0]; exact Nat.zero_testBit _)
  obtain ⟨hpp, h6, hlt⟩ := qPr_sound p (List.all_eq_true.1 hpl p hp)
  have hle : p / 3 + (k - k0) ≤ W := by omega
  have hc := prime_of_clear k0 W n _ (by omega) hle (by omega) hb
  rw [show 6 * (k0 + (p / 3 + (k - k0))) + 5 = 2 * p + (6 * k + 1) by omega] at hc
  exact ⟨p, hpp, h6, hc⟩

-- Each certificate contains a kernel-checked proof that the uncovered mask
-- is zero. Using data declarations keeps the large sieve reductions sequential.
def shifts0 : List Nat := [5, 11, 17, 23, 47, 83, 89, 107, 113, 131, 149, 173, 179, 191, 233, 251, 269, 293, 389, 419, 449, 461, 467, 491, 503, 521, 557, 563, 569, 593, 617, 641, 653, 773, 809, 821, 827, 857, 881, 911, 953, 971, 977, 1049, 1097, 1181]

theorem shifts0_ok : shifts0.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered0 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 16171920 131470 9890) shifts0) = true} :=
  ⟨(), by decide +kernel⟩

theorem window0 (k : Nat) (lo : 16171920 ≤ k) (hi : k < 16302992) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16171920 131470 9890 shifts0 (by decide) (by decide) shifts0_ok covered0.property k lo hi

def shifts1 : List Nat := [5, 11, 23, 29, 47, 59, 71, 83, 89, 101, 107, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 263, 269, 281, 317, 347, 353, 389, 419, 443, 449, 461, 479, 491, 521, 563, 587, 593, 617, 809, 857, 929, 947, 983, 1013, 1049, 1091]

theorem shifts1_ok : shifts1.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered1 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 16302992 131470 9930) shifts1) = true} :=
  ⟨(), by decide +kernel⟩

theorem window1 (k : Nat) (lo : 16302992 ≤ k) (hi : k < 16434064) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16302992 131470 9930 shifts1 (by decide) (by decide) shifts1_ok covered1.property k lo hi

def shifts2 : List Nat := [5, 11, 17, 23, 29, 41, 53, 83, 89, 101, 107, 131, 149, 167, 173, 179, 191, 197, 227, 233, 269, 293, 317, 353, 359, 383, 389, 401, 419, 443, 491, 509, 563, 599, 641, 647, 653, 659, 677, 683, 773, 839, 857, 947, 1061, 1091, 1097, 1109, 1163]

theorem shifts2_ok : shifts2.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered2 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 16434064 131470 9969) shifts2) = true} :=
  ⟨(), by decide +kernel⟩

theorem window2 (k : Nat) (lo : 16434064 ≤ k) (hi : k < 16565136) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16434064 131470 9969 shifts2 (by decide) (by decide) shifts2_ok covered2.property k lo hi

def shifts3 : List Nat := [5, 11, 17, 23, 41, 53, 59, 71, 89, 101, 107, 113, 149, 167, 173, 179, 191, 197, 227, 239, 263, 311, 347, 359, 383, 389, 401, 419, 461, 503, 509, 617, 659, 677, 761, 827, 839, 857, 863, 881, 887, 941, 953, 977, 1031, 1049, 1151, 1163, 1181]

theorem shifts3_ok : shifts3.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered3 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 16565136 131470 10008) shifts3) = true} :=
  ⟨(), by decide +kernel⟩

theorem window3 (k : Nat) (lo : 16565136 ≤ k) (hi : k < 16696208) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16565136 131470 10008 shifts3 (by decide) (by decide) shifts3_ok covered3.property k lo hi

def shifts4 : List Nat := [5, 11, 17, 29, 41, 83, 101, 137, 167, 191, 197, 227, 257, 281, 293, 311, 317, 353, 419, 431, 443, 449, 479, 491, 503, 563, 569, 593, 599, 683, 743, 809, 821, 839, 857, 863, 929, 947, 1019, 1061, 1091, 1097, 1109, 1163, 1181, 1187]

theorem shifts4_ok : shifts4.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered4 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 16696208 131470 10048) shifts4) = true} :=
  ⟨(), by decide +kernel⟩

theorem window4 (k : Nat) (lo : 16696208 ≤ k) (hi : k < 16827280) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16696208 131470 10048 shifts4 (by decide) (by decide) shifts4_ok covered4.property k lo hi

def shifts5 : List Nat := [5, 11, 17, 23, 41, 47, 53, 59, 71, 83, 89, 107, 113, 149, 173, 191, 197, 227, 257, 263, 269, 281, 311, 359, 389, 419, 443, 467, 509, 521, 587, 761, 809, 827, 857, 881, 911, 941, 953, 977, 1013, 1019, 1031, 1049, 1103, 1163, 1181, 1187, 1193]

theorem shifts5_ok : shifts5.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered5 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 16827280 131470 10087) shifts5) = true} :=
  ⟨(), by decide +kernel⟩

theorem window5 (k : Nat) (lo : 16827280 ≤ k) (hi : k < 16958352) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16827280 131470 10087 shifts5 (by decide) (by decide) shifts5_ok covered5.property k lo hi

def shifts6 : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 233, 239, 251, 269, 281, 311, 359, 419, 587, 659, 677, 761, 797, 857, 911, 929, 947, 983, 1091, 1103, 1109, 1151, 1163, 1193]

theorem shifts6_ok : shifts6.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered6 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 16958352 131470 10126) shifts6) = true} :=
  ⟨(), by decide +kernel⟩

theorem window6 (k : Nat) (lo : 16958352 ≤ k) (hi : k < 17089424) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16958352 131470 10126 shifts6 (by decide) (by decide) shifts6_ok covered6.property k lo hi

def shifts7 : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 83, 89, 101, 107, 137, 149, 167, 179, 197, 251, 269, 311, 317, 359, 383, 401, 419, 443, 449, 467, 491, 503, 563, 569, 587, 647, 653, 701, 743, 827, 953, 971, 1013, 1049, 1061, 1091, 1103, 1151, 1163, 1187]

theorem shifts7_ok : shifts7.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered7 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 17089424 131470 10164) shifts7) = true} :=
  ⟨(), by decide +kernel⟩

theorem window7 (k : Nat) (lo : 17089424 ≤ k) (hi : k < 17220496) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 17089424 131470 10164 shifts7 (by decide) (by decide) shifts7_ok covered7.property k lo hi

def shifts8 : List Nat := [5, 11, 23, 29, 41, 47, 53, 59, 83, 107, 113, 137, 149, 167, 179, 191, 197, 227, 233, 239, 263, 281, 293, 317, 353, 401, 419, 467, 479, 491, 509, 587, 599, 617, 653, 659, 743, 761, 941, 953, 971, 1091, 1109, 1151, 1181, 1187, 1193]

theorem shifts8_ok : shifts8.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered8 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 17220496 131470 10203) shifts8) = true} :=
  ⟨(), by decide +kernel⟩

theorem window8 (k : Nat) (lo : 17220496 ≤ k) (hi : k < 17351568) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 17220496 131470 10203 shifts8 (by decide) (by decide) shifts8_ok covered8.property k lo hi

def shifts9 : List Nat := [5, 11, 17, 23, 29, 47, 53, 59, 71, 83, 101, 107, 113, 149, 167, 173, 179, 197, 257, 281, 293, 317, 347, 353, 401, 419, 449, 461, 509, 641, 677, 743, 809, 827, 857, 863, 887, 911, 929, 941, 971, 1061, 1091, 1097, 1103, 1109, 1181]

theorem shifts9_ok : shifts9.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered9 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 17351568 131470 10241) shifts9) = true} :=
  ⟨(), by decide +kernel⟩

theorem window9 (k : Nat) (lo : 17351568 ≤ k) (hi : k < 17482640) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 17351568 131470 10241 shifts9 (by decide) (by decide) shifts9_ok covered9.property k lo hi

def shifts10 : List Nat := [5, 11, 17, 23, 53, 59, 101, 107, 113, 131, 179, 191, 227, 233, 239, 251, 293, 347, 389, 419, 443, 491, 503, 563, 569, 587, 659, 683, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 947, 953, 971, 977, 1097, 1109, 1163, 1181, 1193]

theorem shifts10_ok : shifts10.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered10 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 17482640 131470 10280) shifts10) = true} :=
  ⟨(), by decide +kernel⟩

theorem window10 (k : Nat) (lo : 17482640 ≤ k) (hi : k < 17613712) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 17482640 131470 10280 shifts10 (by decide) (by decide) shifts10_ok covered10.property k lo hi

def shifts11 : List Nat := [5, 11, 23, 47, 59, 71, 89, 101, 149, 167, 173, 179, 191, 197, 227, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 431, 449, 461, 479, 593, 641, 659, 683, 797, 827, 839, 911, 947, 1013, 1103, 1109, 1187, 1193]

theorem shifts11_ok : shifts11.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered11 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 17613712 131470 10318) shifts11) = true} :=
  ⟨(), by decide +kernel⟩

theorem window11 (k : Nat) (lo : 17613712 ≤ k) (hi : k < 17744784) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 17613712 131470 10318 shifts11 (by decide) (by decide) shifts11_ok covered11.property k lo hi

def shifts12 : List Nat := [5, 11, 59, 83, 89, 101, 107, 113, 131, 137, 179, 197, 227, 233, 239, 251, 257, 317, 347, 353, 359, 383, 419, 443, 461, 467, 479, 491, 503, 557, 569, 587, 599, 617, 641, 659, 683, 719, 743, 773, 827, 863, 911, 929, 941, 953, 983, 1013, 1091]

theorem shifts12_ok : shifts12.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered12 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 17744784 131470 10356) shifts12) = true} :=
  ⟨(), by decide +kernel⟩

theorem window12 (k : Nat) (lo : 17744784 ≤ k) (hi : k < 17875856) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 17744784 131470 10356 shifts12 (by decide) (by decide) shifts12_ok covered12.property k lo hi

def shifts13 : List Nat := [5, 23, 47, 53, 71, 83, 101, 131, 173, 179, 197, 227, 239, 269, 311, 317, 347, 389, 401, 419, 443, 479, 509, 569, 587, 593, 599, 653, 659, 683, 719, 743, 773, 797, 821, 881, 887, 911, 947, 983, 1019, 1049, 1091, 1097, 1151, 1163, 1187]

theorem shifts13_ok : shifts13.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered13 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 17875856 131470 10394) shifts13) = true} :=
  ⟨(), by decide +kernel⟩

theorem window13 (k : Nat) (lo : 17875856 ≤ k) (hi : k < 18006928) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 17875856 131470 10394 shifts13 (by decide) (by decide) shifts13_ok covered13.property k lo hi

def shifts14 : List Nat := [5, 11, 23, 47, 53, 59, 83, 89, 101, 107, 113, 149, 167, 179, 191, 227, 281, 293, 311, 383, 389, 443, 449, 461, 467, 479, 491, 563, 569, 587, 593, 599, 617, 641, 647, 659, 683, 761, 797, 821, 827, 839, 857, 887, 929, 1013, 1181]

theorem shifts14_ok : shifts14.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered14 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18006928 131470 10432) shifts14) = true} :=
  ⟨(), by decide +kernel⟩

theorem window14 (k : Nat) (lo : 18006928 ≤ k) (hi : k < 18138000) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18006928 131470 10432 shifts14 (by decide) (by decide) shifts14_ok covered14.property k lo hi

def shifts15 : List Nat := [5, 17, 23, 29, 53, 59, 71, 83, 89, 101, 107, 113, 149, 179, 191, 197, 227, 239, 263, 269, 281, 317, 383, 419, 461, 479, 503, 509, 569, 587, 617, 773, 821, 863, 881, 947, 953, 983, 1013, 1049, 1061, 1091, 1097, 1103, 1151, 1181, 1187]

theorem shifts15_ok : shifts15.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered15 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18138000 131470 10469) shifts15) = true} :=
  ⟨(), by decide +kernel⟩

theorem window15 (k : Nat) (lo : 18138000 ≤ k) (hi : k < 18269072) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18138000 131470 10469 shifts15 (by decide) (by decide) shifts15_ok covered15.property k lo hi

def shifts16 : List Nat := [5, 11, 17, 29, 41, 47, 101, 107, 131, 137, 149, 167, 179, 191, 233, 251, 263, 269, 281, 311, 359, 401, 419, 443, 461, 491, 503, 521, 647, 659, 683, 743, 797, 809, 827, 953, 971, 977, 983, 1013, 1019, 1049, 1091, 1097, 1109, 1163, 1187, 1193]

theorem shifts16_ok : shifts16.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered16 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18269072 131470 10507) shifts16) = true} :=
  ⟨(), by decide +kernel⟩

theorem window16 (k : Nat) (lo : 18269072 ≤ k) (hi : k < 18400144) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18269072 131470 10507 shifts16 (by decide) (by decide) shifts16_ok covered16.property k lo hi

def shifts17 : List Nat := [5, 11, 17, 23, 29, 41, 53, 59, 71, 83, 107, 113, 137, 149, 167, 191, 227, 251, 269, 311, 317, 353, 383, 389, 419, 443, 461, 479, 491, 503, 521, 587, 593, 599, 641, 647, 659, 677, 683, 827, 839, 863, 947, 971, 1013, 1019, 1109, 1187]

theorem shifts17_ok : shifts17.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered17 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18400144 131470 10544) shifts17) = true} :=
  ⟨(), by decide +kernel⟩

theorem window17 (k : Nat) (lo : 18400144 ≤ k) (hi : k < 18531216) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18400144 131470 10544 shifts17 (by decide) (by decide) shifts17_ok covered17.property k lo hi

def shifts18 : List Nat := [5, 11, 17, 23, 41, 47, 53, 89, 107, 113, 131, 149, 167, 179, 191, 227, 233, 239, 251, 263, 269, 293, 347, 389, 401, 449, 491, 509, 521, 563, 587, 617, 641, 647, 683, 701, 773, 809, 827, 839, 887, 953, 1013, 1031, 1049, 1061, 1103, 1193]

theorem shifts18_ok : shifts18.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered18 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18531216 131470 10581) shifts18) = true} :=
  ⟨(), by decide +kernel⟩

theorem window18 (k : Nat) (lo : 18531216 ≤ k) (hi : k < 18662288) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18531216 131470 10581 shifts18 (by decide) (by decide) shifts18_ok covered18.property k lo hi

def shifts19 : List Nat := [5, 11, 17, 23, 29, 41, 53, 59, 71, 89, 101, 131, 149, 179, 197, 233, 239, 269, 293, 311, 317, 347, 353, 359, 419, 461, 479, 503, 557, 587, 593, 641, 647, 653, 677, 701, 719, 797, 821, 911, 929, 977, 983, 1097, 1103, 1163, 1181, 1187]

theorem shifts19_ok : shifts19.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered19 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18662288 131470 10618) shifts19) = true} :=
  ⟨(), by decide +kernel⟩

theorem window19 (k : Nat) (lo : 18662288 ≤ k) (hi : k < 18793360) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18662288 131470 10618 shifts19 (by decide) (by decide) shifts19_ok covered19.property k lo hi

def shifts20 : List Nat := [5, 17, 29, 41, 53, 83, 101, 107, 113, 131, 149, 167, 173, 179, 227, 233, 239, 251, 257, 263, 281, 311, 347, 353, 401, 419, 431, 443, 449, 467, 479, 491, 503, 593, 659, 683, 719, 797, 827, 881, 941, 947, 983, 1049, 1091, 1109, 1151, 1187]

theorem shifts20_ok : shifts20.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered20 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18793360 131470 10655) shifts20) = true} :=
  ⟨(), by decide +kernel⟩

theorem window20 (k : Nat) (lo : 18793360 ≤ k) (hi : k < 18924432) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18793360 131470 10655 shifts20 (by decide) (by decide) shifts20_ok covered20.property k lo hi

def shifts21 : List Nat := [5, 17, 47, 53, 59, 83, 101, 107, 113, 131, 137, 167, 179, 269, 293, 311, 317, 389, 401, 419, 431, 449, 461, 467, 479, 503, 509, 557, 593, 599, 617, 653, 659, 683, 701, 809, 821, 857, 863, 911, 929, 947, 953, 983, 1097, 1103, 1181, 1187]

theorem shifts21_ok : shifts21.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered21 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 18924432 131470 10692) shifts21) = true} :=
  ⟨(), by decide +kernel⟩

theorem window21 (k : Nat) (lo : 18924432 ≤ k) (hi : k < 19055504) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 18924432 131470 10692 shifts21 (by decide) (by decide) shifts21_ok covered21.property k lo hi

def shifts22 : List Nat := [5, 11, 29, 41, 47, 53, 59, 71, 83, 107, 113, 131, 149, 167, 191, 197, 227, 239, 251, 257, 263, 293, 311, 347, 383, 389, 401, 419, 431, 479, 509, 563, 617, 641, 647, 677, 683, 743, 839, 863, 947, 1013, 1049, 1091, 1103, 1109, 1193]

theorem shifts22_ok : shifts22.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered22 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19055504 131470 10729) shifts22) = true} :=
  ⟨(), by decide +kernel⟩

theorem window22 (k : Nat) (lo : 19055504 ≤ k) (hi : k < 19186576) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19055504 131470 10729 shifts22 (by decide) (by decide) shifts22_ok covered22.property k lo hi

def shifts23 : List Nat := [5, 11, 23, 41, 59, 89, 113, 131, 137, 149, 167, 179, 197, 227, 233, 251, 257, 269, 281, 347, 359, 383, 401, 419, 443, 491, 503, 521, 563, 569, 587, 617, 653, 659, 677, 809, 827, 947, 977, 983, 1019, 1049, 1061, 1091, 1097, 1109, 1151, 1163, 1193]

theorem shifts23_ok : shifts23.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered23 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19186576 131470 10766) shifts23) = true} :=
  ⟨(), by decide +kernel⟩

theorem window23 (k : Nat) (lo : 19186576 ≤ k) (hi : k < 19317648) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19186576 131470 10766 shifts23 (by decide) (by decide) shifts23_ok covered23.property k lo hi

def shifts24 : List Nat := [5, 11, 17, 47, 53, 59, 71, 89, 101, 107, 113, 131, 149, 179, 191, 227, 233, 239, 251, 263, 317, 347, 353, 383, 419, 443, 449, 461, 491, 503, 521, 587, 593, 647, 659, 683, 761, 809, 821, 827, 857, 929, 1091, 1097, 1187, 1193]

theorem shifts24_ok : shifts24.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered24 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19317648 131470 10802) shifts24) = true} :=
  ⟨(), by decide +kernel⟩

theorem window24 (k : Nat) (lo : 19317648 ≤ k) (hi : k < 19448720) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19317648 131470 10802 shifts24 (by decide) (by decide) shifts24_ok covered24.property k lo hi

def shifts25 : List Nat := [5, 11, 23, 41, 47, 53, 89, 107, 131, 167, 179, 227, 233, 347, 359, 383, 389, 401, 419, 449, 461, 467, 479, 491, 503, 509, 563, 569, 599, 617, 653, 719, 761, 797, 857, 863, 911, 941, 953, 977, 983, 1031, 1049, 1097, 1103, 1151, 1163]

theorem shifts25_ok : shifts25.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered25 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19448720 131470 10838) shifts25) = true} :=
  ⟨(), by decide +kernel⟩

theorem window25 (k : Nat) (lo : 19448720 ≤ k) (hi : k < 19579792) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19448720 131470 10838 shifts25 (by decide) (by decide) shifts25_ok covered25.property k lo hi

def shifts26 : List Nat := [5, 11, 23, 41, 59, 71, 107, 113, 131, 179, 227, 257, 293, 317, 353, 359, 389, 431, 443, 449, 467, 509, 521, 557, 563, 587, 599, 617, 641, 647, 659, 701, 743, 761, 773, 809, 821, 827, 857, 863, 881, 911, 929, 977, 1013, 1049, 1097, 1193]

theorem shifts26_ok : shifts26.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered26 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19579792 131470 10875) shifts26) = true} :=
  ⟨(), by decide +kernel⟩

theorem window26 (k : Nat) (lo : 19579792 ≤ k) (hi : k < 19710864) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19579792 131470 10875 shifts26 (by decide) (by decide) shifts26_ok covered26.property k lo hi

def shifts27 : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 179, 191, 233, 251, 257, 269, 293, 353, 359, 419, 461, 491, 557, 563, 587, 647, 719, 743, 773, 821, 827, 839, 863, 1013, 1031, 1091, 1097, 1109, 1181]

theorem shifts27_ok : shifts27.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered27 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19710864 131470 10911) shifts27) = true} :=
  ⟨(), by decide +kernel⟩

theorem window27 (k : Nat) (lo : 19710864 ≤ k) (hi : k < 19841936) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19710864 131470 10911 shifts27 (by decide) (by decide) shifts27_ok covered27.property k lo hi

def shifts28 : List Nat := [5, 11, 23, 29, 41, 47, 53, 59, 89, 107, 113, 149, 167, 173, 227, 233, 257, 263, 269, 281, 317, 347, 359, 389, 401, 449, 461, 503, 617, 647, 659, 677, 683, 797, 821, 827, 839, 881, 911, 929, 941, 947, 977, 983, 1019, 1091, 1103, 1109, 1151, 1163, 1181]

theorem shifts28_ok : shifts28.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered28 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19841936 131470 10947) shifts28) = true} :=
  ⟨(), by decide +kernel⟩

theorem window28 (k : Nat) (lo : 19841936 ≤ k) (hi : k < 19973008) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19841936 131470 10947 shifts28 (by decide) (by decide) shifts28_ok covered28.property k lo hi

def shifts29 : List Nat := [5, 11, 17, 23, 29, 41, 53, 59, 83, 131, 137, 179, 191, 197, 227, 257, 263, 269, 281, 293, 311, 317, 353, 383, 389, 461, 467, 479, 491, 509, 563, 569, 599, 653, 659, 761, 827, 863, 953, 977, 1031, 1049, 1061, 1091, 1103, 1187]

theorem shifts29_ok : shifts29.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered29 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 19973008 131470 10983) shifts29) = true} :=
  ⟨(), by decide +kernel⟩

theorem window29 (k : Nat) (lo : 19973008 ≤ k) (hi : k < 20104080) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 19973008 131470 10983 shifts29 (by decide) (by decide) shifts29_ok covered29.property k lo hi

def shifts30 : List Nat := [5, 11, 17, 23, 29, 47, 53, 71, 83, 101, 167, 173, 179, 191, 227, 233, 239, 263, 269, 317, 347, 359, 389, 431, 443, 461, 503, 509, 521, 569, 653, 677, 701, 761, 797, 809, 821, 827, 839, 857, 887, 941, 947, 953, 971, 983, 1049, 1109, 1187]

theorem shifts30_ok : shifts30.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered30 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 20104080 131470 11018) shifts30) = true} :=
  ⟨(), by decide +kernel⟩

theorem window30 (k : Nat) (lo : 20104080 ≤ k) (hi : k < 20235152) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 20104080 131470 11018 shifts30 (by decide) (by decide) shifts30_ok covered30.property k lo hi

def shifts31 : List Nat := [5, 11, 17, 29, 53, 71, 83, 107, 131, 137, 149, 179, 197, 227, 233, 239, 251, 269, 293, 317, 347, 359, 383, 449, 467, 479, 491, 503, 521, 557, 563, 569, 593, 647, 659, 683, 719, 743, 827, 839, 881, 929, 971, 1013, 1091, 1181, 1193]

theorem shifts31_ok : shifts31.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered31 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 20235152 131470 11054) shifts31) = true} :=
  ⟨(), by decide +kernel⟩

theorem window31 (k : Nat) (lo : 20235152 ≤ k) (hi : k < 20366224) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 20235152 131470 11054 shifts31 (by decide) (by decide) shifts31_ok covered31.property k lo hi

def shifts32 : List Nat := [5, 17, 47, 101, 107, 113, 131, 191, 227, 233, 251, 281, 359, 389, 401, 419, 431, 443, 449, 503, 521, 563, 569, 587, 593, 617, 647, 659, 677, 683, 773, 809, 827, 839, 857, 863, 881, 887, 929, 947, 971, 977, 1019, 1031, 1091, 1163, 1181]

theorem shifts32_ok : shifts32.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered32 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 20366224 131470 11089) shifts32) = true} :=
  ⟨(), by decide +kernel⟩

theorem window32 (k : Nat) (lo : 20366224 ≤ k) (hi : k < 20497296) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 20366224 131470 11089 shifts32 (by decide) (by decide) shifts32_ok covered32.property k lo hi

def shifts33 : List Nat := [5, 11, 29, 53, 71, 101, 107, 131, 173, 191, 227, 257, 281, 311, 317, 347, 353, 359, 389, 419, 431, 443, 449, 461, 467, 479, 503, 509, 563, 653, 659, 677, 683, 743, 839, 863, 929, 947, 983, 1013, 1019, 1091, 1097, 1109, 1163, 1181, 1187]

theorem shifts33_ok : shifts33.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered33 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 20497296 131470 11125) shifts33) = true} :=
  ⟨(), by decide +kernel⟩

theorem window33 (k : Nat) (lo : 20497296 ≤ k) (hi : k < 20628368) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 20497296 131470 11125 shifts33 (by decide) (by decide) shifts33_ok covered33.property k lo hi

def shifts34 : List Nat := [5, 11, 17, 23, 29, 47, 59, 71, 83, 101, 131, 149, 179, 191, 197, 233, 251, 257, 269, 281, 347, 359, 401, 431, 491, 503, 509, 521, 587, 647, 653, 677, 683, 701, 719, 773, 797, 809, 827, 839, 947, 1013, 1019, 1109, 1151, 1181, 1187]

theorem shifts34_ok : shifts34.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered34 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 20628368 131470 11160) shifts34) = true} :=
  ⟨(), by decide +kernel⟩

theorem window34 (k : Nat) (lo : 20628368 ≤ k) (hi : k < 20759440) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 20628368 131470 11160 shifts34 (by decide) (by decide) shifts34_ok covered34.property k lo hi

def shifts35 : List Nat := [5, 17, 23, 41, 47, 59, 71, 83, 89, 107, 113, 131, 149, 173, 179, 191, 197, 227, 251, 281, 293, 311, 353, 359, 443, 449, 461, 467, 557, 563, 587, 599, 617, 641, 647, 659, 743, 881, 887, 929, 1019, 1049, 1091, 1097, 1103, 1151, 1163, 1181, 1187]

theorem shifts35_ok : shifts35.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered35 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 20759440 131470 11195) shifts35) = true} :=
  ⟨(), by decide +kernel⟩

theorem window35 (k : Nat) (lo : 20759440 ≤ k) (hi : k < 20890512) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 20759440 131470 11195 shifts35 (by decide) (by decide) shifts35_ok covered35.property k lo hi

def shifts36 : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 83, 89, 101, 113, 131, 149, 167, 173, 197, 233, 251, 257, 263, 269, 281, 293, 317, 353, 359, 389, 401, 419, 449, 557, 617, 641, 659, 677, 701, 773, 911, 929, 953, 977, 1019, 1031, 1049, 1091, 1163]

theorem shifts36_ok : shifts36.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered36 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 20890512 131470 11230) shifts36) = true} :=
  ⟨(), by decide +kernel⟩

theorem window36 (k : Nat) (lo : 20890512 ≤ k) (hi : k < 21021584) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 20890512 131470 11230 shifts36 (by decide) (by decide) shifts36_ok covered36.property k lo hi

def shifts37 : List Nat := [5, 23, 29, 41, 47, 53, 59, 83, 107, 113, 137, 149, 167, 179, 191, 197, 233, 239, 251, 269, 281, 293, 347, 389, 419, 431, 503, 509, 563, 593, 599, 641, 647, 653, 659, 677, 761, 797, 881, 911, 941, 947, 971, 1013, 1097, 1151, 1181, 1187, 1193]

theorem shifts37_ok : shifts37.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered37 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21021584 131470 11265) shifts37) = true} :=
  ⟨(), by decide +kernel⟩

theorem window37 (k : Nat) (lo : 21021584 ≤ k) (hi : k < 21152656) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21021584 131470 11265 shifts37 (by decide) (by decide) shifts37_ok covered37.property k lo hi

def shifts38 : List Nat := [5, 17, 23, 29, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 173, 179, 191, 197, 227, 239, 251, 263, 269, 293, 317, 359, 389, 401, 419, 443, 449, 491, 509, 563, 587, 677, 743, 839, 881, 929, 977, 1013, 1061, 1097, 1103, 1151, 1163]

theorem shifts38_ok : shifts38.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered38 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21152656 131470 11300) shifts38) = true} :=
  ⟨(), by decide +kernel⟩

theorem window38 (k : Nat) (lo : 21152656 ≤ k) (hi : k < 21283728) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21152656 131470 11300 shifts38 (by decide) (by decide) shifts38_ok covered38.property k lo hi

def shifts39 : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 167, 173, 197, 233, 263, 317, 347, 401, 443, 491, 509, 521, 569, 587, 599, 617, 641, 659, 719, 743, 761, 773, 827, 839, 857, 911, 1019, 1061, 1091, 1103, 1109, 1181]

theorem shifts39_ok : shifts39.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered39 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21283728 131470 11335) shifts39) = true} :=
  ⟨(), by decide +kernel⟩

theorem window39 (k : Nat) (lo : 21283728 ≤ k) (hi : k < 21414800) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21283728 131470 11335 shifts39 (by decide) (by decide) shifts39_ok covered39.property k lo hi

def shifts40 : List Nat := [5, 23, 47, 53, 71, 89, 101, 107, 137, 149, 167, 227, 239, 251, 257, 269, 293, 317, 347, 353, 383, 431, 443, 479, 491, 503, 569, 587, 653, 677, 683, 701, 773, 809, 821, 827, 857, 881, 911, 929, 953, 983, 1031, 1049, 1103, 1109, 1181, 1187]

theorem shifts40_ok : shifts40.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered40 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21414800 131470 11370) shifts40) = true} :=
  ⟨(), by decide +kernel⟩

theorem window40 (k : Nat) (lo : 21414800 ≤ k) (hi : k < 21545872) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21414800 131470 11370 shifts40 (by decide) (by decide) shifts40_ok covered40.property k lo hi

def shifts41 : List Nat := [5, 11, 17, 29, 53, 71, 83, 89, 107, 113, 149, 173, 347, 359, 383, 389, 419, 431, 443, 449, 467, 491, 503, 509, 563, 587, 599, 617, 641, 647, 653, 659, 683, 743, 761, 827, 839, 857, 881, 887, 941, 971, 983, 1031, 1097, 1151, 1163, 1181, 1187]

theorem shifts41_ok : shifts41.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered41 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21545872 131470 11404) shifts41) = true} :=
  ⟨(), by decide +kernel⟩

theorem window41 (k : Nat) (lo : 21545872 ≤ k) (hi : k < 21676944) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21545872 131470 11404 shifts41 (by decide) (by decide) shifts41_ok covered41.property k lo hi

def shifts42 : List Nat := [5, 11, 17, 41, 53, 59, 71, 89, 107, 113, 137, 149, 173, 179, 239, 263, 269, 293, 317, 347, 359, 419, 431, 461, 467, 509, 557, 569, 617, 641, 647, 653, 659, 701, 743, 773, 797, 821, 881, 887, 941, 953, 971, 983, 1013, 1049, 1091, 1163]

theorem shifts42_ok : shifts42.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered42 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21676944 131470 11438) shifts42) = true} :=
  ⟨(), by decide +kernel⟩

theorem window42 (k : Nat) (lo : 21676944 ≤ k) (hi : k < 21808016) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21676944 131470 11438 shifts42 (by decide) (by decide) shifts42_ok covered42.property k lo hi

def shifts43 : List Nat := [5, 11, 29, 41, 53, 59, 89, 107, 113, 149, 167, 179, 191, 233, 257, 293, 347, 353, 359, 389, 419, 449, 491, 509, 521, 617, 641, 653, 659, 677, 743, 761, 773, 797, 809, 827, 881, 941, 953, 977, 983, 1061, 1091, 1097, 1103, 1109, 1193]

theorem shifts43_ok : shifts43.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered43 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21808016 131470 11473) shifts43) = true} :=
  ⟨(), by decide +kernel⟩

theorem window43 (k : Nat) (lo : 21808016 ≤ k) (hi : k < 21939088) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21808016 131470 11473 shifts43 (by decide) (by decide) shifts43_ok covered43.property k lo hi

def shifts44 : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 113, 131, 137, 149, 167, 179, 251, 263, 293, 317, 359, 383, 389, 443, 461, 479, 503, 521, 617, 647, 659, 683, 701, 743, 773, 797, 821, 857, 881, 971, 1013, 1061, 1091, 1097, 1103]

theorem shifts44_ok : shifts44.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered44 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 21939088 131470 11507) shifts44) = true} :=
  ⟨(), by decide +kernel⟩

theorem window44 (k : Nat) (lo : 21939088 ≤ k) (hi : k < 22070160) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 21939088 131470 11507 shifts44 (by decide) (by decide) shifts44_ok covered44.property k lo hi

def shifts45 : List Nat := [5, 11, 17, 23, 29, 41, 47, 59, 83, 89, 101, 113, 131, 167, 191, 197, 233, 239, 251, 263, 269, 353, 401, 431, 449, 461, 467, 503, 521, 569, 587, 641, 647, 653, 677, 821, 827, 839, 881, 911, 929, 947, 977, 1013, 1019, 1091, 1103, 1163, 1193]

theorem shifts45_ok : shifts45.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered45 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 22070160 131470 11541) shifts45) = true} :=
  ⟨(), by decide +kernel⟩

theorem window45 (k : Nat) (lo : 22070160 ≤ k) (hi : k < 22201232) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 22070160 131470 11541 shifts45 (by decide) (by decide) shifts45_ok covered45.property k lo hi

def shifts46 : List Nat := [5, 17, 41, 47, 59, 71, 83, 89, 101, 107, 113, 167, 227, 233, 239, 257, 269, 281, 293, 347, 353, 383, 401, 419, 431, 443, 449, 491, 509, 521, 593, 617, 641, 647, 653, 659, 701, 719, 809, 953, 977, 1019, 1049, 1091, 1103, 1163, 1193]

theorem shifts46_ok : shifts46.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered46 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 22201232 131470 11575) shifts46) = true} :=
  ⟨(), by decide +kernel⟩

theorem window46 (k : Nat) (lo : 22201232 ≤ k) (hi : k < 22332304) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 22201232 131470 11575 shifts46 (by decide) (by decide) shifts46_ok covered46.property k lo hi

def shifts47 : List Nat := [5, 11, 23, 29, 41, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 227, 233, 263, 269, 281, 293, 311, 317, 353, 389, 443, 449, 461, 467, 479, 503, 569, 617, 641, 647, 659, 677, 773, 827, 863, 881, 929, 941, 1109, 1181, 1187, 1193]

theorem shifts47_ok : shifts47.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def covered47 : {_u : Unit //
    isZero (uncovered (mults 1 17) (sieveTo 22332304 131470 11609) shifts47) = true} :=
  ⟨(), by decide +kernel⟩

theorem window47 (k : Nat) (lo : 22332304 ≤ k) (hi : k < 22463376) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 22332304 131470 11609 shifts47 (by decide) (by decide) shifts47_ok covered47.property k lo hi

theorem cover (k : Nat) (lo : 16171919 < k) (hi : k ≤ 22463375) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime := by
  by_cases h24 : k < 19317648
  · by_cases h12 : k < 17744784
    · by_cases h6 : k < 16958352
      · by_cases h3 : k < 16565136
        · by_cases h1 : k < 16302992
          · exact window0 k (by omega) (by omega)
          · by_cases h2 : k < 16434064
            · exact window1 k (by omega) (by omega)
            · exact window2 k (by omega) (by omega)
        · by_cases h4 : k < 16696208
          · exact window3 k (by omega) (by omega)
          · by_cases h5 : k < 16827280
            · exact window4 k (by omega) (by omega)
            · exact window5 k (by omega) (by omega)
      · by_cases h9 : k < 17351568
        · by_cases h7 : k < 17089424
          · exact window6 k (by omega) (by omega)
          · by_cases h8 : k < 17220496
            · exact window7 k (by omega) (by omega)
            · exact window8 k (by omega) (by omega)
        · by_cases h10 : k < 17482640
          · exact window9 k (by omega) (by omega)
          · by_cases h11 : k < 17613712
            · exact window10 k (by omega) (by omega)
            · exact window11 k (by omega) (by omega)
    · by_cases h18 : k < 18531216
      · by_cases h15 : k < 18138000
        · by_cases h13 : k < 17875856
          · exact window12 k (by omega) (by omega)
          · by_cases h14 : k < 18006928
            · exact window13 k (by omega) (by omega)
            · exact window14 k (by omega) (by omega)
        · by_cases h16 : k < 18269072
          · exact window15 k (by omega) (by omega)
          · by_cases h17 : k < 18400144
            · exact window16 k (by omega) (by omega)
            · exact window17 k (by omega) (by omega)
      · by_cases h21 : k < 18924432
        · by_cases h19 : k < 18662288
          · exact window18 k (by omega) (by omega)
          · by_cases h20 : k < 18793360
            · exact window19 k (by omega) (by omega)
            · exact window20 k (by omega) (by omega)
        · by_cases h22 : k < 19055504
          · exact window21 k (by omega) (by omega)
          · by_cases h23 : k < 19186576
            · exact window22 k (by omega) (by omega)
            · exact window23 k (by omega) (by omega)
  · by_cases h36 : k < 20890512
    · by_cases h30 : k < 20104080
      · by_cases h27 : k < 19710864
        · by_cases h25 : k < 19448720
          · exact window24 k (by omega) (by omega)
          · by_cases h26 : k < 19579792
            · exact window25 k (by omega) (by omega)
            · exact window26 k (by omega) (by omega)
        · by_cases h28 : k < 19841936
          · exact window27 k (by omega) (by omega)
          · by_cases h29 : k < 19973008
            · exact window28 k (by omega) (by omega)
            · exact window29 k (by omega) (by omega)
      · by_cases h33 : k < 20497296
        · by_cases h31 : k < 20235152
          · exact window30 k (by omega) (by omega)
          · by_cases h32 : k < 20366224
            · exact window31 k (by omega) (by omega)
            · exact window32 k (by omega) (by omega)
        · by_cases h34 : k < 20628368
          · exact window33 k (by omega) (by omega)
          · by_cases h35 : k < 20759440
            · exact window34 k (by omega) (by omega)
            · exact window35 k (by omega) (by omega)
    · by_cases h42 : k < 21676944
      · by_cases h39 : k < 21283728
        · by_cases h37 : k < 21021584
          · exact window36 k (by omega) (by omega)
          · by_cases h38 : k < 21152656
            · exact window37 k (by omega) (by omega)
            · exact window38 k (by omega) (by omega)
        · by_cases h40 : k < 21414800
          · exact window39 k (by omega) (by omega)
          · by_cases h41 : k < 21545872
            · exact window40 k (by omega) (by omega)
            · exact window41 k (by omega) (by omega)
      · by_cases h45 : k < 22070160
        · by_cases h43 : k < 21808016
          · exact window42 k (by omega) (by omega)
          · by_cases h44 : k < 21939088
            · exact window43 k (by omega) (by omega)
            · exact window44 k (by omega) (by omega)
        · by_cases h46 : k < 22201232
          · exact window45 k (by omega) (by omega)
          · by_cases h47 : k < 22332304
            · exact window46 k (by omega) (by omega)
            · exact window47 k (by omega) (by omega)

end OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi _ _
  exact OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.cover k lo hi

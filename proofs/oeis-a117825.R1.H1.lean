import OMAReductions.R_oeis_a117825_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a117825_R1.H1 := by
  intro h q hh hd hq hqh hqd
  set d := OMA.S_oeis_a117825.dist h with hdef
  have hne : {d : ℕ | (h + d).Prime ∨ (d ≤ h ∧ (h - d).Prime)}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes h
    exact ⟨p - h, Or.inl (by rwa [Nat.add_sub_cancel' hp1])⟩
  have hmem : (h + d).Prime ∨ (d ≤ h ∧ (h - d).Prime) := Nat.sInf_mem hne
  have hmin : ∀ m, ((h + m).Prime ∨ (m ≤ h ∧ (h - m).Prime)) → d ≤ m :=
    fun m hm => Nat.sInf_le hm
  have hqle : q ≤ h := Nat.le_of_dvd (by omega) hqh
  have hdq : q ≤ d := Nat.le_of_dvd (by omega) hqd
  rcases hmem with hp | ⟨hdh, hp⟩
  · have h1 : q ∣ h + d := dvd_add hqh hqd
    have := (Nat.prime_dvd_prime_iff_eq hq hp).1 h1
    omega
  · have h1 : q ∣ h - d := Nat.dvd_sub hqh hqd
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).1 h1
    obtain ⟨p, hpp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
    by_cases hph : p ≤ h
    · have := hmin (h - p) (Or.inr ⟨by omega, by rwa [show h - (h - p) = p by omega]⟩)
      omega
    · have := hmin (p - h) (Or.inl (by rwa [show h + (p - h) = p by omega]))
      omega

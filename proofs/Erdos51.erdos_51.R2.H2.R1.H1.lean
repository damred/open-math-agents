import OMAReductions.R_Erdos51_erdos_51_R2_H2_R1
import Mathlib.Tactic.Ring

-- Credit: @damred

namespace EulerProduct51

/-- Bernoulli's inequality with denominators cleared. -/
private theorem bernoulli (a n : ℕ) : (a + n) * a ^ n ≤ a * (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (a + (n + 1)) * a ^ (n + 1)
          ≤ (a + (n + 1)) * a ^ (n + 1) + n * a ^ n := Nat.le_add_right _ _
      _ = (a + n) * a ^ n * (a + 1) := by ring
      _ ≤ a * (a + 1) ^ n * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = a * (a + 1) ^ (n + 1) := by rw [pow_succ, Nat.mul_assoc]

/-- Every full block of p exponents supplies a factor of two. -/
private theorem primeBound (m p : ℕ) (hp : p.Prime) :
    2 ^ (m / p) * (p - 1) ^ m ≤ p ^ m := by
  have hp2 := hp.two_le
  have block : 2 * (p - 1) ^ p ≤ p ^ p := by
    apply Nat.le_of_mul_le_mul_left (c := p - 1) _ (by omega)
    rw [← Nat.mul_assoc]
    have h := bernoulli (p - 1) p
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact (Nat.mul_le_mul_right _ (show (p - 1) * 2 ≤ p - 1 + p by omega)).trans h
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left block (m / p))
    (Nat.pow_le_pow_left (Nat.sub_le p 1) (m % p))
  rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc,
    ← Nat.pow_add, ← Nat.pow_add, Nat.div_add_mod] at h

end EulerProduct51

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R2_H2_R1.H1 := by
  intro k S hp hk
  let m := S.card + 1
  have h : (∏ p ∈ S, 2 ^ (m / p) * (p - 1) ^ m) ≤ ∏ p ∈ S, p ^ m :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hmem => EulerProduct51.primeBound m p (hp p hmem))
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow,
    Finset.prod_pow] at h
  have bound : (2 ^ k * ∏ p ∈ S, (p - 1)) ^ m ≤ (∏ p ∈ S, p) ^ m := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans h
  exact Nat.le_of_not_gt fun hlt =>
    (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero _))

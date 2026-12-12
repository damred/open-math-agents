import OMAStatements.S_oeis_a103990

/-!
Use a finite difference in two indices.  V n t b c is the endpoint functional
on (E - 1 + x H)^n E^b (x H)^c / x^(2t), where E is exp(-x²) and H is
the scaled error function. In the integration-by-parts identity the two
derivative terms from each copy of E - 1 + x H cancel. This leaves an
induction in the weight 2n+c involving only three adjacent levels.
-/

open OMA.S_oeis_a103990 Finset
namespace CubeMoment

def F (t b c : ℕ) : ℚ := evalTerm ((c : ℤ) - 2 * t) b c

def V : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, t, b, c => F t b c
  | n+1, t, b, c => V n t (b+1) c + V n t b (c+1) - V n t b c

lemma F_zero (t b c : ℕ) (h : t < c) : F t b c = 0 := by
  induction t generalizing b c with
  | zero =>
    unfold F
    rw [evalTerm]
    simp [show c ≠ 0 by omega, show (c : ℤ) ≠ -1 by omega, show ¬ (c : ℤ) < -1 by omega]
  | succ t ih =>
    unfold F
    rw [evalTerm]
    have h₁ := ih b c (by omega)
    have h₂ := ih (b+1) (c-1) (by omega)
    unfold F at h₁ h₂
    rw [show (c : ℤ) - 2 * ↑(t+1) + 2 = ↑c - 2 * ↑t by omega,
        show (c : ℤ) - 2 * ↑(t+1) + 1 = ↑(c-1 : ℕ) - 2 * ↑t by omega]
    simp [h₁, h₂, show c ≠ 0 by omega, show c ≠ 1 by omega]

lemma V_zero (n t b c : ℕ) (h : t < c) : V n t b c = 0 := by
  induction n generalizing b c with
  | zero => exact F_zero t b c h
  | succ n ih => rw [V, ih _ _ h, ih b (c+1) (by omega), ih b c h]; ring

lemma F_eq (t b c : ℕ) (ht : 2 ≤ t) :
    (2 * (t : ℚ) - c - 1) * F t b c =
      -2 * b * F (t-1) b c + 2 * c * F (t-1) (b+1) (c-1) := by
  by_cases hc : t < c
  · rw [F_zero _ _ _ hc, F_zero (t-1) b c (by omega),
        F_zero (t-1) (b+1) (c-1) (by omega)]
    ring
  have hm : (c : ℤ) - 2 * t < -1 := by omega
  have hd : ((c : ℤ) - 2 * t + 1 : ℤ) ≠ 0 := by omega
  have hd' : (c : ℚ) - 2 * t + 1 ≠ 0 := by exact_mod_cast hd
  unfold F
  rw [evalTerm]
  by_cases hb : 0 < b ∨ 0 < c
  · rw [if_pos ⟨hm, hb⟩, show (c : ℤ) - 2 * t + 2 = ↑c - 2 * ↑(t-1 : ℕ) by omega]
    by_cases hc' : 0 < c
    · rw [if_pos hc']
      rw [show (c : ℤ) - 2 * t + 1 = ↑(c-1 : ℕ) - 2 * ↑(t-1 : ℕ) by omega]
      have hd'' : ((c-1 : ℕ) : ℚ) - 2 * ↑(t-1 : ℕ) ≠ 0 := by
        rw [Nat.cast_sub hc', Nat.cast_sub (by omega : 1 ≤ t)]
        push_cast
        grind
      push_cast
      rw [show 2 * (t : ℚ) - c - 1 = -(((c-1 : ℕ) : ℚ) - 2 * ↑(t-1 : ℕ)) by
        rw [Nat.cast_sub hc', Nat.cast_sub (by omega : 1 ≤ t)]
        push_cast
        ring]
      split
      · field_simp; ring
      · have : b = 0 := by omega
        subst b
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
        field_simp
    · have hcz : c = 0 := by omega
      subst c
      simp only [if_pos (show 0 < b by omega), Nat.lt_irrefl, if_false]
      push_cast at *
      field_simp
      ring
  · have hbz : b = 0 := by omega
    have hcz : c = 0 := by omega
    subst b c
    simp [show t ≠ 0 by omega]

lemma V_eq (n t b c : ℕ) (ht : 2 ≤ t) :
    (2 * (t : ℚ) - c - 1) * V n t b c =
      n * V (n-1) t b (c+1) - 2 * b * V n (t-1) b c +
      2 * c * V n (t-1) (b+1) (c-1) := by
  induction n generalizing b c with
  | zero =>
    simpa [V, neg_mul] using F_eq t b c ht
  | succ n ih =>
    have h₁ := ih (b+1) c
    have h₂ := ih b (c+1)
    have h₃ := ih b c
    have hn : (n : ℚ) * V n t b (c+1) =
        n * (V (n-1) t (b+1) (c+1) + V (n-1) t b (c+1+1) - V (n-1) t b (c+1)) := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, V]
    have hc : (c : ℚ) * V n (t-1) (b+1) (c-1+1) = c * V n (t-1) (b+1) c := by
      cases c <;> simp
    simp only [V.eq_2, Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at *
    linear_combination h₁ + h₂ - h₃ - hn - 2 * hc

def U (n t c : ℕ) := V n t 0 c

lemma U_eq (n t c : ℕ) (ht : 2 ≤ t) :
    (2 * (t : ℚ) - c - 1) * U n t c =
      n * U (n-1) t (c+1) +
      2 * c * (U (n+1) (t-1) (c-1) - U n (t-1) c + U n (t-1) (c-1)) := by
  unfold U
  rw [V_eq _ _ _ _ ht, V.eq_2]
  cases c <;> simp only [Nat.add_sub_cancel, Nat.cast_zero] <;> ring

lemma F10 (b : ℕ) : F 1 b 0 = -2 * b := by
  unfold F
  rw [evalTerm]
  cases b with
  | zero => norm_num
  | succ b =>
    norm_num
    rw [evalTerm]
    norm_num
    ring

lemma F11 (b : ℕ) : F 1 b 1 = 2 := by
  unfold F
  rw [evalTerm]
  norm_num

lemma V1 (n b c : ℕ) : V (n+1) 1 b c = 0 := by
  induction n generalizing b c with
  | zero =>
    simp only [V]
    match c with
    | 0 => rw [F10, F11, F10]; push_cast; ring
    | 1 => rw [F11, F_zero 1 b 2 (by omega), F11]; ring
    | k+2 =>
      rw [F_zero 1 _ (k+2) (by omega), F_zero 1 _ (k+2+1) (by omega),
        F_zero 1 _ (k+2) (by omega)]
      ring
  | succ n ih => rw [V, ih, ih, ih]; ring

lemma low (n t c : ℕ) (h : 0 < t) (h' : t < n+c) : U n t c = 0 := by
  induction t using Nat.strong_induction_on generalizing n c with
  | h t ih =>
    by_cases ht : 2 ≤ t
    · induction n generalizing c with
      | zero => exact V_zero _ _ _ _ (by omega)
      | succ n hn =>
        by_cases hc : t < c
        · exact V_zero _ _ _ _ hc
        have hn' := U_eq (n+1) t c ht
        rw [Nat.add_sub_cancel, hn (c+1) (by omega),
          ih (t-1) (by omega) (n+1+1) (c-1) (by omega) (by omega),
          ih (t-1) (by omega) (n+1) c (by omega) (by omega),
          ih (t-1) (by omega) (n+1) (c-1) (by omega) (by omega)] at hn'
        have hd : 2*(t : ℚ) - c - 1 ≠ 0 := by
          have : (c : ℚ)+1 < 2*t := by exact_mod_cast (show c+1 < 2*t by omega)
          linarith
        apply (mul_eq_zero.mp _).resolve_left hd
        rw [hn']
        ring
    · have : t = 1 := by omega
      subst t
      cases n with
      | zero => exact V_zero _ _ _ _ (by omega)
      | succ n => exact V1 n 0 c

def R (n m : ℚ) : ℚ := m - 2*n/(m-1)

def P (n m : ℚ) : ℚ :=
  (20*n - 6*n^2 - 10*m + 5*m*n + 3*m^2*n - 2*m^3 - (8*n+16*n^2)/m) / (6*(m+1))

lemma R_step (n c m : ℚ) (hm : 2 < m) (he : m = 2*n+c) :
    (m-1)*R n m = 2*n*R (n-1) (m-1) + c*R n (m-1) := by
  have h₁ : m-1 ≠ 0 := by linarith
  have h₂ : m-1-1 ≠ 0 := by linarith
  rw [show c = m-2*n by linarith]
  unfold R
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma P_step (n c m : ℚ) (hm : 1 < m) (he : m = 2*n+c) :
    (m+1)*P n m = 2*n*P (n-1) (m-1) +
      c*(P n (m-1) + R (n+1) (m+1) - 2*R n m) := by
  have h₁ : m-1 ≠ 0 := by linarith
  have h₂ : m+1 ≠ 0 := by linarith
  have h₃ : m ≠ 0 := by linarith
  rw [show c = m-2*n by linarith]
  unfold R P
  rw [sub_add_cancel, add_sub_cancel_right]
  field_simp
  ring

lemma regular (n c : ℕ) (h : 0 < n+c) :
    U n (n+c) c = 2^c * R n (2*n+c) := by
  by_cases hw : 2 < 2*n+c
  · have ht : 2 ≤ n+c := by omega
    let m : ℚ := 2*n+c
    have hm : 2 < m := by unfold m; exact_mod_cast hw
    have h₁ : (n : ℚ) * U (n-1) (n+c) (c+1) = n * (2^(c+1) * R (n-1) (m-1)) := by
      by_cases hn : n = 0
      · simp [hn]
      rw [show n+c = (n-1)+(c+1) by omega, regular (n-1) (c+1) (by omega),
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      rw [show 2*((n : ℚ)-1) + (↑c+1) = m-1 by unfold m; ring]
    have h₂ : 2 * (c : ℚ) * U n (n+c-1) (c-1) = c * (2^c * R n (m-1)) := by
      by_cases hc : c = 0
      · simp [hc]
      rw [show n+c-1 = n+(c-1) by omega, regular n (c-1) (by omega),
        Nat.cast_sub (by omega : 1 ≤ c)]
      push_cast
      rw [show 2*(n : ℚ)+(↑c-1) = m-1 by unfold m; ring]
      have hp : (2 : ℚ)^c = 2^(c-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp]
      ring
    have e := U_eq n (n+c) c ht
    rw [low (n+1) (n+c-1) (c-1) (by omega) (by omega),
      low n (n+c-1) c (by omega) (by omega), sub_zero, zero_add, h₁, h₂] at e
    push_cast at e
    rw [show 2*((n : ℚ)+c) - c - 1 = m-1 by unfold m; ring, pow_succ] at e
    change U n (n+c) c = 2^c * R n m
    apply mul_left_cancel₀ (show m-1 ≠ 0 by linarith)
    rw [e]
    linear_combination -(2 : ℚ)^c * R_step n c m hm rfl
  · have cases : (n = 0 ∧ c = 1) ∨ (n = 0 ∧ c = 2) ∨ (n = 1 ∧ c = 0) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num [U, V, F11, R]
    · change F 2 0 2 = _
      have e := F_eq 2 0 2 (by omega)
      norm_num [F11] at e
      norm_num [R]
      linarith
    · norm_num [U, V1, R]
termination_by 2*n+c
decreasing_by all_goals omega

lemma pole (n c : ℕ) (h : 0 < n+c) :
    U n (n+c+1) c = 2^c * P n (2*n+c) := by
  by_cases hw : 1 < 2*n+c
  · have ht : 2 ≤ n+c+1 := by omega
    let m : ℚ := 2*n+c
    have hm : 1 < m := by unfold m; exact_mod_cast hw
    have h₁ : (n : ℚ) * U (n-1) (n+c+1) (c+1) = n * (2^(c+1) * P (n-1) (m-1)) := by
      by_cases hn : n = 0
      · simp [hn]
      rw [show n+c = (n-1)+(c+1) by omega, pole (n-1) (c+1) (by omega),
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      rw [show 2*((n : ℚ)-1) + (↑c+1) = m-1 by unfold m; ring]
    have h₂ : 2 * (c : ℚ) * U n (n+c) (c-1) = c * (2^c * P n (m-1)) := by
      by_cases hc : c = 0
      · simp [hc]
      rw [show n+c = n+(c-1)+1 by omega, pole n (c-1) (by omega),
        Nat.cast_sub (by omega : 1 ≤ c)]
      push_cast
      rw [show 2*(n : ℚ)+(↑c-1) = m-1 by unfold m; ring]
      have hp : (2 : ℚ)^c = 2^(c-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp]
      ring
    have h₃ : 2 * (c : ℚ) * U (n+1) (n+c) (c-1) = c * (2^c * R (n+1) (m+1)) := by
      by_cases hc : c = 0
      · simp [hc]
      rw [show n+c = (n+1)+(c-1) by omega, regular (n+1) (c-1) (by omega),
        Nat.cast_sub (by omega : 1 ≤ c)]
      push_cast
      rw [show 2*((n : ℚ)+1)+(↑c-1) = m+1 by unfold m; ring]
      have hp : (2 : ℚ)^c = 2^(c-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp]
      ring
    have e := U_eq n (n+c+1) c ht
    rw [Nat.add_sub_cancel, h₁, mul_add, mul_sub, h₂, h₃, regular n c h] at e
    push_cast at e
    rw [show 2*((n : ℚ)+c+1) - c - 1 = m+1 by unfold m; ring, pow_succ] at e
    change U n (n+c+1) c = 2^c * P n m
    apply mul_left_cancel₀ (show m+1 ≠ 0 by linarith)
    rw [e]
    change _ + (_ - 2 * (c : ℚ) * (2^c * R n m) + _) = _
    linear_combination -(2 : ℚ)^c * P_step n c m hm rfl
  · have hn : n = 0 := by omega
    have hc : c = 1 := by omega
    subst n c
    change F 2 0 1 = _
    have e := F_eq 2 0 1 (by omega)
    norm_num [F10] at e
    norm_num [P]
    linarith
termination_by 2*n+c
decreasing_by all_goals omega

/- Pascal expansion of the iterated difference, matching the two sums in the statement. -/
def S (n : ℕ) (f : ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (n+1), (n.choose i : ℚ) * f i (n-i)

lemma S_succ (n : ℕ) (f : ℕ → ℕ → ℚ) :
    S (n+1) f = S n (fun i j => f (i+1) j) + S n (fun i j => f i (j+1)) := by
  unfold S
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, add_assoc]
  congr 1
  rw [sum_range_succ, sum_range_succ' (fun i => (n.choose i : ℚ) * f i (n-i+1))]
  simp only [Nat.choose_eq_zero_of_lt (show n < n+1 by omega), Nat.cast_zero, zero_mul,
    add_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show n-(i+1)+1 = n-i by omega]

lemma S_sub (n : ℕ) (f g : ℕ → ℕ → ℚ) :
    S n (fun i j => f i j - g i j) = S n f - S n g := by
  simp [S, mul_sub, sum_sub_distrib]

def H (n t b c : ℕ) : ℚ := S n (fun i j => (-1)^j * F t b (c+i))

lemma H_succ (n t b c : ℕ) :
    H (n+1) t b c = H n t b (c+1) - H n t b c := by
  unfold H
  rw [S_succ]
  simp only [S, pow_succ, mul_one, neg_mul, mul_neg, sum_neg_distrib,
    sub_eq_add_neg, Nat.add_assoc, Nat.add_comm 1]

lemma expand (n t b c : ℕ) :
    V n t b c = S n (fun i j => H j t (b+i) c) := by
  induction n generalizing b c with
  | zero => simp [S, H, V]
  | succ n ih =>
    rw [V, ih, ih, ih, S_succ]
    simp only [H_succ, Nat.add_assoc, Nat.add_comm 1]
    rw [S_sub n (fun i j => H j t (b+i) (c+1)) (fun i j => H j t (b+i) c)]
    ring

lemma endpoint (n : ℕ) : sqrtPiI0 n = -U n (n+1) 0 := by
  unfold sqrtPiI0 U
  rw [expand, show evalTerm (-2) 0 0 = 0 by rw [evalTerm]; norm_num, zero_sub]
  congr 1
  unfold S H
  simp only [S, zero_add, mul_sum, Nat.cast_mul, ← mul_assoc, F]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show n+1-i = n-i+1 by omega]
  apply sum_congr rfl
  intro j hj
  rw [show (j : ℤ) - 2 * n - 2 = ↑j - 2 * ↑(n+1) by omega]

end CubeMoment

open CubeMoment

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  unfold a b
  rw [Rat.num_div_den, endpoint, pole n 0 (by omega)]
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, P]
  have h : (0 : ℚ) < n := by exact_mod_cast hn
  field_simp
  ring

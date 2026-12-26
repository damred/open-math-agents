import OMAReductions.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/mo-161481.lean#L432-L474 (via LTS Wiki)
-- Credit: @damred
-- Source: https://doi.org/10.1017/S0963548312000600 (Witt's question)

/- We use the backward transition operator, starting with the payoff for
missing the optimum. In three dimensions there are only two relevant shapes.
If the weights satisfy strict triangle inequalities the number of ones suffices.
Otherwise we distinguish the largest bit. The only tie that can alter the
payoff in this second case is the exchange of that bit for both smaller bits.
An invariant on three entries of the payoff table controls that exchange. -/

namespace CubeTail

open OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039

abbrev Bits (n : ℕ) := Fin n → Bool

variable {n : ℕ}

noncomputable def back (f : Bits n → ℝ) (p : ℝ) (g : Bits n → ℝ) (x : Bits n) : ℝ :=
  ∑ y, mutProb p x y * (if f x ≤ f y then g y else g x)

noncomputable def miss (f : Bits n → ℝ) (p : ℝ) : ℕ → Bits n → ℝ
  | 0 => fun x => if x = (fun _ => true) then 0 else 1
  | t+1 => back f p (miss f p t)

theorem shift (f : Bits n → ℝ) (p : ℝ) (k : ℕ) (g : Bits n → ℝ) :
    (∑ z, law f p (k+1) z * g z) = ∑ x, law f p k x * back f p g x := by
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  apply congrArg (fun r : ℝ => law f p k x * r)
  rw [Finset.sum_comm]
  unfold back
  refine Finset.sum_congr rfl ?_
  intro y _
  by_cases h : f x ≤ f y <;> simp [h, mul_ite, ite_mul]

theorem dual (f : Bits n → ℝ) (p : ℝ) (t : ℕ) :
    tail f p t = ∑ x, (1 / 2 ^ n) * miss f p t x := by
  have pair (a b : ℕ) : (∑ x, law f p a x * miss f p b x) = tail f p (a+b) := by
    induction b generalizing a with
    | zero =>
      simp [miss, tail, Finset.sum_filter, mul_ite, ne_eq, ite_not]
    | succ b ih =>
      rw [miss, ← shift, ih, show a+1+b = a+(b+1) by omega]
  simpa only [law, zero_add] using (pair 0 t).symm

theorem mono (f : Bits n → ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {g h : Bits n → ℝ} (hg : ∀ x, g x ≤ h x) (x : Bits n) :
    back f p g x ≤ back f p h x := by
  unfold back
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left
  · split <;> apply hg
  · unfold mutProb
    apply Finset.prod_nonneg
    intro i _
    split
    · exact sub_nonneg.mpr h1
    · exact h0

theorem compare_miss (f g : Bits n → ℝ) (p : ℝ) (t : ℕ)
    (h : ∀ x, miss f p t x ≤ miss g p t x) : tail f p t ≤ tail g p t := by
  rw [dual, dual]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity)

def reindex (e : Equiv.Perm (Fin n)) : Bits n ≃ Bits n where
  toFun x := fun i => x (e i)
  invFun x := fun i => x (e.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem permute (w : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (p : ℝ) (t : ℕ) :
    tail (linear w) p t = tail (linear (fun i => w (e i))) p t := by
  let f := linear (fun i => w (e i))
  have val (x : Bits n) : f (reindex e x) = linear w x :=
    Equiv.sum_comp e (fun i => if x i then w i else 0)
  have prob (x y : Bits n) : mutProb p (reindex e x) (reindex e y) = mutProb p x y :=
    Equiv.prod_comp e (fun i => if x i = y i then 1 - p else p)
  have hm (r : ℕ) (x : Bits n) :
      miss (linear w) p r x = miss f p r (reindex e x) := by
    induction r generalizing x with
    | zero =>
      have he : reindex e x = (fun _ => true) ↔ x = (fun _ => true) :=
        by
          change reindex e x = reindex e (fun _ => true) ↔ _
          exact (reindex e).injective.eq_iff
      simp only [miss, he]
    | succ r ih =>
      simp only [miss, back]
      refine Fintype.sum_equiv (reindex e) _ _ ?_
      intro y
      rw [prob, val, val, ih x, ih y]
  rw [dual, dual]
  exact Fintype.sum_equiv (reindex e) _ _ fun x => congrArg (fun r => (1 / 2 ^ n : ℝ) * r) (hm t x)


def b1 (a : Bool) : Bits 1 := ![a]

theorem cases1 (x : Bits 1) : ∃ a, x = b1 a :=
  ⟨x 0, by funext i; fin_cases i <;> rfl⟩

theorem ones1 (a : Bool) : b1 a = (fun _ => true) ↔ a = true := by
  constructor
  · intro h
    exact congrFun h 0
  · rintro rfl
    funext i
    fin_cases i <;> rfl

theorem sum1 (f : Bits 1 → ℝ) :
    (∑ x, f x) = (f (b1 true) + f (b1 false)) := by
  let e : (Bool) ≃ Bits 1 :=
    { toFun := fun z => b1 z
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp f]
  simp only [Fintype.sum_bool]
  <;> rfl

theorem val1 (w : Fin 1 → ℝ) (a : Bool) :
    linear w (b1 a) = (if a then w 0 else 0) := by
  unfold linear
  rw [Fin.sum_univ_one]
  <;> rfl

theorem prob1 (p : ℝ) (a a' : Bool) :
    mutProb p (b1 a) (b1 a') =
      (if a = a' then 1-p else p) := by
  unfold mutProb
  rw [Fin.prod_univ_one]
  <;> rfl

def b2 (a b : Bool) : Bits 2 := ![a, b]

theorem cases2 (x : Bits 2) : ∃ a b, x = b2 a b :=
  ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩

theorem ones2 (a b : Bool) : b2 a b = (fun _ => true) ↔ a = true ∧ b = true := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i <;> rfl

theorem sum2 (f : Bits 2 → ℝ) :
    (∑ x, f x) = ((f (b2 true true) + f (b2 true false)) + (f (b2 false true) + f (b2 false false))) := by
  let e : (Bool × Bool) ≃ Bits 2 :=
    { toFun := fun z => b2 z.1 z.2
      invFun := fun x => (x 0, x 1)
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  <;> rfl

theorem val2 (w : Fin 2 → ℝ) (a b : Bool) :
    linear w (b2 a b) = (if a then w 0 else 0) + (if b then w 1 else 0) := by
  unfold linear
  rw [Fin.sum_univ_two]
  <;> rfl

theorem prob2 (p : ℝ) (a b a' b' : Bool) :
    mutProb p (b2 a b) (b2 a' b') =
      (if a = a' then 1-p else p) * (if b = b' then 1-p else p) := by
  unfold mutProb
  rw [Fin.prod_univ_two]
  <;> rfl

def b3 (a b c : Bool) : Bits 3 := ![a, b, c]

theorem cases3 (x : Bits 3) : ∃ a b c, x = b3 a b c :=
  ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩

theorem ones3 (a b c : Bool) : b3 a b c = (fun _ => true) ↔ a = true ∧ b = true ∧ c = true := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    funext i
    fin_cases i <;> rfl

theorem sum3 (f : Bits 3 → ℝ) :
    (∑ x, f x) = (((f (b3 true true true) + f (b3 true true false)) + (f (b3 true false true) + f (b3 true false false))) + ((f (b3 false true true) + f (b3 false true false)) + (f (b3 false false true) + f (b3 false false false)))) := by
  let e : (Bool × Bool × Bool) ≃ Bits 3 :=
    { toFun := fun z => b3 z.1 z.2.1 z.2.2
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  <;> rfl

theorem val3 (w : Fin 3 → ℝ) (a b c : Bool) :
    linear w (b3 a b c) = (if a then w 0 else 0) + (if b then w 1 else 0) + (if c then w 2 else 0) := by
  unfold linear
  rw [Fin.sum_univ_three]
  <;> rfl

theorem prob3 (p : ℝ) (a b c a' b' c' : Bool) :
    mutProb p (b3 a b c) (b3 a' b' c') =
      (if a = a' then 1-p else p) * (if b = b' then 1-p else p) * (if c = c' then 1-p else p) := by
  unfold mutProb
  rw [Fin.prod_univ_three]
  <;> rfl

theorem power_pos (n : ℕ) (i : Fin n) : (0 : ℝ) < 2 ^ i.val := by positivity

set_option maxHeartbeats 1500000 in
theorem one_bit (w : Fin 1 → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) :
    tail (linear w) (1 / 1) t ≤ tail (binVal (n := 1)) (1 / 1) t := by
  apply compare_miss
  induction t with
  | zero => intro x; exact le_rfl
  | succ t ih =>
    intro x
    rw [miss, miss]
    refine le_trans (mono (linear w) (by norm_num) (by norm_num) ih x) ?_
    unfold back
    apply Finset.sum_le_sum
    intro y _
    have h := hw 0
    obtain ⟨a, rfl⟩ := cases1 x
    obtain ⟨b, rfl⟩ := cases1 y
    cases a <;> cases b <;> norm_num [binVal, val1, h, h.le, not_le.mpr h]

set_option maxHeartbeats 2400000 in
theorem two_formula (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) (x : Bits 2) :
    miss (linear w) (1 / 2) t x =
      if x = (fun _ => true) then 0 else (3/4 : ℝ) ^ t := by
  induction t generalizing x with
  | zero => simp [miss]
  | succ t ih =>
    have h0 := hw 0
    have h1 := hw 1
    obtain ⟨a, b, rfl⟩ := cases2 x
    rw [miss, back, sum2]
    cases a <;> cases b <;>
      simp only [ih, prob2, ones2, val2, pow_succ] <;>
      norm_num <;> (try simp) <;> (repeat' first | (exfalso; linarith) | split) <;> ring

theorem two_bit (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) :
    tail (linear w) (1 / 2) t ≤ tail (binVal (n := 2)) (1 / 2) t := by
  apply compare_miss
  intro x
  unfold binVal
  rw [two_formula w hw, two_formula _ (power_pos 2)]

/-- Payoffs for the empty set, a low singleton, the high singleton, the
two low bits, and a pair containing the high bit. The optimum pays zero. -/
structure Pay where
  z : ℝ
  l : ℝ
  h : ℝ
  d : ℝ
  e : ℝ

noncomputable def Pay.read (v : Pay) (x : Bits 3) : ℝ :=
  if x 2 then
    (if x 0 then (if x 1 then 0 else v.e) else (if x 1 then v.e else v.h))
  else
    (if x 0 then (if x 1 then v.d else v.l) else (if x 1 then v.l else v.z))

theorem at3 (v : Pay) (a b c : Bool) :
    v.read (b3 a b c) =
    if c then (if a then (if b then 0 else v.e) else (if b then v.e else v.h))
    else (if a then (if b then v.d else v.l) else (if b then v.l else v.z)) := rfl

theorem start (w : Fin 3 → ℝ) (x : Bits 3) :
    miss (linear w) (1/3) 0 x = (Pay.mk 1 1 1 1 1).read x := by
  obtain ⟨a,b,c,rfl⟩ := cases3 x
  cases a <;> cases b <;> cases c <;> simp [miss, ones3, at3]

/-- Rows with a dominant third bit. The parameter u is the continuation
payoff if mutation proposes exchanging this singleton for the low pair. -/
noncomputable def Pay.next (v : Pay) (u : ℝ) : Pay :=
  ⟨(8*v.z + 8*v.l + 4*v.h + 2*v.d + 4*v.e)/27,
   (14*v.l + 2*v.h + 4*v.d + 5*v.e)/27,
   (16*v.h + 8*v.e + u)/27,
   (18*v.d + 4*v.e + v.h)/27,
   23*v.e/27⟩

set_option maxHeartbeats 10000000 in
theorem heavy_step (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (h : w 0 + w 1 ≤ w 2)
    (v : Pay) (x : Bits 3) :
    back (linear w) (1/3) v.read x =
      (v.next (if w 2 ≤ w 0 + w 1 then v.d else v.h)).read x := by
  have ha := hw 0
  have hb := hw 1
  have hc := hw 2
  obtain ⟨a,b,c,rfl⟩ := cases3 x
  rw [back, sum3]
  cases a <;> cases b <;> cases c <;>
    simp only [prob3, val3, at3, Pay.next] <;> norm_num <;>
    (try simp) <;> (repeat' first | (exfalso; linarith) | split) <;> ring

theorem ref_step (v : Pay) (x : Bits 3) :
    back binVal (1/3) v.read x = (v.next v.h).read x := by
  unfold binVal
  rw [heavy_step _ (power_pos 3) (by norm_num)]
  norm_num

noncomputable def flat (z s p : ℝ) : Pay := ⟨z, s, s, p, p⟩

set_option maxHeartbeats 10000000 in
theorem flat_step (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (h0 : w 0 < w 1 + w 2) (h1 : w 1 < w 0 + w 2) (h2 : w 2 < w 0 + w 1)
    (z s p : ℝ) (x : Bits 3) :
    back (linear w) (1/3) (flat z s p).read x =
      (flat ((8*z+12*s+6*p)/27) ((16*s+9*p)/27) (23*p/27)).read x := by
  have ha := hw 0
  have hb := hw 1
  have hc := hw 2
  obtain ⟨a,b,c,rfl⟩ := cases3 x
  rw [back, sum3]
  cases a <;> cases b <;> cases c <;>
    simp only [prob3, val3, at3, flat] <;> norm_num <;>
    (try simp) <;> (repeat' first | (exfalso; linarith) | split) <;> ring

set_option maxHeartbeats 1500000 in
theorem ordered (v : Pay) {u : ℝ} (hu : u ≤ v.h) (x : Bits 3) :
    (v.next u).read x ≤ (v.next v.h).read x := by
  obtain ⟨a,b,c,rfl⟩ := cases3 x
  cases a <;> cases b <;> cases c <;> simp [at3, Pay.next] <;> linarith

/- At each horizon the third-bit-only payoff dominates the low pair.
The auxiliary upper bound by twice the high-pair payoff closes the induction. -/
set_option maxHeartbeats 1500000 in
theorem heavy_bound (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (h : w 0 + w 1 ≤ w 2)
    (t : ℕ) :
    ∃ v : Pay, 0 ≤ v.e ∧ v.d ≤ v.h ∧ v.h ≤ 2*v.e ∧
      (∀ x, miss (linear w) (1/3) t x ≤ v.read x) ∧
      (∀ x, miss binVal (1/3) t x = v.read x) := by
  induction t with
  | zero =>
    refine ⟨⟨1,1,1,1,1⟩, by norm_num, le_rfl, by norm_num, ?_, ?_⟩
    · exact fun x => (start w x).le
    · exact fun x => start (fun i => 2 ^ i.val) x
  | succ t ih =>
    obtain ⟨v, he, hd, hh, hv, href⟩ := ih
    refine ⟨v.next v.h, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [Pay.next]; linarith
    · dsimp [Pay.next]; linarith
    · dsimp [Pay.next]; linarith
    · intro x
      rw [miss]
      refine le_trans (mono (linear w) (by norm_num) (by norm_num) hv x) ?_
      rw [heavy_step w hw h]
      apply ordered
      split
      · exact hd
      · exact le_rfl
    · intro x
      rw [miss, funext href, ref_step]

set_option maxHeartbeats 1500000 in
theorem flat_le (z s p : ℝ) (hp : p ≤ s) (x : Bits 3) :
    (flat ((8*z+12*s+6*p)/27) ((16*s+9*p)/27) (23*p/27)).read x ≤
      back binVal (1/3) (flat z s p).read x := by
  rw [ref_step]
  obtain ⟨a,b,c,rfl⟩ := cases3 x
  cases a <;> cases b <;> cases c <;>
    simp [at3, flat, Pay.next] <;> linarith

theorem flat_bound (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (h0 : w 0 < w 1 + w 2) (h1 : w 1 < w 0 + w 2) (h2 : w 2 < w 0 + w 1)
    (t : ℕ) :
    ∃ z s p : ℝ, 0 ≤ p ∧ p ≤ s ∧
      (∀ x, miss (linear w) (1/3) t x = (flat z s p).read x) ∧
      (∀ x, (flat z s p).read x ≤ miss binVal (1/3) t x) := by
  induction t with
  | zero =>
    refine ⟨1,1,1, by norm_num, le_rfl, start w, ?_⟩
    intro x
    exact (start (fun i => 2 ^ i.val) x).symm.le
  | succ t ih =>
    obtain ⟨z,s,p,hp,hs,hv,href⟩ := ih
    refine ⟨(8*z+12*s+6*p)/27, (16*s+9*p)/27, 23*p/27, by linarith, by linarith, ?_, ?_⟩
    · intro x
      rw [miss, funext hv, flat_step w hw h0 h1 h2]
    · intro x
      rw [miss]
      exact le_trans (flat_le z s p hs x)
        (mono binVal (by norm_num) (by norm_num) href x)

theorem heavy (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (h : w 0 + w 1 ≤ w 2)
    (t : ℕ) : tail (linear w) (1/3) t ≤ tail (binVal (n := 3)) (1/3) t := by
  obtain ⟨v, _, _, _, hv, href⟩ := heavy_bound w hw h t
  apply compare_miss
  intro x
  rw [href]
  exact hv x

theorem three_bit (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (t : ℕ) : tail (linear w) (1/3) t ≤ tail (binVal (n := 3)) (1/3) t := by
  by_cases h0 : w 0 < w 1 + w 2
  · by_cases h1 : w 1 < w 0 + w 2
    · by_cases h2 : w 2 < w 0 + w 1
      · obtain ⟨z, s, p, _, _, hv, href⟩ := flat_bound w hw h0 h1 h2 t
        apply compare_miss
        intro x
        rw [hv]
        exact href x
      · exact heavy w hw (le_of_not_gt h2) t
    · rw [permute w (Equiv.swap 1 2)]
      refine heavy _ (fun i => hw _) ?_ t
      have fixed : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp only [fixed, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact le_of_not_gt h1
  · rw [permute w (Equiv.swap 0 2)]
    refine heavy _ (fun i => hw _) ?_ t
    have fixed : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [fixed, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [add_comm]
    exact le_of_not_gt h0

end CubeTail

theorem OMA.solution : OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1.H1 := by
  intro n w t hn hu hw
  interval_cases n
  · simpa only [Nat.cast_one] using CubeTail.one_bit w hw t
  · simpa only [Nat.cast_ofNat] using CubeTail.two_bit w hw t
  · simpa only [Nat.cast_ofNat] using CubeTail.three_bit w hw t

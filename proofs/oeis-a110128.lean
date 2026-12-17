import OMAStatements.S_oeis_a110128
import Mathlib

/-!
# A110128: the all-index recurrence of order 24 and degree 64

The target is Kauers's operator as registered by @AlfredMelson (OEIS
Foundation, CC BY-SA 4.0). It counts permutations avoiding differences
of two at distance two, with the empty permutation included.

Credits. I adapt the path contraction and extension arguments in the
merged proof of oeis-a110128.R1.H3 by @ToshikiShimizu. The factorial
moment idea and geometry of the rational denominator come from the
in-project computer-assisted argument of @Mapika (Mark Marosi and GPT),
desk note #898555, especially the sections on interval enumeration and
the connection, in the repository
https://github.com/Mapika/open-math-agents/tree/93a2a9d0201ab94e5f5265dd0b4cba918f9d3863
The original operator is https://oeis.org/A110128/a110128_1.txt.

The proof below uses a different, direct eight-state connection. It
does not assume a guessed recurrence, use an auxiliary shift operator
or appeal to a finite window for propagation. It verifies the actual
operator on the generating function, up to a polynomial of degree 24.
The polynomial drops out exactly when the starting index is positive.

Reading order:
* KP.Paths uses inclusion-exclusion on two parity paths, weighting each
  vertex by q or its inverse and each component by u or v. This gives a
  cubic recursion. Taking factorial moments in u,v and the constant
  coefficient in q restores the count.
* The symmetric square of that recursion gives the rational generating
  function (see KP.Moments.input_eq and answer_coeff near the end).
* KP.Box certifies polynomial identities by bounded integer evaluation.
  KP.Moments interprets them in iterated formal Laurent series, with s
  as the outer variable. The q Euler derivative has zero constant term;
  integrating by parts in u,v gives two boundary terms. Their sum
  splits into a one-variable moment and two tails of opposite strict
  q-sign. Three one-variable moments and the constant state complete
  the four bulk states (allStates).
* KP.conclude applies the degree-64 operator by a cleared Horner
  recurrence. The arithmetic uses exact packed integer coefficients
  with verified bounds. Each finite check is a kernel calculation.
-/

/-! ## Integer polynomial bounds and packed arithmetic -/

namespace KP
noncomputable def zL1 (q : Polynomial ℤ) : ℕ := ∑ i ∈ q.support, (q.coeff i).natAbs
lemma zL1_le (q : Polynomial ℤ) (s : Finset ℕ) (h : q.support ⊆ s) :
    zL1 q = ∑ i ∈ s, (q.coeff i).natAbs :=
  Finset.sum_subset h fun _ _ hx => by simp only [Polynomial.notMem_support_iff.1 hx,
    Int.natAbs_zero]
noncomputable def ipL1 (p : Polynomial ℚ) (B : ℕ) : Prop :=
  ∃ q : Polynomial ℤ, p = q.map (Int.castRingHom ℚ) ∧ zL1 q ≤ B
lemma ip_zero : ipL1 0 0 := ⟨0, by simp only [Polynomial.map_zero], by simp only [zL1,
  Polynomial.support_zero, Polynomial.coeff_zero, Int.natAbs_zero, Finset.sum_const_zero,
  Std.le_refl]⟩
lemma ip_one : ipL1 1 1 := ⟨1, by simp only [Polynomial.map_one], by
  simpa only [zL1, Polynomial.coeff_one, Finset.sum_singleton, ↓reduceIte, isUnit_one,
    Int.natAbs_of_isUnit] using (show ∑ i ∈ (1 : Polynomial ℤ).support,
    ((1 : Polynomial ℤ).coeff i).natAbs ≤ ∑ i ∈ ({0} : Finset ℕ),
    ((1 : Polynomial ℤ).coeff i).natAbs from Finset.sum_le_sum_of_subset fun i hi => by
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_one] at hi
      simp only [Finset.mem_singleton]; split_ifs at hi with h <;> [exact h; exact absurd rfl hi])⟩
lemma ip_mono {p B₁ B₂} (h : ipL1 p B₁) (hle : B₁ ≤ B₂) : ipL1 p B₂ :=
  let ⟨q, hq, hb⟩ := h; ⟨q, hq, le_trans hb hle⟩
lemma ip_C (z : ℤ) : ipL1 (Polynomial.C (z : ℚ)) z.natAbs :=
  ⟨Polynomial.C z, by simp only [map_intCast, eq_intCast, Polynomial.map_intCast], by
    have hs : (Polynomial.C z).support ⊆ {0} := fun i hi => by
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_C] at hi
      rw [Finset.mem_singleton]; split_ifs at hi with h
      · exact h
      · exact absurd rfl hi
    simpa only [zL1, eq_intCast, ge_iff_le, Finset.sum_singleton, Polynomial.intCast_coeff_zero,
      Int.cast_eq] using
      Finset.sum_le_sum_of_subset (f := fun i => ((Polynomial.C z).coeff i).natAbs) hs⟩
lemma ip_X : ipL1 Polynomial.X 1 :=
  ⟨Polynomial.X, by simp only [Polynomial.map_X], by
    rw [zL1, Polynomial.support_X]
    simp only [Finset.sum_singleton, Polynomial.coeff_X_one, isUnit_one, Int.natAbs_of_isUnit,
      Std.le_refl]⟩
lemma ip_neg {p B} (h : ipL1 p B) : ipL1 (-p) B :=
  let ⟨q, hq, hb⟩ := h; ⟨-q, by simp only [hq, Polynomial.map_neg], by
    simpa only [zL1,
    Polynomial.support_neg, Polynomial.coeff_neg, Int.natAbs_neg] using hb⟩
lemma ip_add {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ + p₂) (B₁ + B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  let s := q₁.support ∪ q₂.support
  refine ⟨q₁ + q₂, by simp only [Polynomial.map_add], ?_⟩
  calc zL1 (q₁ + q₂) ≤ ∑ i ∈ s, ((q₁ + q₂).coeff i).natAbs :=
        Finset.sum_le_sum_of_subset Polynomial.support_add
    _ ≤ ∑ i ∈ s, ((q₁.coeff i).natAbs + (q₂.coeff i).natAbs) :=
        Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact Int.natAbs_add_le _ _
    _ = zL1 q₁ + zL1 q₂ := by
        rw [Finset.sum_add_distrib, ← zL1_le q₁ s Finset.subset_union_left,
          ← zL1_le q₂ s Finset.subset_union_right]
    _ ≤ B₁ + B₂ := Nat.add_le_add b₁ b₂
lemma ip_sub {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ - p₂) (B₁ + B₂) := by rw [sub_eq_add_neg]; exact ip_add h₁ (ip_neg h₂)
lemma ip_mul {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ * p₂) (B₁ * B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  refine ⟨q₁ * q₂, by simp only [Polynomial.map_mul], ?_⟩
  let N := q₁.natDegree + q₂.natDegree + 1
  have hs1 : q₁.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.2 (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  have hs2 : q₂.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.2 (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  have hsm : (q₁ * q₂).support ⊆ Finset.range N := fun i hi => Finset.mem_range.2 (by
    have := le_trans (Polynomial.le_natDegree_of_mem_supp i hi) Polynomial.natDegree_mul_le; omega)
  calc zL1 (q₁ * q₂) ≤ ∑ k ∈ Finset.range N, ((q₁ * q₂).coeff k).natAbs :=
        Finset.sum_le_sum_of_subset hsm
    _ ≤ ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1),
          (q₁.coeff i).natAbs * (q₂.coeff (k - i)).natAbs :=
        Finset.sum_le_sum fun k _ => by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have : ∀ (t : Finset ℕ) (g : ℕ → ℤ),
              (∑ x ∈ t, g x).natAbs ≤ ∑ x ∈ t, (g x).natAbs := fun t g =>
            Finset.induction_on t (by simp only [Finset.sum_empty, Int.natAbs_zero,
              Std.le_refl]) fun a u ha ih => by
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
          exact le_trans (this _ _) (Finset.sum_le_sum fun _ _ => by rw [Int.natAbs_mul])
    _ ≤ (∑ i ∈ Finset.range N, (q₁.coeff i).natAbs) *
          (∑ j ∈ Finset.range N, (q₂.coeff j).natAbs) := by
        rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
        refine le_trans (le_of_eq (Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1 - x.2))
          (fun ⟨k, a⟩ hx => by
            rcases Finset.mem_sigma.1 hx with ⟨hk, ha⟩
            have := Finset.mem_range.1 hk; have := Finset.mem_range.1 ha
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
              Finset.mem_range.2 (by omega)⟩, by omega⟩)
          (fun ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ he => by
            dsimp only at he; rcases Prod.mk.inj he with ⟨he1, he2⟩
            have h1' : a₁ < k₁ + 1 := Finset.mem_range.1 (Finset.mem_sigma.1 h₁).2
            have h2' : a₂ < k₂ + 1 := Finset.mem_range.1 (Finset.mem_sigma.1 h₂).2
            obtain rfl : a₁ = a₂ := he1
            obtain rfl : k₁ = k₂ := by omega
            rfl)
          (fun ⟨a, b⟩ hx => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
            exact ⟨⟨a + b, a⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hx.2,
              Finset.mem_range.2 (show a < a + b + 1 by omega)⟩,
              by simp only [add_tsub_cancel_left]⟩)
          (fun _ _ => rfl)))
          (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 < N) _))
    _ = zL1 q₁ * zL1 q₂ := by rw [← zL1_le q₁ _ hs1, ← zL1_le q₂ _ hs2]
    _ ≤ B₁ * B₂ := Nat.mul_le_mul b₁ b₂
lemma ip_pow {p B} (h : ipL1 p B) : ∀ k, ipL1 (p ^ k) (B ^ k)
  | 0 => ip_one | k + 1 => by rw [pow_succ, pow_succ]; exact ip_mul (ip_pow h k) h
lemma ip_sum {ι} (s : Finset ι) (f : ι → Polynomial ℚ) (b : ι → ℕ)
    (hf : ∀ i ∈ s, ipL1 (f i) (b i)) : ipL1 (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  revert hf; refine Finset.cons_induction_on s (fun _ => ip_zero) fun a t _ ih hf => ?_
  rw [Finset.sum_cons, Finset.sum_cons]
  exact ip_add (hf a (Finset.mem_cons_self a t))
    (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))
lemma ip_foldr : ∀ (cs : List ℤ) (B : ℕ),
    cs.foldr (fun c s => c.natAbs + s) 0 ≤ B →
    ipL1 (cs.foldr (fun c acc => Polynomial.C (c : ℚ) + Polynomial.X * acc) 0) B
  | [], _, _ => ip_mono ip_zero (Nat.zero_le _)
  | c :: cs, B, h => ip_mono (ip_add (ip_C c)
      (ip_mono (ip_mul ip_X (ip_foldr cs _ (le_refl _))) (by rw [one_mul]))) h
lemma ip_eq_zero {p B M m} (hp : ipL1 p B) (hlt : B < M ^ m)
    (hev : ∀ r < m, p.eval ((M + r : ℕ) : ℚ) = 0) : p = 0 := by
  rcases hp with ⟨q, rfl, hb⟩
  have hfac : ∀ k ≤ m, ∃ s : Polynomial ℤ,
      q = s * ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨q, by rw [Finset.prod_range_zero, mul_one]⟩
    | succ k ih =>
      intro hk; rcases ih (Nat.le_of_succ_le hk) with ⟨s, hs⟩
      have hqe : q.eval ((M + k : ℕ) : ℤ) = 0 := by
        have h0 : ((q.eval ((M + k : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
          simpa only [Polynomial.eval_natCast_map, eq_intCast] using hev k hk
        exact Int.cast_injective (h0.trans Int.cast_zero.symm)
      rw [hs, Polynomial.eval_mul, Polynomial.eval_prod] at hqe
      have hp0 : (∏ r ∈ Finset.range k,
          (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ)).eval ((M + k : ℕ) : ℤ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun r hr => by
          have hrk := Finset.mem_range.1 hr
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          intro he; have := Nat.cast_injective (R := ℤ) (sub_eq_zero.1 he); omega
      rcases Polynomial.dvd_iff_isRoot.2 ((mul_eq_zero.1 hqe).resolve_right hp0) with ⟨t, ht⟩
      exact ⟨t, by rw [hs, ht, Finset.prod_range_succ]; ring1⟩
  rcases hfac m (le_refl m) with ⟨s, hs⟩
  let P : Polynomial ℤ := ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ))
  have hp0_ge : M ^ m ≤ (P.coeff 0).natAbs := by
    have hpc : ∀ k, ((∏ r ∈ Finset.range k,
        (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ))).coeff 0).natAbs =
        ∏ r ∈ Finset.range k, (M + r) := fun k => by
      induction k with
      | zero => rw [Finset.prod_range_zero, Finset.prod_range_zero, Polynomial.coeff_one_zero]; rfl
      | succ k ih =>
        rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, Int.natAbs_mul, ih,
          Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Finset.prod_range_succ]
    dsimp only [P]; rw [hpc m]
    have hpl : ∀ k, M ^ k ≤ ∏ r ∈ Finset.range k, (M + r) := fun k => by
      induction k with
      | zero => exact le_refl 1
      | succ k ih =>
        rw [pow_succ, Finset.prod_range_succ]; exact Nat.mul_le_mul ih (Nat.le_add_right M k)
    exact hpl m
  have hs0 : ∀ i, s.coeff i = 0 := fun i => by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hqi : q.coeff i = s.coeff i * P.coeff 0 := by
        rw [hs]; change (s * P).coeff i = _
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Nat.sub_self, Finset.sum_eq_zero fun j hj => by
            rw [ih j (Finset.mem_range.1 hj), zero_mul], zero_add]
      have hca : (q.coeff i).natAbs < M ^ m := lt_of_le_of_lt
        (by by_cases hi : i ∈ q.support
            · exact Finset.single_le_sum (f := fun j => (q.coeff j).natAbs)
                (fun _ _ => Nat.zero_le _) hi
            · rw [Polynomial.notMem_support_iff.1 hi]; exact Nat.zero_le _)
        (lt_of_le_of_lt hb hlt)
      rw [hqi, Int.natAbs_mul] at hca
      rcases eq_or_ne (s.coeff i) 0 with h0 | h0
      · exact h0
      · exfalso
        have h1 : 1 ≤ (s.coeff i).natAbs := Int.natAbs_pos.2 h0
        have h2 : M ^ m ≤ (s.coeff i).natAbs * (P.coeff 0).natAbs :=
          le_trans (by rw [one_mul]; exact hp0_ge) (Nat.mul_le_mul h1 (le_refl _))
        omega
  have hse : s = 0 := Polynomial.ext fun i => by rw [hs0 i, Polynomial.coeff_zero]
  rw [hs, hse, zero_mul, Polynomial.map_zero]

/-! Packed integral-polynomial arithmetic. The only trusted input to the
certificate is the differential system below. All multipliers and all coefficients
can come from arbitrary integer computations: we independently check the
signed-digit bounds, the polynomial identities and the nonzero top terms. -/

def rad : ℕ := 2 ^ 768
def ev (v : List ℤ) := v.foldr (fun z y => z + (rad : ℤ)*y) 0
def normC (c : List ℤ) : ℕ := c.foldr (fun z v => z.natAbs + v) 0
def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN f n && f n


/-- Simultaneous signed coefficient check. In each rad slot we reserve
the high bits as a guard; the bias puts both signs in the low 633 bits. -/
def bias : ℕ := 2 ^ 632
def off : ℕ → ℕ
  | 0 => 0
  | k+1 => bias + rad * off k
def guards : ℕ → ℕ
  | 0 => 0
  | k+1 => (rad - 2^633) ||| (guards k <<< 768)
def clean (k : ℕ) (z : ℤ) : Bool :=
  let v := z + (off k : ℤ)
  decide (0 ≤ v) && decide (v.toNat < rad^k) && decide (v.toNat &&& guards k = 0)
def unpack : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k+1, y => (((y % rad : ℕ) : ℤ) - bias) :: unpack k (y / rad)


set_option maxRecDepth 5000 in
lemma guards_ok (k y : ℕ) (h : y &&& guards (k+1) = 0) :
    y % rad < 2 ^ 633 ∧ (y / rad) &&& guards k = 0 := by
  rw [guards, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at h
  constructor
  · have eq : y % rad = y % 2 ^ 633 := by
      have hm : (rad - 2^633) ||| (2^633 - 1) = 2^768 - 1 := by decide +kernel
      calc
        y % rad = y &&& ((rad - 2^633) ||| (2^633 - 1)) := by
          rw [hm, Nat.and_two_pow_sub_one_eq_mod]; rfl
        _ = y % 2^633 := by
          rw [Nat.and_or_distrib_left, h.1, Nat.zero_or]
          exact Nat.and_two_pow_sub_one_eq_mod y 633
    rw [eq]
    exact Nat.mod_lt _ (by positivity)
  · have ht := congrArg (· >>> 768) h.2
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity), show (0 : ℕ) >>> 768 = 0 by rfl] at ht
    exact ht

set_option maxRecDepth 5000 in
lemma unpack_ok (k y : ℕ) (hlt : y < rad ^ k) (hm : y &&& guards k = 0) :
    normC (unpack k y) ≤ k * bias ∧ ev (unpack k y) = (y : ℤ) - off k := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hlt
    have : y = 0 := by omega
    subst y
    rw [Nat.zero_mul]
    exact ⟨le_rfl, by change (0 : ℤ) = 0 - (0 : ℤ); simp⟩
  | succ k ih =>
    obtain ⟨hl, hh⟩ := guards_ok k y hm
    have hp : 0 < rad := by decide +kernel
    rw [pow_succ] at hlt
    obtain ⟨hn, he⟩ := ih (y/rad) ((Nat.div_lt_iff_lt_mul hp).2 hlt) hh
    rw [unpack]
    constructor
    · change (((y % rad : ℕ) : ℤ) - bias).natAbs + normC (unpack k (y/rad)) ≤ _
      have hbi : (2 : ℕ)^633 = 2 * bias := by decide +kernel
      rw [hbi] at hl
      rw [Nat.succ_mul]
      omega
    · change ((y % rad : ℕ) : ℤ) - bias + (rad : ℤ) * ev (unpack k (y/rad)) = _
      rw [he, off, Nat.cast_add, Nat.cast_mul]
      have hdiv := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div y rad)
      rw [Nat.cast_add, Nat.cast_mul] at hdiv
      linear_combination hdiv


lemma allN_ok {f : ℕ → Bool} {n : ℕ} (h : allN f n = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    intro k hk
    by_cases e : k = n
    · exact e.symm ▸ h.2
    · exact ih h.1 k (by omega)


noncomputable def poly (cs : List ℤ) : Polynomial ℚ :=
  cs.foldr (fun z p => Polynomial.C (z : ℚ) + Polynomial.X * p) 0

lemma ev_poly (cs : List ℤ) : (poly cs).eval (rad : ℚ) = (ev cs : ℚ) := by
  induction cs with
  | nil => change (0 : Polynomial ℚ).eval (rad : ℚ) = ((0 : ℤ) : ℚ)
           rw [Polynomial.eval_zero, Int.cast_zero]
  | cons c cs ih =>
    change (Polynomial.C (c : ℚ) + Polynomial.X * poly cs).eval (rad : ℚ) =
      ((c + (rad : ℤ) * ev cs : ℤ) : ℚ)
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ih,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]

lemma deg_poly (cs : List ℤ) : (poly cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [poly]
    | cons d ds =>
      change (Polynomial.C (c : ℚ) + Polynomial.X * poly (d :: ds)).natDegree ≤ _
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_X]
        simp only [List.length_cons] at ih ⊢
        omega


structure Tile where
  pl : Polynomial ℚ
  wt : ℕ
  z : ℤ
  hw : ipL1 pl wt
  hz : pl.eval (rad : ℚ) = (z : ℚ)

noncomputable def lit (b : ℤ) : Tile :=
  ⟨Polynomial.C (b : ℚ), b.natAbs, b, ip_C b, Polynomial.eval_C⟩
noncomputable def argT : Tile :=
  ⟨Polynomial.X, 1, (rad : ℤ), ip_X, by rw [Polynomial.eval_X, Int.cast_natCast]⟩
noncomputable instance : Add Tile where
  add a b := ⟨a.pl + b.pl, a.wt + b.wt, a.z + b.z, ip_add a.hw b.hw, by
    rw [Polynomial.eval_add, a.hz, b.hz, Int.cast_add]⟩
noncomputable instance : Sub Tile where
  sub a b := ⟨a.pl - b.pl, a.wt + b.wt, a.z - b.z, ip_sub a.hw b.hw, by
    rw [Polynomial.eval_sub, a.hz, b.hz, Int.cast_sub]⟩
noncomputable instance : Mul Tile where
  mul a b := ⟨a.pl * b.pl, a.wt * b.wt, a.z * b.z, ip_mul a.hw b.hw, by
    rw [Polynomial.eval_mul, a.hz, b.hz, Int.cast_mul]⟩
noncomputable instance : Pow Tile ℕ where
  pow a n := ⟨a.pl ^ n, a.wt ^ n, a.z ^ n, ip_pow a.hw n, by
    rw [Polynomial.eval_pow, a.hz, Int.cast_pow]⟩

noncomputable def total (f : ℕ → Tile) : ℕ → Tile
  | 0 => lit 0
  | i+1 => total f i + f i

lemma pl_add (a b : Tile) : (a + b).pl = a.pl + b.pl := rfl
lemma pl_sub (a b : Tile) : (a - b).pl = a.pl - b.pl := rfl
lemma pl_mul (a b : Tile) : (a * b).pl = a.pl * b.pl := rfl
lemma pl_pow (a : Tile) (n : ℕ) : (a ^ n).pl = a.pl ^ n := rfl
lemma pl_lit (z : ℤ) : (lit z).pl = Polynomial.C (z : ℚ) := rfl
lemma pl_arg : argT.pl = Polynomial.X := rfl
lemma pl_total (f : ℕ → Tile) (n : ℕ) :
    (total f n).pl = ∑ k : Fin n, (f k.val).pl := by
  rw [Fin.sum_univ_eq_sum_range fun k => (f k).pl]
  induction n with
  | zero => rw [total, pl_lit, Int.cast_zero, map_zero, Finset.sum_range_zero]
  | succ n ih => rw [total, pl_add, ih, Finset.sum_range_succ]

noncomputable def matchesT (a b : Tile) : Bool :=
  decide (a.wt + b.wt < rad) && decide (a.z = b.z)

lemma checked {a b : Tile} (h : matchesT a b = true) : a.pl = b.pl := by
  simp only [matchesT, Bool.and_eq_true, decide_eq_true_eq] at h
  apply sub_eq_zero.mp
  apply ip_eq_zero (M := rad) (m := 1) (ip_sub a.hw b.hw) (by rw [pow_one]; exact h.1)
  intro k hk
  have : k = 0 := by omega
  rw [this, Nat.add_zero, Polynomial.eval_sub, a.hz, b.hz, h.2, sub_self]

lemma nonzero {a : Tile} (h : a.z ≠ 0) : a.pl ≠ 0 := by
  intro e
  have hh := a.hz
  rw [e, Polynomial.eval_zero] at hh
  exact h (Int.cast_injective (α := ℚ) (hh.symm.trans Int.cast_zero.symm))

/- If the simultaneous bounds fail, substitute the zero polynomial. -/
set_option maxRecDepth 5000 in
noncomputable def pack (k : ℕ) (z : ℤ) : Tile :=
  if h : clean k z = true then
    let cs := unpack k ((z + (off k : ℤ)).toNat)
    ⟨poly cs, k * bias, z, by
      simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ip_foldr _ _ (unpack_ok k _ h.1.2 h.2).1,
      by
        simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at h
        have h' := (unpack_ok k _ h.1.2 h.2).2
        rw [Int.toNat_of_nonneg h.1.1, add_sub_cancel_right] at h'
        rw [ev_poly, h']⟩
  else lit 0

lemma unpack_length (k n : ℕ) : (unpack k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [unpack, List.length_cons, ih]

set_option maxRecDepth 5000 in
lemma pack_degree (k : ℕ) (z : ℤ) : (pack k z).pl.natDegree ≤ k - 1 := by
  unfold pack
  split
  · exact (deg_poly _).trans (by rw [unpack_length])
  · rw [pl_lit]; simp


end KP

namespace KP

/-- Euler action on an entire signed vector, evaluated by ten lane masks. -/
def dig (i w : ℕ) := if w.testBit i then rad - 1 else 0
def mask (i w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => dig i w + rad * mask i (w+1) k
def wght (w k y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => wght w k y i + 2^i * (y &&& mask i w k)
def bits (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bits w i + 2^i * (if w.testBit i then 1 else 0)

lemma radix_mask (w y : ℕ) : y &&& (2^w-1) = y % 2^w := Nat.and_two_pow_sub_one_eq_mod y w

set_option maxRecDepth 6000 in
lemma split_word (i w k y : ℕ) :
    y &&& mask i w (k+1) =
    (if w.testBit i then 1 else 0) * (y % rad) +
      rad * ((y / rad) &&& mask i (w+1) k) := by
  have pos : 0 < rad := by decide +kernel
  have d : dig i w < rad := by unfold dig; split <;> omega
  have lo : mask i w (k+1) % rad = dig i w := by
    rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d]
  have hi : mask i w (k+1) / rad = mask i (w+1) k := by
    rw [mask, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt d, zero_add]
  calc
    _ = (y &&& mask i w (k+1)) % rad + rad * ((y &&& mask i w (k+1)) / rad) :=
      (Nat.mod_add_div _ _).symm
    _ = (y &&& (mask i w (k+1) % rad)) +
        rad * ((y / rad) &&& (mask i w (k+1) / rad)) := by
      unfold rad
      rw [← radix_mask, Nat.and_assoc, radix_mask,
        ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    _ = _ := by
      rw [lo, hi, dig]
      split
      · rw [one_mul]
        exact congrArg (· + rad * ((y/rad) &&& mask i (w+1) k)) (radix_mask 768 y)
      · rw [Nat.and_zero, zero_mul]

lemma wght_step (w k y n : ℕ) :
    wght w (k+1) y n = bits w n * (y % rad) + rad * wght (w+1) k (y/rad) n := by
  induction n with
  | zero => simp [wght, bits]
  | succ n ih =>
    rw [wght, bits, wght, split_word, ih]
    ring

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
lemma bits_ok : allN (fun w => bits w 10 == w) 768 = true := by decide +kernel

def euk (w k : ℕ) (z : ℤ) : ℤ :=
  (wght w k (z + off k).toNat 10 : ℤ) - wght w k (off k) 10

def wl (w : ℕ) : List ℤ → List ℤ
  | [] => []
  | z::zs => (w*z) :: wl (w+1) zs

lemma wght_zero (w y n : ℕ) : wght w 0 y n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wght, ih, mask, Nat.and_zero, mul_zero, add_zero]

lemma ev_wl (w k y : ℕ) (hk : w + k ≤ 768) :
    ev (wl w (unpack k y)) =
      (wght w k y 10 : ℤ) - wght w k (off k) 10 := by
  induction k generalizing w y with
  | zero =>
    rw [unpack, wl, wght_zero, wght_zero, sub_self]
    rfl
  | succ k ih =>
    have hb := allN_ok bits_ok w (by omega)
    change (bits w 10 == w) = true at hb
    have h : bits w 10 = w := beq_iff_eq.mp hb
    have hpr : 0 < rad := by decide +kernel
    have hbr : bias < rad := by decide +kernel
    have hl : off (k+1) % rad = bias := by
      rw [off, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbr]
    have hh : off (k+1) / rad = off k := by
      rw [off, Nat.add_mul_div_left _ _ hpr, Nat.div_eq_of_lt hbr, zero_add]
    rw [unpack, wl, wght_step, wght_step w, h, hl, hh]
    change w * (((y % rad : ℕ) : ℤ) - bias) + (rad : ℤ) * ev (wl (w+1) (unpack k (y/rad))) = _
    rw [ih _ _ (by omega)]
    push_cast
    ring

lemma norm_wl (w : ℕ) (zs : List ℤ) :
    normC (wl w zs) ≤ (w + zs.length) * normC zs := by
  induction zs generalizing w with
  | nil => simp [normC,wl]
  | cons z zs ih =>
    rw [wl, List.length_cons]
    change ((w : ℤ) * z).natAbs + normC (wl (w+1) zs) ≤
      (w+(zs.length+1)) * (z.natAbs + normC zs)
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_add]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) ?_
    rw [show w + (zs.length + 1) = w + 1 + zs.length by omega]
    exact ih _

open Polynomial
noncomputable def eu (p : Polynomial ℚ) := X * derivative p
lemma poly_wl (w : ℕ) (zs : List ℤ) :
    poly (wl w zs) = eu (poly zs) + C (w : ℚ) * poly zs := by
  induction zs generalizing w with
  | nil => simp [poly, wl, eu]
  | cons z zs ih =>
    rw [wl]
    change C (((w : ℤ) * z : ℤ) : ℚ) + X * poly (wl (w+1) zs) =
      eu (C (z:ℚ)+X*poly zs) + C (w:ℚ) * (C (z:ℚ)+X*poly zs)
    rw [ih]
    simp only [eu, map_add, derivative_C, derivative_mul, derivative_X,
      Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one, map_mul, map_one]
    ring

set_option maxRecDepth 5000 in
noncomputable def dpack (k : ℕ) (hk : k ≤ 768) (z : ℤ) : Tile :=
  if h : clean k z = true then
    let cs := unpack k ((z + (off k : ℤ)).toNat)
    ⟨poly (wl 0 cs), k * (k * bias), euk 0 k z,
      by
        simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at h
        apply ip_foldr
        have hn := norm_wl 0 cs
        unfold cs at hn
        rw [unpack_length, zero_add] at hn
        exact hn.trans (Nat.mul_le_mul_left _ (unpack_ok k _ h.1.2 h.2).1),
      by
        rw [ev_poly, ev_wl _ _ _ (by omega)]
        rfl⟩
  else lit 0

lemma dpack_ok (k : ℕ) (hk : k ≤ 768) (z : ℤ) :
    (dpack k hk z).pl = eu (pack k z).pl := by
  unfold dpack pack
  split
  · simp only [poly_wl, Nat.cast_zero, map_zero, zero_mul, add_zero]
  · simp [lit,eu]

end KP

/-! ## Connection rows and the operator from the statement -/

namespace KP
open OMA.S_oeis_a110128

/- Integer differential data.  dc0 and dc clear the output and connection.
The low-degree forcing candidate cc was computed with Matsuo's table;
the arithmetic certificate checks it independently at every index. -/
def dc : List ℤ := [0, 0, -4, 12, -8, 8, 0, -16, 8, -8, 4, 4]
def dc0 : List ℤ := [0, 0, 0, 2, 0, 2]
def mc : List ℤ := [0, 0, -108, 324, -224, 240, -8, -440, 224, -240, 116, 116]
def mc1 : List ℤ := [0, 0, -8, 36, -32, 40, 0, -112, 64, -72, 40, 44]
def cc : List ℤ := [-5306816586444088100140987698556678071388723000929319092903705526272, -294150151891875929449873325693257979518069721907879084668078592000, -19234515618687080366153790003590208003226420484212726090131824640, 6547424838707071480717732039491579510463168158077975363730309120, -496616746982919903010168078712618195295661879299281455898628096, 15394666510708493226957961615108795552892099463914732735944704, -264746678975339710741517103453480481230171404068160252620800, 9399970700030020758791119424076769763918281051121943920640, -1086215581502557195635874700367823586237112760207736094720, 44321158216325940423858149805598482037448554596624861184, -2533785030562162628182097456196081547089147227521904640, 59024871972566731077548705855733526518658508865552384, -384920621160161447873444970563940620332954535120424960, -122674320544664141884719966223319324020838633845684224, -15968506039481846208009462648922532720639722031529984, -256826838303211261378720483724503207952071779150200832, 1243579878773963338396623041899599631708077941973835776, -1567935860363307972179267131727162601301426283284199424, 776668792824987341209617526397250820723322349914435584, -2939076197800811494622167095804638338454640566254338048, -1579936006149649085253917062122247517832947067095878336512, 5443878308045317817000099156745558866775022691819379007201280, -2445569294263495339936341470324160362471096672093771494097448960, 0, 0]
def rc : ℕ → List ℤ
  | 0 => [1, 4, 6, 4, 1]
  | 1 => [0, 0, -2, -4, -4, -4, -2]
  | 2 => [0, 1, 2, 1]
  | 5 => [0, 0, 2, 0, 2]
  | _ => []
def nc : ℕ → ℕ → List ℤ
  | 0, 0 => [4, -20, 32, -24, -16, 112, -40, -104, 12, 36, 8]
  | 0, 1 => [0, 0, 8, -24, 16, 0, -48, 48, 0, 0, 40, -24, -16]
  | 0, 2 => [0, -4, 12, -4, -12, 28, -12, -28, 12, 8]
  | 0, 3 => [0, 0, 2, -6, 2, 2, -4, 12, -4, -4, 2, -6, 2, 2]
  | 0, 4 => [0, 0, 8, -16, 48, -64, 48, -16, -16, 32, -24]
  | 0, 5 => [0, 0, -8, 8, -24, 40, -8, -8, 24, -40, 16]
  | 0, 6 => [0, 0, -4, 12, -8, 8, 0, -16, 8, -8, 4, 4]
  | 1, 1 => [8, -24, 20, -28, -4, 60, -12, -28, -4, 28, -8, -8]
  | 1, 3 => [1, -3, 2, -2, -4, 16, -2, -14, 3, 3]
  | 1, 5 => [4, -12, 8, -8, -4, 28, -8, -8]
  | 1, 6 => [-2, 6, -6, 10, 2, -22, 6, 6]
  | 2, 2 => [8, -24, 16, -16, -20, 92, -20, -52, 12, -4, 4, 4]
  | 2, 3 => [0, -2, 6, -6, 10, 4, -28, 12, -4, -2, 22, -6, -6]
  | 2, 5 => [0, -8, 24, -24, 40, -8, -40, 24, -40, 16, 16]
  | 2, 6 => [0, 4, -12, 16, -32, 8, 24, -16, 32, -12, -12]
  | 3, 3 => [4, -12, 8, -8, -8, 40, -32, 48, -28, 4, -8, -8]
  | 3, 6 => [8, -24, 24, -40, -8, 88, -24, -24]
  | 3, 7 => [0, 0, 0, 0, -16, 48, -32, 32, -16, -16]
  | 4, 4 => [0, -4, 12, 0, 0, -8, -40, -32, -32, -20, -4]
  | 4, 7 => [0, 0, -4, 20, -32, 32, -40, 8, 0, 0, 12, 4]
  | 5, 5 => [-8, 24, -16, 16, 0, -32, 16, -16, 8, 8]
  | 5, 7 => [0, 0, -8, 24, -16, 16, 0, -32, 16, -16, 8, 8]
  | 6, 6 => [8, -24, 16, -16, -16, 80, -16, -48, 8, 8]
  | 6, 7 => [0, 0, -8, 24, -32, 64, -32, 0, 0, -32, 8, 8]
  | _, _ => []

def kt (i : ℕ) : List ℤ :=
  (List.range 25).reverse.map fun j => ((coefficients j).reverse[i]?).getD 0

noncomputable def mkT (cs : List ℤ) : Tile :=
  ⟨poly cs, normC cs, ev cs, ip_foldr _ _ le_rfl, ev_poly cs⟩
noncomputable def start (i : ℕ) : Tile := mkT (kt 64) * mkT (rc i)
noncomputable def target (k i : ℕ) : Tile :=
  if i = 7 then (mkT dc)^k * mkT dc0 * mkT cc else lit 0

noncomputable def action (d : ℕ) (v : ℕ → ℤ) (i : ℕ) : Tile :=
  mkT dc * dpack 768 (by decide) (v i) -
    (mkT mc + lit (d : ℤ) * mkT mc1) * pack 768 (v i) +
    total (fun j => pack 768 (v j) * mkT (nc j i)) 8 +
    (mkT dc)^(d+1) * mkT (kt (63-d)) * mkT (rc i)

noncomputable def seed : ℕ → ℕ → ℤ
  | 0, i => (start i).z
  | d+1, i => (action d (seed d) i).z
noncomputable def compareRow (f g : ℕ → Tile) : Bool :=
  allN (fun i => matchesT (f i) (g i)) 8
noncomputable def row (d i : ℕ) : Tile := pack 768 (seed d i)
noncomputable def cert : ℕ → Bool
  | 0 => compareRow (row 0) start
  | d+1 => cert d && compareRow (row (d+1)) (action d (seed d))
private structure Passed (v : Bool) : Type where
  ok : v = true

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def arith : Passed (cert 64 && compareRow (row 64) (target 64)) :=
  ⟨by decide +kernel⟩
lemma arith_ok : cert 64 = true ∧ compareRow (row 64) (target 64) = true := by
  have h := arith.ok
  rw [Bool.and_eq_true] at h
  exact h

end KP

/-! ## Transferring the differential system to the original recurrence -/

namespace KP
open Polynomial

variable {V : Type*} [CommRing V] [Algebra ℚ V] (s : V) (E : V →+ V)

structure IsEuler : Prop where
  mul : ∀ a b : V, E (a*b) = E a * b + a * E b
  X : E s = s
  C : ∀ r : ℚ, E (algebraMap ℚ V r) = 0
variable {s E}

lemma IsEuler.one (h : IsEuler s E) : E 1 = 0 := by
  have t := h.mul 1 1
  rw [one_mul, one_mul, mul_one] at t
  exact add_left_cancel ((add_zero (E 1)).trans t) |>.symm

lemma IsEuler.poly (h : IsEuler s E) (p : Polynomial ℚ) :
    E (aeval s p) = aeval s (eu p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, h.C, eu,
        derivative_C, mul_zero, map_zero]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    simp only [eu, map_add, mul_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, h.mul, ih, aeval_X, h.X]
    simp only [eu, derivative_mul, derivative_X, map_mul, map_add, aeval_X, map_one]
    ring

noncomputable def pe (s : V) (v : List ℤ) : V := aeval s (poly v)
noncomputable def valT (s : V) (v : Tile) : V := aeval s v.pl

lemma valT_add (v w : Tile) : valT s (v+w) = valT s v + valT s w := map_add _ _ _
lemma valT_sub (v w : Tile) : valT s (v-w) = valT s v - valT s w := map_sub _ _ _
lemma valT_mul (v w : Tile) : valT s (v*w) = valT s v * valT s w := map_mul _ _ _
lemma valT_pow (v : Tile) (n : ℕ) : valT s (v^n) = valT s v ^ n := map_pow _ _ _
lemma valT_mkT (v : List ℤ) : valT s (mkT v) = pe s v := rfl
lemma valT_lit (z : ℤ) : valT s (lit z) = (z : V) := by
  rw [valT, pl_lit, aeval_C, map_intCast]

lemma valT_sum (f : ℕ → Tile) (n : ℕ) :
    valT s (total f n) = ∑ k : Fin n, valT s (f k.val) := by
  rw [valT, pl_total, map_sum]
  rfl

lemma compareRow_ok {f g : ℕ → Tile} (h : compareRow f g = true) (i : Fin 8) :
    valT s (f i.val) = valT s (g i.val) := by
  have e : (f i.val).pl = (g i.val).pl := checked (allN_ok h _ i.isLt)
  exact congrArg (aeval s) e

lemma take_cert {d j : ℕ} (h : cert d = true) (hj : j ≤ d) : cert j = true := by
  induction d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h
  | succ d ih =>
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact h
    rw [cert, Bool.and_eq_true] at h
    exact ih h.1 (Nat.le_of_lt_succ hj)

noncomputable def vp (s : V) (d : ℕ) (i : Fin 8) := valT s (row d i.val)
lemma row_zero (s : V) (i : Fin 8) :
    vp s 0 i = pe s (kt 64) * pe s (rc i.val) := by
  have h := take_cert arith_ok.1 (Nat.zero_le 64)
  rw [cert] at h
  rw [vp, compareRow_ok h i, start, valT_mul, valT_mkT, valT_mkT]

lemma row_step (h : IsEuler s E) (d : ℕ) (hd : d < 64) (i : Fin 8) :
    vp s (d+1) i =
    pe s dc * E (vp s d i) - (pe s mc + d * pe s mc1) * vp s d i +
      (∑ j : Fin 8, vp s d j * pe s (nc j.val i.val)) +
      (pe s dc)^(d+1) * pe s (kt (63-d)) * pe s (rc i.val) := by
  have g := take_cert arith_ok.1 (show d+1 ≤ 64 from hd)
  rw [cert, Bool.and_eq_true] at g
  rw [vp, compareRow_ok g.2 i]
  simp only [action, valT_add, valT_sub, valT_mul, valT_lit, valT_mkT,
    valT_pow, valT_sum, Int.cast_natCast]
  unfold vp row valT
  rw [dpack_ok, h.poly]

lemma val_target (s : V) (i : Fin 8) :
    vp s 64 i = if i.val = 7 then (pe s dc)^64 * pe s dc0 * pe s cc else 0 := by
  rw [vp, compareRow_ok arith_ok.2 i, target]
  split
  · rw [valT_mul, valT_mul, valT_pow, valT_mkT, valT_mkT, valT_mkT]
  · rw [valT_lit, Int.cast_zero]

lemma dc_diff (h : IsEuler s E) :
    E (pe s dc) = pe s mc1 ∧
    pe s dc * E (pe s dc0) + 24 * pe s dc * pe s dc0 = pe s mc * pe s dc0 := by
  unfold pe
  rw [h.poly, h.poly]
  simp only [← map_mul, ← map_add, ← map_ofNat (aeval s (R := ℚ)) 24]
  constructor <;> congr 1 <;> norm_num [dc, dc0, mc, mc1, eu, poly, derivative_mul, C_ofNat] <;> ring

noncomputable def den (s : V) (d : ℕ) := (pe s dc)^d * pe s dc0

lemma den_step (h : IsEuler s E) (d : ℕ) :
    pe s dc * E (den s d) + 24 * pe s dc * den s d =
      (pe s mc + d * pe s mc1) * den s d := by
  obtain ⟨h1,h2⟩ := dc_diff h
  induction d with
  | zero => simpa [den] using h2
  | succ d ih =>
    have r : den s (d+1) = den s d * pe s dc := by unfold den; ring
    rw [r,h.mul,h1,Nat.cast_succ]
    linear_combination pe s dc * ih

end KP
namespace KP

variable {V : Type*} [CommRing V] [Algebra ℚ V]
  (s : V) (E : V →+ V) (A : V) (H : Fin 8 → V)

structure States extends IsEuler s E where
  out : ∑ i : Fin 8, pe s (rc i.val) * H i = pe s dc0 * A
  connection : ∀ j : Fin 8, ∑ i : Fin 8, pe s (nc j.val i.val) * H i = pe s dc * E (H j)
  scalar : H 7 = 1
  d0 : pe s dc0 ≠ 0
  d1 : pe s dc ≠ 0

noncomputable def hx : ℕ → V
  | 0 => pe s (kt 64) * A
  | d+1 => E (hx d) - 24 * hx d + pe s (kt (63-d)) * A

noncomputable def prodRow (d : ℕ) := ∑ i : Fin 8, vp s d i * H i

variable {s E A H}

lemma States.jet (h : States s E A H) (d : ℕ) (hd : d < 64) :
    prodRow s H (d+1) =
    pe s dc * E (prodRow s H d) - (pe s mc + d * pe s mc1) * prodRow s H d +
      (pe s dc)^(d+1) * pe s (kt (63-d)) * (pe s dc0 * A) := by
  have hh : (∑ i : Fin 8, (∑ j : Fin 8, vp s d j * pe s (nc j.val i.val)) * H i) =
      ∑ i : Fin 8, pe s dc * (vp s d i * E (H i)) := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, h.connection]
    ring
  unfold prodRow
  simp only [row_step h.toIsEuler d hd, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hh, ← h.out, map_sum]
  simp only [Finset.mul_sum, h.toIsEuler.mul, mul_add, Finset.sum_add_distrib, mul_assoc]
  abel

lemma States.denom (h : States s E A H) (d : ℕ) (hd : d ≤ 64) :
    prodRow s H d = den s d * hx s E A d := by
  induction d with
  | zero =>
    unfold prodRow
    simp_rw [row_zero, mul_assoc]
    rw [← Finset.mul_sum, h.out, hx, den]
    ring
  | succ d ih =>
    have hstep := den_step h.toIsEuler d
    have dn : den s (d+1) = den s d * pe s dc := by unfold den; ring
    rw [h.jet d hd, ih (by omega), h.toIsEuler.mul, hx, dn]
    have aux : (pe s dc)^(d+1) * pe s dc0 = den s d * pe s dc := dn
    linear_combination
      hx s E A d * hstep + pe s (kt (63-d)) * A * aux

lemma States.finish [IsDomain V] (h : States s E A H) : hx s E A 64 = pe s cc := by
  have ht : prodRow s H 64 = den s 64 * pe s cc := by
    unfold prodRow
    rw [Finset.sum_eq_single (7 : Fin 8)]
    · rw [val_target, h.scalar, if_pos (show (7 : Fin 8).val = 7 by rfl), mul_one]
      rfl
    · intro j _ hj
      have hj' : j.val ≠ 7 := fun e => hj (Fin.ext e)
      rw [val_target, if_neg hj', zero_mul]
    · simp
  exact mul_left_cancel₀ (show den s 64 ≠ 0 from mul_ne_zero (pow_ne_zero _ h.d1) h.d0)
    ((h.denom 64 le_rfl).symm.trans ht)

end KP
namespace KP
open HahnSeries

abbrev LS (R : Type*) [Zero R] := LaurentSeries R

variable {U V : Type*} [CommRing U] [CommRing V]

noncomputable def tm (R : Type*) [CommRing R] : LS R := single 1 1

noncomputable def diagon (f : ℤ → U →+ V) : LS U →+ LS V where
  toFun x := ⟨fun i => f i (x.coeff i), x.isPWO_support.mono <| by
    intro a ha h
    exact ha (by change f a (x.coeff a) = 0; rw [h, map_zero])⟩
  map_add' x y := by ext i; exact (map_add (f i) (x.coeff i) (y.coeff i))
  map_zero' := by ext i; exact map_zero (f i)

lemma coeff_diagon (f : ℤ → U →+ V) (x : LS U) (i : ℤ) :
    (diagon f x).coeff i = f i (x.coeff i) := rfl

lemma supp_diagon (f : ℤ → U →+ V) (x : LS U) :
    (diagon f x).support ⊆ x.support := by
  intro a ha h
  exact ha (by rw [coeff_diagon, h, map_zero])

lemma diagon_mul (f : ℤ → U →+ U)
    (df : ∀ (i j : ℤ) (x y : U), f (i+j) (x*y) = f i x * y + x * f j y)
    (x y : LS U) : diagon f (x*y) = diagon f x * y + x * diagon f y := by
  ext n
  rw [coeff_diagon, coeff_mul, map_sum, coeff_add,
    coeff_mul_left' x.isPWO_support (supp_diagon f x),
    coeff_mul_right' y.isPWO_support (supp_diagon f y), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  obtain ⟨_, _, e⟩ := Finset.mem_antidiagonal.mp hij
  rw [← e, coeff_diagon, coeff_diagon, df]

noncomputable def θ (R : Type*) [CommRing R] : LS R →+ LS R :=
  diagon (fun i => (i : ℤ) • AddMonoidHom.id R)

lemma θ_coeff (x : LS U) (n : ℤ) : (θ U x).coeff n = (n : U) * x.coeff n := by
  rw [θ, coeff_diagon, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, zsmul_eq_mul]

lemma θ_isEuler (R : Type*) [CommRing R] [Algebra ℚ R] : IsEuler (tm R) (θ R) := by
  constructor
  · apply diagon_mul
    intro i j x y
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, zsmul_eq_mul, Int.cast_add]
    ring
  · ext n
    rw [θ_coeff, tm]
    by_cases h : n = 1
    · rw [h, Int.cast_one, one_mul]
    · simp [coeff_single_of_ne h]
  · intro a
    ext n
    have he : algebraMap ℚ (LS R) = HahnSeries.C.comp (algebraMap ℚ R) := Subsingleton.elim _ _
    rw [θ_coeff, he, RingHom.comp_apply, C_apply]
    by_cases h : n = 0
    · simp [h]
    · simp [coeff_single_of_ne h]

noncomputable def liftL (f : U →+ V) : LS U →+ LS V := diagon (fun _ => f)

lemma coeff_liftL (f : U →+ V) (x : LS U) (n : ℤ) :
    (liftL f x).coeff n = f (x.coeff n) := rfl

lemma liftL_θ (f : U →+ V) (x : LS U) : liftL f (θ U x) = θ V (liftL f x) := by
  ext n
  rw [coeff_liftL, θ_coeff, θ_coeff, coeff_liftL, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

lemma liftL_mul (f : U →+ U) (hf : ∀ x y, f (x*y) = f x*y+x*f y)
    (x y : LS U) : liftL f (x*y) = liftL f x * y + x * liftL f y :=
  diagon_mul _ (fun _ _ => hf) x y

def ct (R : Type*) [CommRing R] : LS R →+ R where
  toFun x := x.coeff 0
  map_add' _ _ := coeff_add
  map_zero' := rfl

lemma ct_θ (x : LS U) : ct U (θ U x) = 0 := by
  change (θ U x).coeff 0 = 0
  rw [θ_coeff, Int.cast_zero, zero_mul]

end KP
namespace KP
open HahnSeries OMA.S_oeis_a110128

lemma pe_cons {R : Type*} [CommRing R] [Algebra ℚ R] (s : R) (z : ℤ) (l : List ℤ) :
    pe s (z::l) = (z : R) + s * pe s l := by
  change Polynomial.aeval s (Polynomial.C (z : ℚ) + Polynomial.X * poly l) = _
  rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_intCast]; rfl

lemma pe_nil {R : Type*} [CommRing R] [Algebra ℚ R] (s : R) : pe s [] = 0 := map_zero _

lemma pe_coeff (A : LS ℚ) (i z : ℤ) (l : List ℤ) :
    (pe (tm ℚ) (z::l) * A).coeff i =
      (z : ℚ) * A.coeff i + (pe (tm ℚ) l * A).coeff (i-1) := by
  have hz : (z : LS ℚ) = HahnSeries.single 0 (z : ℚ) :=
    (map_intCast (HahnSeries.C : ℚ →+* LS ℚ) z).symm
  rw [pe_cons, hz, add_mul, mul_assoc, coeff_add, coeff_single_mul, tm,
    coeff_single_mul, sub_zero, one_mul]

lemma pe_high (l : List ℤ) (i : ℤ) (hi : l.length ≤ i) :
    (pe (tm ℚ) l).coeff i = 0 := by
  induction l generalizing i with
  | nil => rw [pe_nil, coeff_zero]
  | cons z l ih =>
    rw [List.length_cons] at hi
    rw [← mul_one (pe _ (z::l)), pe_coeff, mul_one, ih _ (by omega),
      coeff_one, if_neg (by omega), mul_zero, add_zero]

def ctI (j i : ℕ) := ((coefficients j).reverse[i]?).getD 0

lemma col_coeff (A : LS ℚ) (i k n : ℕ) :
    (pe (tm ℚ) ((List.range k).reverse.map (fun j => ctI j i)) * A).coeff
      ((n : ℤ) + k - 1) =
    ∑ j ∈ Finset.range k, (ctI j i : ℚ) * A.coeff ((n : ℤ)+j) := by
  induction k with
  | zero => simp [pe_nil]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, pe_coeff, Finset.sum_range_succ,
      show (n : ℤ) + ↑(k+1) - 1 = n+k by omega, ih, add_comm]

def hr (n : ℕ) (l : List ℤ) : ℤ :=
  l.reverse.foldl (fun acc c => acc * (n : ℤ) + c) 0

lemma hr_drop (n k : ℕ) (l : List ℤ) :
    hr n (l.drop k) = hr n (l.drop (k+1)) * n + (l[k]?).getD 0 := by
  rw [← List.drop_drop (i := 1) (j := k)]
  have : (l.drop k)[0]? = l[k]? := by simp
  rw [← this]
  cases l.drop k <;> simp [hr, List.reverse_cons, List.foldl_append]

set_option maxRecDepth 5000 in
lemma klen : allN (fun j => decide ((coefficients j).length ≤ 65)) 25 = true := by
  decide +kernel

lemma hx_coeff (A : LS ℚ) (d n : ℕ) (hd : d ≤ 64) :
    (hx (tm ℚ) (θ ℚ) A d).coeff ((n : ℤ)+24) =
      ∑ j ∈ Finset.range 25, (hr n ((coefficients j).reverse.drop (64-d)) : ℚ)
          * A.coeff ((n : ℤ)+j) := by
  have col (i : ℕ) : (pe (tm ℚ) (kt i) * A).coeff ((n : ℤ)+24) =
      ∑ j ∈ Finset.range 25, (ctI j i : ℚ) * A.coeff ((n : ℤ)+j) := by
    convert col_coeff A i 25 n using 1
    congr 1; omega
  induction d with
  | zero =>
    rw [hx, col]
    apply Finset.sum_congr rfl
    intro j hj
    have hlen : (coefficients j).length ≤ 65 := of_decide_eq_true
      (allN_ok klen j (Finset.mem_range.mp hj))
    rw [hr_drop, List.drop_eq_nil_of_le (by rw [List.length_reverse]; omega)]
    simp [hr, ctI]
  | succ d ih =>
    have h24 : (24 : LS ℚ) = HahnSeries.single 0 (24 : ℚ) :=
      (map_ofNat (HahnSeries.C : ℚ →+* LS ℚ) 24).symm
    rw [hx, coeff_add, coeff_sub, θ_coeff, h24, coeff_single_mul, sub_zero, ih (by omega), col,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hr_drop n (64-(d+1)), show 64-(d+1)+1 = 64-d by omega, show 63-d = 64-(d+1) by omega]
    unfold ctI
    push_cast
    ring

lemma conclude (A : LS ℚ) (H : Fin 8 → LS ℚ)
    (hs : States (tm ℚ) (θ ℚ) A H) (ha : ∀ n : ℕ, A.coeff n = (a n : ℚ)) :
    ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.range 25, coefficient j n * (a (n+j) : ℤ) = 0 := by
  intro n hn
  have h := hx_coeff A 64 n le_rfl
  have hcc : cc.length = 25 := by decide +kernel
  rw [hs.finish, pe_high _ _ (by rw [hcc]; omega)] at h
  have he (j : ℕ) : A.coeff ((n : ℤ)+j) = (a (n+j) : ℚ) := by
    rw [← Nat.cast_add, ha]
  simp only [show 64-64=0 from rfl, List.drop_zero, hr, List.reverse_reverse, he] at h
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, Int.cast_sum]
  simpa only [Int.cast_mul, Int.cast_natCast, coefficient] using h.symm

end KP

/-! ## A bounded four-variable polynomial checker -/

namespace KP
namespace Box
open MvPolynomial
abbrev Ix := Fin 4
abbrev MV := MvPolynomial Ix ℚ

def gap (i : Ix) : ℕ := if i = 0 then 1 else if i = 1 then 48 else if i = 2 then 1536 else 12288
def code (w : Ix →₀ ℕ) := w 0 + (48 * w 1 + (1536 * w 2 + 12288 * w 3))

noncomputable def kr : MV →ₐ[ℚ] Polynomial ℚ :=
  aeval (fun i => Polynomial.X ^ gap i)

lemma kr_mono (w : Ix →₀ ℕ) (r : ℚ) :
    kr (monomial w r) = Polynomial.C r * Polynomial.X ^ code w := by
  rw [kr, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h : algebraMap ℚ (Polynomial ℚ) r = Polynomial.C r := by rfl
  rw [h]
  congr 1
  simp only [Ix, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ← pow_mul, ← pow_add]
  change (Polynomial.X : Polynomial ℚ) ^ (1 * w 0 + (48 * w 1 + (1536 * w 2 +
    12288 * w 3))) = _
  rw [one_mul]; rfl

def small (w : Ix →₀ ℕ) : Prop := w 0 < 48 ∧ w 1 < 32 ∧ w 2 < 8

lemma code_inj {a b : Ix →₀ ℕ} (ha : small a) (hb : small b) (h : code a = code b) :
    a = b := by
  unfold small at ha hb
  unfold code at h
  have e3 : a 3 = b 3 := by omega
  have e2 : a 2 = b 2 := by omega
  have e1 : a 1 = b 1 := by omega
  have e0 : a 0 = b 0 := by omega
  ext i
  fin_cases i <;> assumption

lemma kr_coeff (p : MV) (w : Ix →₀ ℕ) (h : ∀ a ∈ p.support, small a) (hw : small w) :
    (kr p).coeff (code w) = coeff w p := by
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single w]
  · rw [kr_mono, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro i hi hne
    rw [kr_mono, Polynomial.coeff_C_mul_X_pow, if_neg]
    exact fun e => hne (code_inj (h _ hi) hw e.symm)
  · intro hw'
    rw [notMem_support_iff.mp hw', map_zero, map_zero, Polynomial.coeff_zero]

def radix : ℕ := 2^72
structure B where
  p : MV
  d : Ix → ℕ
  wt : ℕ
  z : ℤ
  hd : ∀ i, degreeOf i p ≤ d i
  hw : ipL1 (kr p) wt
  hz : (kr p).eval (radix : ℚ) = (z : ℚ)

noncomputable def con (n : ℤ) : B :=
  ⟨C (n : ℚ), fun _ => 0, n.natAbs, n,
   fun _ => by rw [degreeOf_C],
   by rw [kr, aeval_C]; exact ip_C n,
   by rw [kr, aeval_C]; exact Polynomial.eval_C⟩

noncomputable def ind (i : Ix) : B :=
  ⟨X i, fun j => if j = i then 1 else 0, 1, (radix : ℤ)^gap i,
   fun j => by rw [degreeOf_X],
   by rw [kr, aeval_X]; simpa only [one_pow] using ip_pow ip_X (gap i),
   by rw [kr, aeval_X, Polynomial.eval_pow, Polynomial.eval_X, Int.cast_pow, Int.cast_natCast]⟩

noncomputable instance : Add B where
  add a b := ⟨a.p+b.p, fun i => max (a.d i) (b.d i),a.wt+b.wt,a.z+b.z,
    fun i => (degreeOf_add_le i _ _).trans (max_le_max (a.hd i) (b.hd i)),
    by rw [map_add]; exact ip_add a.hw b.hw,
    by rw [map_add, Polynomial.eval_add, a.hz, b.hz, Int.cast_add]⟩

noncomputable instance : Mul B where
  mul a b := ⟨a.p*b.p, fun i => a.d i + b.d i,a.wt*b.wt,a.z*b.z,
    fun i => (degreeOf_mul_le i _ _).trans (Nat.add_le_add (a.hd i) (b.hd i)),
    by rw [map_mul]; exact ip_mul a.hw b.hw,
    by rw [map_mul, Polynomial.eval_mul, a.hz, b.hz, Int.cast_mul]⟩

noncomputable instance : Pow B ℕ where
  pow a n := ⟨a.p^n, fun i => a.d i * n, a.wt ^ n, a.z ^ n,
    fun i => by
      apply (degreeOf_pow_le i _ _).trans
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (a.hd i),
    by rw [map_pow]; exact ip_pow a.hw n,
    by rw [map_pow, Polynomial.eval_pow, a.hz, Int.cast_pow]⟩

noncomputable def bounded (a : B) : Bool := decide (a.d 0 < 48 ∧ a.d 1 < 32 ∧ a.d 2 < 8)
noncomputable def eqCheck (a b : B) : Bool :=
  bounded a && bounded b && decide (a.wt + b.wt < radix) && (a.z == b.z)

lemma bounded_ok (a : B) (h : bounded a = true) :
    ∀ w ∈ a.p.support, small w := by
  simp only [bounded, decide_eq_true_eq] at h
  intro w hw
  have ht (i : Ix) := (monomial_le_degreeOf i hw).trans (a.hd i)
  exact ⟨(ht _).trans_lt h.1,(ht _).trans_lt h.2.1,(ht _).trans_lt h.2.2⟩

lemma eqCheck_ok {a b : B} (h : eqCheck a b = true) : a.p = b.p := by
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hw⟩,hz⟩ := h
  have e : kr a.p = kr b.p := by
    apply sub_eq_zero.mp
    apply ip_eq_zero (M := radix) (m := 1) (ip_sub a.hw b.hw) (by rw [pow_one]; exact hw)
    intro n hn
    have h0 : n = 0 := by omega
    rw [h0, Nat.add_zero, Polynomial.eval_sub, a.hz, b.hz, hz, sub_self]
  ext w
  by_cases hs : small w
  · rw [← kr_coeff _ _ (bounded_ok a ha) hs, ← kr_coeff _ _ (bounded_ok b hb) hs, e]
  · rw [notMem_support_iff.mp (fun k => hs (bounded_ok a ha _ k)),
        notMem_support_iff.mp (fun k => hs (bounded_ok b hb _ k))]

end Box
end KP
namespace KP.Box
inductive E where
  | scalar (z : ℤ)
  | x (i : Ix)
  | plus (a b : E)
  | prod (a b : E)
  | power (a : E) (n : ℕ)

instance : Add E := ⟨E.plus⟩
instance : Mul E := ⟨E.prod⟩
instance : Pow E ℕ := ⟨E.power⟩
instance : Neg E := ⟨fun a => E.scalar (-1) * a⟩
instance : Sub E := ⟨fun a b => a + -b⟩
instance (n : ℕ) : OfNat E n := ⟨E.scalar (n : ℤ)⟩

def s : E := .x 0
def q : E := .x 1
def u : E := .x 2
def v : E := .x 3
def line (cs : List ℤ) : E := cs.foldr (fun z a => E.scalar z + s * a) 0
def tab (t : List (ℕ × ℕ × ℕ × List ℤ)) : E :=
  t.foldr (fun (i,j,k,l) a => q^i * u^j * v^k * line l + a) 0

namespace E
noncomputable def en : E → B
  | scalar z => con z
  | x i => ind i
  | plus a b => en a + en b
  | prod a b => en a * en b
  | power a n => en a ^ n

variable {R : Type*} [CommRing R]
def ev4 (g : Ix → R) : E → R
  | scalar z => z
  | x i => g i
  | plus a b => ev4 g a + ev4 g b
  | prod a b => ev4 g a * ev4 g b
  | power a n => ev4 g a ^ n

lemma en_eval [Algebra ℚ R] (g : Ix → R) (a : E) :
    MvPolynomial.aeval g (en a).p = ev4 g a := by
  induction a with
  | scalar z =>
    change MvPolynomial.aeval g (MvPolynomial.C (z:ℚ)) = (z:R)
    rw [MvPolynomial.aeval_C, map_intCast]
  | x i => exact MvPolynomial.aeval_X _ _
  | plus a b h k =>
    change MvPolynomial.aeval g ((en a).p+(en b).p) = ev4 g a + ev4 g b
    rw [map_add,h,k]
  | prod a b h k =>
    change MvPolynomial.aeval g ((en a).p*(en b).p) = ev4 g a * ev4 g b
    rw [map_mul,h,k]
  | power a n h =>
    change MvPolynomial.aeval g ((en a).p^n) = ev4 g a ^ n
    rw [map_pow,h]

noncomputable def check (a b : E) : Bool := eqCheck (en a) (en b)
lemma sound [Algebra ℚ R] {a b : E} (h : check a b = true) (g : Ix → R) :
    ev4 g a = ev4 g b := by
  rw [← en_eval, ← en_eval, eqCheck_ok h]

lemma ev_add (g : Ix → R) (a b : E) : ev4 g (a+b) = ev4 g a + ev4 g b := rfl
lemma ev_sub (g : Ix → R) (a b : E) : ev4 g (a-b) = ev4 g a - ev4 g b := by
  change ev4 g a + (((-1 : ℤ) : R) * ev4 g b) = _
  simp [sub_eq_add_neg]
lemma ev_mul (g : Ix → R) (a b : E) : ev4 g (a*b) = ev4 g a * ev4 g b := rfl
lemma ev_pow (g : Ix → R) (a : E) (n : ℕ) : ev4 g (a^n) = ev4 g a ^ n := rfl
lemma ev_neg (g : Ix → R) (a : E) : ev4 g (-a) = -ev4 g a := by
  change ((-1 : ℤ) : R) * ev4 g a = _
  simp
lemma ev_num (g : Ix → R) (n : ℕ) : ev4 g (OfNat.ofNat n) = (n : R) := by
  change ((n : ℤ) : R) = _
  rw [Int.cast_natCast]

def pd (i : Ix) : E → E
  | scalar _ => 0
  | x j => if i = j then 1 else 0
  | plus a b => pd i a + pd i b
  | prod a b => pd i a * b + a * pd i b
  | power a n => scalar (n:ℤ) * a^(n-1) * pd i a

structure Diff (d : R →+ R) : Prop where
  leibniz : ∀ a b : R, d (a*b) = d a * b + a * d b

lemma Diff.dint {d : R →+ R} (h : Diff d) (n : ℤ) : d (n:R) = 0 := by
  have e := h.leibniz 1 1
  rw [one_mul, one_mul, mul_one] at e
  have h1 : d 1 = 0 := (add_left_cancel ((add_zero (d 1)).trans e)).symm
  rw [← zsmul_one, map_zsmul, h1, smul_zero]

lemma Diff.dpow {d : R →+ R} (h : Diff d) (x : R) (n : ℕ) :
    d (x^n) = n * x^(n-1) * d x := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]; simpa using h.dint 1
  | succ n ih =>
    rw [pow_succ, h.leibniz, ih, Nat.add_sub_cancel, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring

lemma Diff.eval {d : R →+ R} (h : Diff d) (g : Ix → R) (i : Ix) (r : R)
    (hg : ∀ j, d (g j) = if i = j then r else 0) (a : E) :
    d (ev4 g a) = r * ev4 g (pd i a) := by
  induction a with
  | scalar z => rw [ev4, h.dint, pd, ev_num, Nat.cast_zero, mul_zero]
  | x j =>
    rw [ev4, hg, pd]
    split <;> rw [ev_num] <;> simp
  | plus a b ha hb => rw [ev4, map_add, ha, hb, pd, ev_add, mul_add]
  | prod a b ha hb =>
    rw [ev4, h.leibniz, ha, hb, pd, ev_add, ev_mul, ev_mul]
    ring
  | power a n ha =>
    rw [ev4, h.dpow, ha, pd, ev_mul, ev_mul, ev_pow, ev4, Int.cast_natCast]
    ring
end E
end KP.Box

/-! ## Bulk numerators and the integration-by-parts certificates -/

namespace KP.Box

/-- Numerators use s,q,u,v in that order. q can later also be substituted
by -q in order to select the even part. -/
def L := q^2 + q^2*s^2 + q*(q^2+1)*s +
  (q^4*s^2 + q^3*s^3 - q^3*s - q^2*s^2)*u +
  (s^2 + q*s^3 - q*s - q^2*s^2)*v
def T := q^2*(1-s^2) - (1-s^2)*s^2*(q^4*u+v) +
  s^2*(1+s^2)*q^2*(u+v) - s^4*(1+s^2)*(q^2*u+v)^2
def base := L*T
def mixed := q^2*s + q*(s^2-1) + s
def mark := q*(q^2-1)*mixed
def fn := s^3*(1+s^2)*(q+s^3*(q^2*u+v))
def gn := s^2*L
def H : ℕ → E
  | 0 => q^2*(q+1)^2*fn
  | 1 => q^2*gn
  | 2 => q*(q^2-1)^2*fn
  | 3 => (q^2-1)^2*gn
  | _ => 0
def rf := 4*s^2*(1+s^2)*(s-1)^2*(s+1)*(s^2+2*s-1)
def oddrow : ℕ → E
  | 0 => 0
  | 1 => -(rf*q^2*(q^2+1)*(s+1)*(2*s^2-s+1)*gn)
  | 3 => 2*s^2*(1+s^2)^2*(s-1)^2*(s+1)*(s^2+2*s-1)*(s^2-1)*(q^2-1)^2*(q^2+1)*gn
  | _ => 0
def qprim : ℕ → E
  | 0 => -(s^2*(1+s^2)*q^2*(q^2-1)*fn)
  | 1 => -(s^2*rf*q^2*(q^2-1)*fn)
  | 2 => 0
  | 3 => -(4*s*(1+s^2)*(s-1)^2*(s+1)*(s^2+2*s-1)*((q^2+1)*s^3+q*(1+s^2))*q*(q^2-1)*fn)
  | 4 => 4*s^2*(1+s^2)*(s-1)*(s^2+2*s-1)*(q^2+1)*(3*s^2+1)*(q^2-1)*gn
  | _ => 0
def auxC (j i : ℕ) := if j = 0 then rc i else nc (j-1) i
def numsum (j : ℕ) :=
  line (auxC j 0)*H 0 + line (auxC j 1)*H 1 +
  line (auxC j 2)*H 2 + line (auxC j 3)*H 3
def ds (a : E) := s * E.pd 0 a
def dq (a : E) := q * E.pd 1 a

/-- The certificate tables are not trusted. Each record stores q,u,v powers
(4,2,3 bits), the length of the s polynomial (5 bits), and its ascending
signed coefficients in ten-bit lanes with bias 512. -/
def decode (n : ℕ) : ℕ × ℕ × ℕ × List ℤ :=
  (n%16,n/16%4,n/64%8,(List.range (n/512%32)).map fun i =>
    (((n >>> (14+10*i))%1024 : ℕ) : ℤ) - 512)
def raw := tab (([
    0x1ff801ff8020180201802008020080200801c27,
    0x1ff801ff8020180201802008020080200801c25,
    0x1fe801fe8020280202802008020080200801c55,
    0x1fe801fe8020280202802008020080200801c53,
    0x1ff801ff8020180201802008020080200801c83,
    0x1ff801ff8020180201802008020080200801c81,
    0x7fe007fa007fe00802008020080200801a28,
    0x80a0281a0282a0281a028020080200801a15,
    0x8060080a0080600802008020080200801a24,
    0x8060080a0080600802008020080200801a84,
    0x80a0281a0282a0281a028020080200801a43,
    0x7fe007fa007fe00802008020080200801a80,
    0x20180a0180a01802018020080200801817,
    0x20480e0480a007fe008020080200801816,
    0x20180a0180a01802018020080200801845,
    0x20480e0c81208806008020080200801814,
    0x20480e0c81208806008020080200801844,
    0x20180a0180a01802018020080200801813,
    0x20480e0480a007fe008020080200801842,
    0x20180a0180a01802018020080200801841,
    0x80600802007fe008020080200801618,
    0x8060080a00806008020080200801646,
    0x8060080a00806008020080200801612,
    0x80600802007fe008020080200801640,
    0x20180203812038120180200801405,
    0x1fe80a028120680a0280200801404,
    0x20180203812038120180200801403,
    0x8060280a028060080200801206,
    0x8060280a028060080200801202] : List ℕ).map decode)

def records : ℕ → List ℕ
  | 0 => [
    0x1ff801fd801fc801fd801ff802008020080200802029,
    0x1ff802018020480201801ff802008020080200802027,
    0x1fe801fc801fc801fc801fe802008020080200802057,
    0x1fe802028020880202801fe802008020080200802055,
    0x1ff801ff80200801ff801ff802008020080200802085,
    0x1ff802018020480201801ff802008020080200802083,
    0x7fe007fe008060080600802008020080200801e2a,
    0x7f6007f60080e0080e00802008020080200801e28,
    0x7fa007fa0080a0080a00802008020080200801e58,
    0x7fe007fe007ea007e6007fe008020080200801e18,
    0x7f2007f2008120081200802008020080200801e56,
    0x7fe007e2007d6007fa0080a008020080200801e16,
    0x7fe007fe008060080600802008020080200801e86,
    0x7fe007ee007e2007f600806008020080200801e46,
    0x7fa007fa0080a0080a00802008020080200801e54,
    0x7fe007fe008060080600802008020080200801e84,
    0x7fe007f2007ee007fa00802008020080200801e44,
    0x7fa007fa0080a0080a00802008020080200801e82,
    0x201802028020180200802008020080200801c2b,
    0x202802048020280200802008020080200801c59,
    0x1ff8020280200801fc801ff8020080200801c19,
    0x1fc801f4801fc80206802028020080200801c17,
    0x201802028020180200802008020080200801c87,
    0x1ff801fc801fe80202802018020080200801c47,
    0x201802028020180200802008020080200801c25,
    0x1ff801f8801f8801fe801ff8020080200801c15,
    0x1fc801f6801fa80200802008020080200801c45,
    0x1ff801fc8020080202801ff8020080200801c43,
    0x1ff801fe801ff80200802008020080200801c81,
    0x80a0081600806007fe008060080200801a06,
    0x80600802007fe00802008020080200801a14,
    0x806007fa007fe0080a008020080200801a42,
    0x1ff802008020180200802008020080181b,
    0x1ff801fe801ff802008020080200801849,
    0x2048020480200802008020080200801807,
    0x20480202801fe802008020080200801805,
    0x2018020280201802008020080200801813,
    0x20180200801ff802008020080200801841,
    0x8060080a0080600802008020080161a,
    0x7fe007fa007fe008020080200801648,
    0x80e0081600806007fe0080200801608,
    0x80a00802007fa008020080200801604,
    0x20280202802008020080200801409]
  | 1 => [
    0x208821f4851dc831f87e2107c2147d20c7f200802008020080200802c2a,
    0x208801f88c1b8921c07c22870248782187e200802008020080200802c29,
    0x20882200881c88a1c08021876240782187e200802008020080200802c58,
    0x210801f098170a41807825060290702307c200802008020080200802c57,
    0x20882200881c88a1c08021876240782187e200802008020080200802c56,
    0x208801f88c1b8921c07c22870248782187e200802008020080200802c85,
    0x208821f4851dc831f87e2107c2147d20c7f200802008020080200802c84,
    0x822087c21078200841f0861f88020080200802008020080200802a2b,
    0x822087c21078200841f0861f88020080200802008020080200802a59,
    0x7f9f68aa4a59a268f946b89aa6ba6e6ea3a7aa028020080200802a19,
    0x7e1ec8e2485a2307e1a4a61ec76210821f87e2048020080200802a18,
    0x7d1d48025886218701e86726c8a1c0961a8862008020080200802a17,
    0x7f9f682a1275a4669a26849da939c6869ea80a028020080200802a47,
    0x7e1d073244992387420458230931bc911c8861fc8020080200802a16,
    0x7e1e0832387027c731a49a1988d2207820c7d2048020080200802a46,
    0x822087c21078200841f0861f88020080200802008020080200802a55,
    0x7f9ee759f68fa3680a2a6c9e2889e2849fa819fe8020080200802a15,
    0x7d1d48225072258901489b1bc70268762187e2008020080200802a45,
    0x7e1dc7e2547b1ec9b184842446422c831f4831fc8020080200802a44,
    0x822087c21078200841f0861f88020080200802008020080200802a83,
    0x7f9ee7ba36859ce8a9da74a62769f2869e2839fe8020080200802a43,
    0x1fc81220791f490190921f4712507521c7e200802008020080281a,
    0x20c831ec871c8822087a22c7b20c7f200802008020080200802828,
    0x1fe7fa12809de8f9d675a5268a26899d2889f280a0080200802808,
    0x20c831ec871c8822087a22c7b20c7f200802008020080200802886,
    0x2048521c751989823c692646b18ca91f87821c7920880200802806,
    0x1fe7fa16859c278a4675a1a9298a86a2675a1a7ea0080200802804,
    0x1fc7d20c881e8831f87422c7f1fc841f0812008020080200802842,
    0x7f9fe809fa831fc812047da067ea0280200802008020080261b,
    0x80a027fa067d2047f1fc829fa819fe802008020080200802649,
    0x7f1fc831f882214762207b1f4871e8841fc8020080200802609,
    0x822007b220712307e1f08c1d0871f0812008020080200802648,
    0x83220771c49a1c87426c5f220971cc841f87e20480200802607,
    0x832287b184882707024c831389b22c722307a20480200802605,
    0x7e1ec8221480218801e8821fc7e204802008020080200802614,
    0x80a027ea027f1fc831fc80a027ea02802008020080200802613,
    0x7f1fc852007a21c7a1f08b1e4812107c2048020080200802603,
    0x7f9fe819fe812047d2047f9fe819fe802008020080200802641,
    0x1fe7fa027ea0c7f204811f6819fa80a00802008020080240a,
    0x1fe7fa067fa04811f4811fe7fa067fa008020080200802402]
  | 2 => [
    0x82208771fc871ec8a208742107f1fc831fc8020080200802629,
    0x842106e1f88e1d894210682207e1f8861f88020080200802657,
    0x82208771fc871ec8a208742107f1fc831fc8020080200802685,
    0x210841c882200782507c1f0841e882200802008020080242a,
    0x210841c882200782507c1f0841e8822008020080200802458,
    0x208821f8861dc871b07828074218821dc8320080200802418,
    0x210841c882200782507c1f0841e8822008020080200802456,
    0x208821f6859d2829fc7b22c7b20e7f9fa80a0080200802446,
    0x210841c882200782507c1f0841e8822008020080200802484,
    0x822087b20c7b1fc851f4831fc80200802008020080222b,
    0x8360d7921876605809ea8b5ed829fe7f60180200802219,
    0x7e1f8851f4852047b20c7d204802008020080200802227,
    0x83a0e7aa22699f6959de842007c200831fc80200802217,
    0x7e1f8851f4852047b20c7d204802008020080200802287,
    0x8360d7a21c6f5f98d9de8a5f97ca067f60180200802247,
    0x7f5fd85a0a70df7929f27b60d7c20480dff80200802215,
    0x83a0e7aa22669eaa09da7f20c79204831fc80200802245,
    0x822087b20c7b1fc851f4831fc802008020080200802283,
    0x7f5fd84a0677e03859fe7c601821fc80dff80200802243,
    0x20280a02829e8821f87e2167da067fa008020080201a,
    0x208821ec831ec7f2147d20c7f2008020080200802048,
    0x1fd7f6007d22780de2849e98060e7ea037fe00802008,
    0x20280a0e859b0802387a20e7f9fa80a0080200802016,
    0x1fe7fa047f21a849b681a247b2167f9f481200802006,
    0x2048120c8719c7f24c77220801e88220080200802044,
    0x1fd7f6067ea1d845ba82a197c6107f1fd80600802004,
    0x1fa7ea22829c4812247d202809fa80a0080200802042,
    0x7f5fd821fc81a027e2047f6018020080200801e1b,
    0x80e037e2047e9fe821fc80dff8020080200801e49,
    0x7e9fa841f8832047c2087ea028020080200801e09,
    0x7d9f68b204762107d1fc849fa8020080200801e07,
    0x7d9f68e2106b214821f0879f68020080200801e05,
    0x80e037c9fe841fc7fa027f6018020080200801e13,
    0x7e9fa8720478208811fc819fe8020080200801e03,
    0x7f5fd83a027c204809fe80dff8020080200801e41,
    0x1fd7f6087f206809f8811fd8060080200801c0a,
    0x1fd7f60e809f0812027fa037fe0080200801c02]
  | 3 => [
    0x208821fc871d4891c8822007823c772247d200802008020080200802c2b,
    0x1f87e1f876240702707c1f88e1988e1d084200802008020080200802c29,
    0x208822088a1c0901908420872268722307c200802008020080200802c59,
    0x1f07c1f06c280602e0781f09c1309c1a088200802008020080200802c57,
    0x208822088a1c0901908420872268722307c200802008020080200802c55,
    0x1f87e1f876240702707c1f88e1988e1d084200802008020080200802c85,
    0x208821fc871d4891c8822007823c772247d200802008020080200802c83,
    0x822087c21078200841f0861f88020080200802008020080200802a2c,
    0x812047e2087b1fc841f0871fc7e2087d204802008020080200802a2a,
    0x822087c21078200841f0861f88020080200802008020080200802a5a,
    0x7f9fe882186e220789fa899f67b1f4891ec849fa8020080200802a1a,
    0x7d1f4861e88d204782207320c821f8831fc802008020080200802a28,
    0x7e1f8841f0882007c2107a2088020080200802008020080200802a58,
    0x80a02749daa59f671a3e5f9fe9b9e67aa0a7ea028020080200802a18,
    0x7f9fe822007f2047b9f6879ee872047a2107ba068020080200802a48,
    0x7e1f8841f0882007c2107a2088020080200802008020080200802a56,
    0x80a0283a16639dea09aaa3a0e60a3a78a127ba068020080200802a16,
    0x7d1f4861e88d204782207320c821f8831fc802008020080200802a86,
    0x80a027b9f6819d69c9fa77a3e60a1a869ea879f68020080200802a46,
    0x822087c21078200841f0861f88020080200802008020080200802a54,
    0x7f9fe801f88a21073a266f9fe8b1e4871f4819fe8020080200802a14,
    0x812047e2087b1fc841f0871fc7e2087d204802008020080200802a84,
    0x80a027ea0287a1e67a167b9cea19de7ca1278a0a8020080200802a44,
    0x822087c21078200841f0861f88020080200802008020080200802a82,
    0x7f9fe8420877204829f289a067520c801f8849fa8020080200802a42,
    0x1fc7f21280a06879bc871e07c23278a1e7da00802008020080281b,
    0x20280a0a849ae7ba2a68ace779de919828c9ee81a0080200802819,
    0x1fe7fa0c811fc851d2829fe7ba287c208801fa80a0080200802809,
    0x20c831ec871c8822087a22c7b20c7f200802008020080200802827,
    0x208821c4792807c2209c0d8922046d2a0702187e20080200802817,
    0x20c831ec871c8822087a22c7b20c7f200802008020080200802887,
    0x1fa7ea1a80a168d9828e9b679a5e71a3a7aa067fa0080200802847,
    0x202809fa809e278a6a7c9f68d97e85a2679a1e7da0080200802807,
    0x1fa7ea26839b6819fe71a96799e28a9ba869fa80a0080200802815,
    0x208821ec831b8722986a2888617c931b8862008020080200802845,
    0x202809ee7da468598a849fe6fab27a9ba8a9d683a0080200802805,
    0x202809ee7da3e839ce8d98e7fa4a74a327c9fa80a0080200802843,
    0x1fe7fa10821d47f22a7ca16859b4832187c2127ea0080200802803,
    0x1fc7f216819e6839e47d2307c206819ee81a008020080200802841,
    0x7f9fe809fa831fc812047da067ea0280200802008020080261c,
    0x80a027fa067d2047f1fc829fa819fe80200802008020080264a,
    0x7f1fc829fa83a067b20c7c200829fa819fe802008020080260a,
    0x81a067aa0284a027aa027e9ea8f9f67ba0e7ba0680200802608,
    0x7f1fc88210691f4951d4952245a228831ec891f480200802606,
    0x81a06769f2929fa7aa226a9fa939e681a067ba0680200802604,
    0x80a027ea027f1fc831fc80a027ea02802008020080200802612,
    0x7f1fc84a027ca0a7b1fc861f880a027ea028020080200802602,
    0x7f9fe819fe812047d2047f9fe819fe802008020080200802640,
    0x1fe7fa027ea0c7f204811f6819fa80a00802008020080240b,
    0x1f67da0e79a347d204851d6859ee81a008020080200802449,
    0x1fa7ea167f9fc831e48120a7ea067fa008020080200802413,
    0x1fe7fa067fa04811f4811fe7fa067fa008020080200802401]
  | 4 => [
    0x82208701e09c1d0922285c2307e1f8861f8802008020080262b,
    0x7c1f0922087824062228822087c2107a2088020080200802629,
    0x842106e1f88e1d894210682207e1f8861f88020080200802659,
    0x822087e21872208821e88c1f080200802008020080200802627,
    0x781e0a4210582206c170dc17090200742108020080200802657,
    0x822087e21872208821e88c1f080200802008020080200802687,
    0x842106e1f88e1d894210682207e1f8861f88020080200802655,
    0x7c1f0922087824062228822087c2107a2088020080200802685,
    0x82208701e09c1d0922285c2307e1f8861f88020080200802683,
    0x210841b07c24070280801b08c1d084200802008020080242c,
    0x1e0782707c2009016088220782307c200802008020080242a,
    0x210841e0881c080220782307c20080200802008020080245a,
    0x208821e8821c872278662a0781e0881d0842008020080241a,
    0x210841e0881c080220782307c200802008020080200802428,
    0x1f07c22078240801e0881d084200802008020080200802458,
    0x1f07c208722907c1f8961388e200782487a20080200802418,
    0x208821f8861e88a1c88a1d084200802008020080200802448,
    0x1f07c22078240801e0881d084200802008020080200802456,
    0x20882200881d08c1b88620080208821e88220080200802416,
    0x210841e0881c080220782307c200802008020080200802486,
    0x1f07c22078248821c88a1c8822187e2008020080200802446,
    0x210841e0881c080220782307c200802008020080200802454,
    0x1e0782707c2009016088220782307c2008020080200802484,
    0x208821d07c2106c2a872210841c8822187e20080200802444,
    0x210841b07c24070280801b08c1d0842008020080200802482,
    0x8220878200801e0901e0861f880200802008020080222d,
    0x84210712047e1c89c1c08e1e8831fc802008020080221b,
    0x7d1f47e1c8991b49c1f07721c76208831fc80200802219,
    0x7e1f8821e88a1e8861f880200802008020080200802289,
    0x842107b22c6e228782107e2087d2048020080200802249,
    0x7a1e8982007e258502407e1f8882007a20880200802217,
    0x7d1f48e2087d244602407320c821f8831fc80200802247,
    0x7e1f8821e88a1e8861f880200802008020080200802225,
    0x852147a23869234742107f1fc821f8831fc80200802215,
    0x7a1e88c1d0921e87c1f08a1e8882007a20880200802245,
    0x852146a1f8851a4b01c08320c76208831fc80200802243,
    0x8220878200801e0901e0861f8802008020080200802281,
    0x208821e08020078240782187e200802008020080201c,
    0x208821f8861d8861e88220080200802008020080204a,
    0x204811f8821ec7f2107c21c7f1f8821f481200802008,
    0x1f87e2087a2387e200881b8861f87e2187e200802006,
    0x208821f8861d8861e882200802008020080200802014,
    0x204811f8821ec7f2107c21c7f1f8821f481200802004,
    0x210841c8821f07427074220801e88220080200802042,
    0x86218762386a2287a208802008020080200801e5b,
    0x822087c21078200841f0861f88020080200801e09,
    0x7e1f8841f0882007c2107a2088020080200801e07,
    0x7e1f8841f0882007c2107a2088020080200801e05,
    0x86218762386a2287a208802008020080200801e53,
    0x7f1fc821f8842007e2087d2048020080200801e13,
    0x822087c21078200841f0861f88020080200801e03,
    0x812047e2087c200821f8831fc8020080200801e41,
    0x204811f8821f0802087e20c7f20080200801c0a,
    0x204811f8821f0802087e20c7f20080200801c02]
  | _ => []
def parts (j : ℕ) := (records j).map decode

def ul (i : ℕ) : E := tab (parts i)
def vr (i : ℕ) : E :=
  -(tab ((parts i).map fun (h,j,k,l) => (14-h,k,j,l)))

def left (j : ℕ) : E :=
  if j=0 then mark * raw * base
  else mark * line dc * (ds (H (j-1)) * base - H (j-1)*ds base)
def right (j : ℕ) : E :=
  (mark * numsum j + (q^2-1)*mixed*oddrow j) * base +
  mark * (dq (qprim j)*base - qprim j*dq base) +
  (E.pd 2 (ul j) + E.pd 3 (vr j) - ul j - vr j) * base -
  ul j * E.pd 2 base - vr j * E.pd 3 base

structure Yes (p : Bool) : Type where
  proof : p = true

end KP.Box

namespace KP.Box
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def coreCert0 : Yes (E.check (left 0) (right 0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def coreCert1 : Yes (E.check (left 1) (right 1)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def coreCert2 : Yes (E.check (left 2) (right 2)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def coreCert3 : Yes (E.check (left 3) (right 3)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def coreCert4 : Yes (E.check (left 4) (right 4)) := ⟨by decide +kernel⟩

lemma core_ok (j : ℕ) (hj : j ≤ 4) : E.check (left j) (right j) = true := by
  interval_cases j
  · exact coreCert0.proof
  · exact coreCert1.proof
  · exact coreCert2.proof
  · exact coreCert3.proof
  · exact coreCert4.proof

end KP.Box

/-! ## Boundary certificates -/

namespace KP.Box

def E.subst (g : Ix → E) : E → E
  | .scalar z => .scalar z
  | .x i => g i
  | .plus a b => a.subst g + b.subst g
  | .prod a b => a.subst g * b.subst g
  | .power a n => a.subst g ^ n

def loG : Ix → E := ![s,q,0,v]
def hiG : Ix → E := ![s,q,v,0]
def f1 := 1+s+(s^2-s)*v
def f0 := s^2*v-1
def fc := s^4*v+s^2*v-s^2+1
def edgeD := f1*f0*fc
def am := q^2+(1-v)*s*q+s^2*v
def bm := q^2-s^2*v
def ap := 1+(1-v)*s*q+s^2*v*q^2
def bp := 1-s^2*v*q^2
def qMinus := q*(q+s)*am*bm
def qPlus := (1+s*q)*ap*bp
def kout (j : ℕ) :=
  line (auxC j 4)*s*(s-1)*f0*fc + line (auxC j 5)*s^2*f1*fc +
  line (auxC j 6)*s^2*(1+s^2)*f1*f0 + line (auxC j 7)*edgeD

def edgeRecords : ℕ → List ℕ
  | 0 => [
    0x2017fe027fa017fe008020080200802008020080200802501,
    0x805ff809fe805ff8020080200802008020080200802302,
    0x8060080e0080e0080600802008020080200802008022c2,
    0x8060180a047fe037fa00802008020080200802008022c1,
    0x1ff805fe809ff8060080200802008020080200802103,
    0x2017fa027edff7f9fe806008020080200802008020c3,
    0x2018020380a01809ff80200802008020080200802082,
    0x8060081204802027f9fe806008020080200801e83,
    0x2017fe027fa017fe00802008020080200801cc5,
    0x1ff7fe008020180600802008020080200801c42,
    0x1ff80e0280a037fe00802008020080200801c81,
    0x805ff8120080e01802008020080200801a85,
    0x7fe0180200805ff802008020080200801a84,
    0x7fdff80601806017fdff8020080200801a43,
    0x7fdff8020080601802008020080200801a41,
    0x1ff7fe0080201806008020080200801844,
    0x7f9fe7f9fe802008020080200801645]
  | 1 => [
    0x809f87f21073a60662706ba287b20080a008020080200802008020080200803301,
    0x202822107c1ea8a170b4136b2180901de82200802008020080200802008030c2,
    0x2028420876212761e0a0186a41988a1e682200802008020080200802008030c1,
    0x7fa00811f8849f0822007ca107d2087fa0080200802008020080200802f03,
    0x812067c200841de8f1e07d212762207e20a7f200802008020080200802ec3,
    0x80a087b1d8949d86f2c049aa8751e8819f881200802008020080200802e82,
    0x2027e204871c69b1789a1ae882047f20a7f200802008020080200802cc4,
    0x2047e1d88aa1865284819a4a419075a40792147ea008020080200802c83,
    0x1f48021474268642686c2247c2048020080200802008020080200802d02,
    0x1fc7aa04941d074a586024c8f9a48c1e881a00802008020080200802c81,
    0x809e07c2405dae05b29067a306a2307aa107f2008020080200802a84,
    0x7f1f284234711e6901989921e6c2347720a802008020080200802a42,
    0x202811fc7f1fe7e208821fe811fc7f202802008020080200802841,
    0x7e204821d498188a01a88a1f47e204802008020080200802685,
    0x8522a761e47d18eac1989f1c67e2047f2028020080200802644,
    0x8221e7d1ac872027e268741e2851ec831fe8020080200802643,
    0x80a047f1fc7f9f8822087fa047f1fc80a008020080200802602,
    0x210831c48c1f4632d850288791e4841f48120080200802445,
    0x1fc7f214811e8821f87e21c7f1f4812008020080200802403,
    0x7a9ec991f46ba685e218999ac891f480a0080200802204,
    0x1f07d24c7b1c4961888a2486d22c7b20480200802005]
  | 2 => [
    0x7ee00845ec859f47ca147be0c7f60080200802008020080200802b01,
    0x1fb802117b2167d1f2851ef831fd802008020080200802008028c2,
    0x1fb7e2077d20e8c1d6802077a2137f2008020080200802008028c1,
    0x816007be147aa0c839ec845f480e00802008020080200802703,
    0x7da058a9d18e1da6d25277a11849ed8120080200802008026c3,
    0x7edf881df483a3075a0081de884dfc802008020080200802682,
    0x1fb802117b2167d1f2851ef831fd8020080200802008024c4,
    0x1f67c20c78628a158c76a2a72a28815f88060080200802483,
    0x20281df476e20899e4819fe7ce087fe008020080200802481,
    0x7edf881df483a3075a0081de884dfc8020080200802284,
    0x80a077d1db88226792067f9f3821ff8020080200802242,
    0x204839e56c24b971ba8020279a11801ff80200802043,
    0x203819f57c20e831fa801ff7fa018020080200802041,
    0x80a077d1db88226792067f9f3821ff80200801e44,
    0x80e067d5f083a0c7ea007fdfe8060080200801e02,
    0x206831ea7821c861f4801fe7f20280200801c03,
    0x80e067d5f083a0c7ea007fdfe80600801a04]
  | 3 => [
    0x80a0080a0878a2870a307d9f08d9c8899e881a0080200802008020080200803302,
    0x7fa00811f8849f0822007ca107d2087fa008020080200802008020080200803300,
    0x202801f6809f67f2067fa3a762227b9d28b1e2849fc8020080200802008030c3,
    0x20280a06861f2829ee7421679a12861f6839fa802008020080200802008030c2,
    0x20a801e88a1b2901f07c23e702287a2068020080200802008020080200803101,
    0x1fe82a147d23a719c08e19295a247523676a08802008020080200802008030c1,
    0x1fe7f200802067f2107c20a811f0841f281200802008020080200802008030c0,
    0x7fa00811f8849f0822007ca107d2087fa0080200802008020080200802f04,
    0x811fe7ca107721e829f08b1da81a007d20a7fa00802008020080200802ec4,
    0x80a047e9fc809ea839f880a1e7da1c7b9f6809f0831fe8020080200802e83,
    0x7f9fc7f1f286a387a1ee809ac8b21e79a207c202802008020080200802e81,
    0x20280200821e6881d4881fe7c2287621a7c204802008020080200802cc5,
    0x204801fe879d4841ee7da1c7c21a7aa0c801fa80a008020080200802c84,
    0x1fa802107a22a78200841de881f0821fe80200802008020080200802d03,
    0x1fe7fa047fa0a81a0075a227aa048a9d6849f880a008020080200802c82,
    0x809fc8122476a34751cc8d9b48f20c7ba1c7b2048020080200802a85,
    0x80a04802047e9f8801f881a04802047fa00802008020080200802a80,
    0x1f87d20a79a188d1c29b9a87f21e6ca48772167ea0080200802844,
    0x1fe8120e7b9fa7f20a7da227b1f2869e6851f680a0080200802843,
    0x202809fe831fe7fa027a1fe7fa0283202809fe8020080200802842,
    0x2027f9f48520e7ca087a1ee84a04812027fa008020080200802841,
    0x202811fc7f1fe7e208821fe811fc7f202802008020080200802840,
    0x7e1f6821d88b2566b250701b2941d8872027f20080200802645,
    0x7f9fc80a007f9fc80a0082a147da007e9f481a0080200802603,
    0x80a047f1fc7f9f8822087fa047f1fc80a008020080200802601,
    0x204821ea7720c7d2228e1ec841ee7b2047d20680200802404,
    0x1fe7f208831f67e2007e20a831f87f2028020080200802402,
    0x81a0c791d486a0886238769ec811f481a0080200802205]
  | 4 => [
    0x7e200841e0901c08c1e082200802008020080200802008020080200802f41,
    0x1f880210782407023078208802008020080200802008020080200802d02,
    0x1f87f200712407a2108e1c8871f08120080200802008020080200802d01,
    0x822007c22070240742207e2008020080200802008020080200802b43,
    0x7c208891c0af1409e1b076238792107f200802008020080200802b03,
    0x7e1fc801c4901e8842387221c7c20480200802008020080200802ac2,
    0x1f8802107824070230782088020080200802008020080200802904,
    0x1f07e1f45c29474228b01389e1a4842048020080200802008028c3,
    0x20c861ec801f86c2587023c7e1fc802008020080200802008028c1,
    0x7e1fc801c4901e8842387221c7c2048020080200802008026c4,
    0x832187b2007e1b0961c08f1f87f200802008020080200802682,
    0x2188c1d8811e04d2d05a298861d8851f08120080200802483,
    0x832187b2007e1b0961c08f1f87f2008020080200802284,
    0x7f2108b1e0861e0762207b2107f2008020080200802281,
    0x1fc8422c78218781d8881ec841fc8020080200802042,
    0x1fc7e20480208841f8801fc7e2048020080200802041,
    0x7e224981bc8c1b86824876224801fc80200801e43,
    0x7f1f881200822107e2007f1f88120080200801e02,
    0x1fc8422c78218781d8881ec841fc80200801c44,
    0x1f87c20880210881f0801f87c20880200801c03,
    0x7f1f881200822107e2007f1f881200801a04]
  | _ => []
def edgeParts (j : ℕ) := (edgeRecords j).map decode
def epm (j : ℕ) := tab (edgeParts j)
def epp (j : ℕ) := tab ((edgeParts j).map fun (i,k,l,c) => (6-i,k,l,c))

def edgeL (j : ℕ) :=
  -(f1*f0*(q^3*(q+s)*ap*bp*(ul j).subst loG+(1+q*s)*am*bm*(vr j).subst hiG))
def edgeR (j : ℕ) :=
  q^2*mark*(qMinus*qPlus*kout j+qPlus*epm j+qMinus*epp j)

def qBound (j : ℕ) := (edgeParts j).all fun e => decide (e.1 < 6)
lemma qBound_ok (j : ℕ) (hj : j ≤ 4) : qBound j = true := by
  interval_cases j <;> decide +kernel

end KP.Box
namespace KP.Box
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def edgeCert0 : Yes (E.check (edgeL 0) (edgeR 0)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def edgeCert1 : Yes (E.check (edgeL 1) (edgeR 1)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def edgeCert2 : Yes (E.check (edgeL 2) (edgeR 2)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def edgeCert3 : Yes (E.check (edgeL 3) (edgeR 3)) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private def edgeCert4 : Yes (E.check (edgeL 4) (edgeR 4)) := ⟨by decide +kernel⟩

lemma edges_ok (j : ℕ) (hj : j ≤ 4) : E.check (edgeL j) (edgeR j) = true := by
  interval_cases j
  · exact edgeCert0.proof
  · exact edgeCert1.proof
  · exact edgeCert2.proof
  · exact edgeCert3.proof
  · exact edgeCert4.proof

end KP.Box

/-! ## Factorial moments, Euler derivatives and Laurent coefficient maps -/

namespace KP
namespace Moments
open Polynomial Box.E
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The sum of the factorial-weighted coefficients in one variable. -/
def fact (R : Type*) [CommRing R] : Polynomial R →+ R where
  toFun p := p.sum fun i x => x * (i.factorial : R)
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma fact_mono (x : R) (i : ℕ) : fact R (monomial i x) = x * (i.factorial : R) :=
  sum_monomial_index (n:=i) x (fun i y => y * (i.factorial : R)) (zero_mul _)

lemma fact_C (x : R) : fact R (C x) = x := by
  rw [← monomial_zero_left, fact_mono, Nat.factorial_zero, Nat.cast_one, mul_one]

lemma fact_C_mul (x : R) (p : Polynomial R) : fact R (C x * p) = x * fact R p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]
  | monomial i y => rw [← monomial_zero_left, monomial_mul_monomial, zero_add, fact_mono,
      fact_mono, mul_assoc]

lemma fact_mul_X_pow (x : R) (i : ℕ) :
    fact R (C x * X^i) = x * (i.factorial : R) := by
  rw [C_mul_X_pow_eq_monomial, fact_mono]

lemma fact_ibp (p : Polynomial R) :
    fact R (derivative p - p) = -constantCoeff p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm, map_add, hp, hq, map_add]
    abel
  | monomial i y =>
    cases i with
    | zero =>
      rw [monomial_zero_left, derivative_C, zero_sub, map_neg, fact_C, show constantCoeff (C y) = y from coeff_C_zero]
    | succ i =>
      rw [map_sub, derivative_monomial_succ, fact_mono, fact_mono, Nat.factorial_succ]
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, show constantCoeff (X : R[X]) = 0 from coeff_X_zero, zero_pow (by omega),
          mul_zero, neg_zero]
      push_cast
      ring

/-- Apply an additive map to each polynomial coefficient. -/
def liftP (f : R →+ S) : Polynomial R →+ Polynomial S where
  toFun p := p.sum fun i x => monomial i (f x)
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (fun _ => by simp)
    (fun _ _ _ => by rw [map_add, map_add])

lemma liftP_mono (f : R →+ S) (i : ℕ) (a : R) :
    liftP f (monomial i a) = monomial i (f a) :=
  sum_monomial_index (n:=i) a (fun i y => monomial i (f y)) (by simp)

lemma liftP_C (f : R →+ S) (a : R) : liftP f (C a) = C (f a) := by
  rw [← monomial_zero_left, liftP_mono, monomial_zero_left]

lemma liftP_mul {d : R →+ R} (h : Diff d) : Diff (liftP d) := by
  constructor
  intro p q
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [add_mul,map_add,hp,hr,map_add,add_mul,add_mul]; abel
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      rw [mul_add,map_add,hq,hr,map_add,mul_add,mul_add]; abel
    | monomial j b =>
      rw [monomial_mul_monomial, liftP_mono, liftP_mono, liftP_mono, monomial_mul_monomial,
        monomial_mul_monomial, h.leibniz, map_add]

lemma liftP_X {d : R →+ R} (h : Diff d) : liftP d X = 0 := by
  have h1 : d 1 = 0 := by simpa using h.dint 1
  rw [← monomial_one_one_eq_X, liftP_mono, h1, map_zero]

lemma fact_liftP (f : R →+ S) (p : Polynomial R) :
    fact S (liftP f p) = f (fact R p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial i a =>
    rw [liftP_mono, fact_mono, fact_mono, mul_comm, mul_comm a, ← nsmul_eq_mul,
      ← nsmul_eq_mul, map_nsmul]

lemma fact_map (f : R →+* S) (p : Polynomial R) :
    fact S (p.map f) = f (fact R p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add, map_add]
  | monomial i a => rw [Polynomial.map_monomial, fact_mono, fact_mono, map_mul, map_natCast]

def dp (R : Type*) [CommRing R] : Polynomial R →+ Polynomial R :=
  (Polynomial.derivative (R := R)).toAddMonoidHom
lemma dp_diff (R : Type*) [CommRing R] : Diff (dp R) := ⟨fun _ _ => derivative_mul⟩

abbrev Q := LS ℚ
abbrev Y := Polynomial Q
abbrev Z := Polynomial Y
def outer : Z →+* Y := constantCoeff
def inner : Z →+* Y := Polynomial.mapRingHom (constantCoeff : Y →+* Q)
def both : Z →+ Q := (fact Q).comp (fact Y)
def du := dp Y
def dv := liftP (dp Q)
def dqt := liftP (θ ℚ)
def dqb := liftP dqt

lemma ibp_u (p : Z) : both (du p - p) = -fact Q (outer p) := by
  change fact Q (fact Y (derivative p - p)) = _
  rw [fact_ibp,map_neg]; rfl

lemma ibp_v (p : Z) : both (dv p - p) = -fact Q (inner p) := by
  change fact Q (fact Y (liftP (dp Q) p - p)) =
    -fact Q (p.map (constantCoeff : Y →+* Q))
  rw [map_sub, fact_liftP, fact_map]
  exact fact_ibp _

lemma dqt_diff : Diff dqt := liftP_mul ⟨(θ_isEuler ℚ).mul⟩
lemma dqb_diff : Diff dqb := liftP_mul dqt_diff
lemma both_dq (p : Z) : both (dqb p) = θ ℚ (both p) := by
  unfold dqb dqt both
  rw [AddMonoidHom.comp_apply, fact_liftP, fact_liftP]
  rfl

end
end Moments
end KP
namespace KP
namespace Moments
open HahnSeries Box.E
noncomputable section
variable {R U V : Type*} [CommRing R] [CommRing U] [CommRing V]

lemma expanded (x : LS R) (y : LS U) (a b : LS V)
    (ha : a.support ⊆ x.support) (hb : b.support ⊆ y.support) (n : ℤ) :
    (a*b).coeff n =
      ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support n,
        a.coeff ij.1 * b.coeff ij.2 := by
  rw [coeff_mul]
  apply Finset.sum_subset
  · intro ij hij
    simp only [Finset.mem_antidiagonal] at hij ⊢
    exact ⟨ha hij.1,hb hij.2.1,hij.2.2⟩
  · intro ij hij hij'
    by_cases h : a.coeff ij.1 = 0
    · rw [h,zero_mul]
    · have h' : b.coeff ij.2 = 0 := by
        by_contra z
        exact hij' (Finset.mem_antidiagonal.mpr ⟨h,z,(Finset.mem_antidiagonal.mp hij).2.2⟩)
      rw [h',mul_zero]

def extR (f : R →+* U) : LS R →+* LS U where
  toFun := liftL f.toAddMonoidHom
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    ext n
    rw [coeff_liftL, coeff_one, coeff_one]
    split <;> simp
  map_mul' x y := by
    ext n
    rw [coeff_liftL, coeff_mul,
      expanded x y (liftL f.toAddMonoidHom x) (liftL f.toAddMonoidHom y) (supp_diagon (fun _ => f.toAddMonoidHom) x)
        (supp_diagon (fun _ => f.toAddMonoidHom) y), map_sum]
    apply Finset.sum_congr rfl
    intro ij _
    exact map_mul f _ _

lemma coeff_extR (f : R →+* U) (x : LS R) (i : ℤ) :
    (extR f x).coeff i = f (x.coeff i) := rfl

lemma extR_single (f : R →+* U) (n : ℤ) (r : R) :
    extR f (single n r) = single n (f r) := by
  ext i
  rw [coeff_extR, coeff_single, coeff_single]
  split <;> simp

lemma extR_tm (f : R →+* U) : extR f (tm R) = tm U := by
  rw [tm, extR_single, map_one]; rfl

lemma extR_c (f : R →+* U) (r : R) : extR f (C r) = C (f r) := extR_single f 0 r

lemma extR_comp (f : R →+* U) (g : U →+* V) (x : LS R) :
    extR g (extR f x) = extR (g.comp f) x := by ext; rfl

lemma extR_id (x : LS R) : extR (RingHom.id R) x = x := by ext; rfl

lemma liftL_left (f : R →+* U) (g : R →+* V) (h : U →+ V)
    (hf : ∀ x y, h (f x * y) = g x * h y) (x : LS R) (y : LS U) :
    liftL h (extR f x * y) = extR g x * liftL h y := by
  ext n
  rw [coeff_liftL,
    expanded x y (extR f x) y (supp_diagon (fun _ => f.toAddMonoidHom) x) (Set.Subset.rfl),
    expanded x y (extR g x) (liftL h y) (supp_diagon (fun _ => g.toAddMonoidHom) x) (supp_diagon (fun _ => h) y),
    map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  exact hf _ _

lemma liftL_extR (f : R →+* U) (g : R →+* V) (h : U →+ V)
    (hf : ∀ x, h (f x) = g x) (x : LS R) : liftL h (extR f x) = extR g x := by
  ext n
  exact hf _

lemma liftL_diff {d : R →+ R} (h : Diff d) : Diff (liftL d) :=
  ⟨liftL_mul d h.leibniz⟩

lemma liftL_single (h : R →+ U) (n : ℤ) (r : R) :
    liftL h (single n r) = single n (h r) := by
  ext i
  rw [coeff_liftL, coeff_single, coeff_single]
  split <;> simp

lemma liftL_const {d : R →+ R} (h : Diff d) : liftL d (tm R) = 0 := by
  have h1 : d 1 = 0 := by simpa using h.dint 1
  rw [tm, liftL_single, h1]
  simp

lemma liftL_c (h : R →+ U) (r : R) : liftL h (C r) = C (h r) := liftL_single h 0 r

lemma θ_c (r : R) : θ R (C r) = 0 := by
  ext n
  rw [θ_coeff,C_apply]
  by_cases hn : n = 0
  · simp [hn]
  · simp [coeff_single_of_ne hn]

def intoY : Q →+* Y := Polynomial.C
def intoZ : Q →+* Z := Polynomial.C.comp Polynomial.C
def ymom : LS Y →+ LS Q := liftL (fact Q)
def zmom : LS Z →+ LS Q := liftL (U:=Z) (V:=Q) both
def constQ : ℚ →+* Q := C
def constZ : ℚ →+* Z := intoZ.comp constQ
def constY : ℚ →+* Y := intoY.comp constQ
def projY : LS Y →+ Q := (liftL (ct ℚ)).comp ymom
def projZ : LS Z →+ Q := (liftL (ct ℚ)).comp zmom

lemma ymul (x : Q) (y : LS Y) : projY (extR constY x * y) = x * projY y := by
  have ef := liftL_left constY constQ (fact Q)
    (fun a b => fact_C_mul (constQ a) b) x y
  have eg := liftL_left constQ (RingHom.id ℚ) (ct ℚ) (by
    intro a b
    change (single 0 a * b : Q).coeff 0 = a * b.coeff 0
    rw [coeff_single_mul, sub_zero]) x (ymom y)
  unfold projY
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply, show ymom _ = extR constQ x * ymom y from ef, eg, extR_id]

lemma zmul (x : Q) (y : LS Z) : projZ (extR (R:=ℚ) (U:=Z) constZ x * y) = x * projZ y := by
  have ef := liftL_left (R:=ℚ) (U:=Z) (V:=Q) constZ constQ both (by
    intro a b
    change fact Q (fact Y (Polynomial.C (Polynomial.C (constQ a)) * b)) = _
    rw [fact_C_mul, fact_C_mul]; rfl) x y
  have eg := liftL_left constQ (RingHom.id ℚ) (ct ℚ) (by
    intro a b
    change (single 0 a * b : Q).coeff 0 = a * b.coeff 0
    rw [coeff_single_mul, sub_zero]) x (zmom y)
  unfold projZ
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, show zmom _ = extR constQ x * zmom y from ef, eg, extR_id]

lemma sEuler (y : LS Z) : projZ (θ Z y) = θ ℚ (projZ y) := by
  unfold projZ zmom
  rw [AddMonoidHom.comp_apply, liftL_θ, liftL_θ]
  rfl

lemma qEuler (y : LS Z) : projZ (liftL (U:=Z) (V:=Z) dqb y) = 0 := by
  ext n
  change ct ℚ (both (dqb (y.coeff n))) = 0
  rw [both_dq, ct_θ]

lemma project_u (y : LS Z) :
    projZ (liftL (U:=Z) (V:=Z) du y - y) = -projY (extR (R:=Z) (U:=Y) outer y) := by
  ext n
  change ct ℚ (both (du (y.coeff n)-y.coeff n)) = _
  rw [ibp_u, map_neg]
  rfl

lemma project_v (y : LS Z) :
    projZ (liftL (U:=Z) (V:=Z) dv y - y) = -projY (extR (R:=Z) (U:=Y) inner y) := by
  ext n
  change ct ℚ (both (dv (y.coeff n)-y.coeff n)) = _
  rw [ibp_v, map_neg]
  rfl

end
end Moments
end KP
namespace KP.Moments
open HahnSeries
open Box
noncomputable section
variable {R : Type*} [CommRing R]

/-- Regularity at s = 0 and the value there. -/
structure Head (x : LS R) (a : R) : Prop where
  van : ∀ i : ℤ, i < 0 → x.coeff i = 0
  c : x.coeff 0 = a

variable {x y : LS R} {a b : R}
lemma Head.headC (a : R) : Head (C a) a :=
  ⟨fun _ h => coeff_single_of_ne h.ne, coeff_single_same 0 a⟩

lemma Head.headtm (R : Type*) [CommRing R] : Head (tm R) 0 :=
  ⟨fun _ h => coeff_single_of_ne (by omega), coeff_single_of_ne (by decide)⟩

lemma Head.add (h : Head x a) (k : Head y b) : Head (x+y) (a+b) := by
  constructor
  · intro i hi
    rw [coeff_add,h.van _ hi,k.van _ hi,add_zero]
  · rw [coeff_add,h.c,k.c]

lemma Head.mul (h : Head x a) (k : Head y b) : Head (x*y) (a*b) := by
  have hz {i j : ℤ} (e : i+j < 0) : x.coeff i * y.coeff j = 0 := by
    by_cases hi : i < 0
    · rw [h.van _ hi,zero_mul]
    · rw [k.van _ (by omega),mul_zero]
  constructor
  · intro i hi
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => hz ?_
    rw [(Finset.mem_antidiagonal.mp hij).2.2]
    exact hi
  · rw [coeff_mul, Finset.sum_eq_single (0,0)]
    · exact congrArg₂ (· * ·) h.c k.c
    · rintro ⟨i,j⟩ hij hij'
      have e := (Finset.mem_antidiagonal.mp hij).2.2
      change i+j = 0 at e
      have hn : i ≠ 0 := fun h0 => hij' (Prod.ext h0 (show j=0 by omega))
      by_cases hi : i < 0
      · exact mul_eq_zero_of_left (h.van _ hi) _
      · exact mul_eq_zero_of_right _ (k.van _ (by omega))
    · intro hij
      by_cases hx : x.coeff 0 = 0
      · exact mul_eq_zero_of_left hx _
      · by_cases hy : y.coeff 0 = 0
        · exact mul_eq_zero_of_right _ hy
        · exact (hij (Finset.mem_antidiagonal.mpr ⟨hx,hy,zero_add _⟩)).elim

lemma Head.pow (h : Head x a) (k : ℕ) : Head (x^k) (a^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; simpa using headC (1:R)
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Head.unit [IsDomain R] (h : Head x a) (ha : IsUnit a) : IsUnit x := by
  have hc : x.coeff 0 ≠ 0 := h.c.symm ▸ ha.ne_zero
  have e : x.order = 0 := by
    refine le_antisymm (order_le_of_coeff_ne_zero hc) (le_of_not_gt fun l => ?_)
    have hx := coeff_order_eq_zero.mp (h.van _ l)
    exact hc (by rw [hx,coeff_zero])
  rw [HahnSeries.isUnit_iff, leadingCoeff_eq, e, h.c]
  exact ha

lemma headEval {g : Ix → LS R} {r : Ix → R} (h : ∀ i, Head (g i) (r i)) (e : E) :
    Head (E.ev4 g e) (E.ev4 r e) := by
  induction e with
  | scalar z =>
    rw [E.ev4,E.ev4]
    have h' := Head.headC (z:R)
    rw [map_intCast] at h'
    exact h'
  | x i => exact h i
  | plus a b ha hb => exact ha.add hb
  | prod a b ha hb => exact ha.mul hb
  | power a k ha => exact ha.pow k

def q0 : Q := tm ℚ
lemma q0_ne : q0 ≠ 0 := by
  intro h
  have k := congrArg (fun z : Q => z.coeff 1) h
  change (single (1:ℤ) (1:ℚ)).coeff 1 = (0:Q).coeff 1 at k
  rw [coeff_single_same,coeff_zero] at k
  exact one_ne_zero k

lemma q0_sq : q0^2 ≠ 1 := by
  intro h
  have k := congrArg (θ ℚ) h
  rw [pow_two,(θ_isEuler ℚ).mul,(θ_isEuler ℚ).one,show θ ℚ q0 = q0 from (θ_isEuler ℚ).X,
    ← pow_two,h] at k
  have h0 := congrArg (fun p : Q => p.coeff 0) k
  change ((1:Q)+1).coeff 0 = (0:Q).coeff 0 at h0
  rw [coeff_add, coeff_one, coeff_zero, if_pos rfl] at h0
  norm_num at h0

def zvars : Ix → LS Z := ![tm Z,C (intoZ q0),C Polynomial.X,C (Polynomial.C Polynomial.X)]
def yvars : Ix → LS Y := ![tm Y,C (intoY q0),0,C Polynomial.X]
def zinit : Ix → Z := ![0,intoZ q0,Polynomial.X,Polynomial.C Polynomial.X]
def yinit : Ix → Y := ![0,intoY q0,0,Polynomial.X]
lemma hzvars (i : Ix) : Head (zvars i) (zinit i) := by
  fin_cases i
  · exact Head.headtm _
  all_goals exact Head.headC _
lemma hyvars (i : Ix) : Head (yvars i) (yinit i) := by
  fin_cases i
  · exact Head.headtm _
  · exact Head.headC _
  · simpa [yvars,yinit] using Head.headC (0:Y)
  · exact Head.headC _

end
end KP.Moments

namespace KP
open Box
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def frac (a b : R) := Ring.inverse b * a

lemma frac_ok {b : R} (hb : IsUnit b) (a : R) : b * frac a b = a :=
  Ring.mul_inverse_cancel_left _ _ hb
lemma frac_eq {b x a : R} (hb : IsUnit b) (h : b*x=a) : frac a b = x :=
  (Ring.inverse_mul_eq_iff_eq_mul b a x hb).mpr h.symm

lemma map_frac (f : R →+* S) (a b : R) (hb : IsUnit b) :
    f (frac a b) = frac (f a) (f b) :=
  (frac_eq (hb.map f) (by rw [← map_mul, frac_ok hb])).symm

lemma map_ev (f : R →+* S) (g : Ix → R) (a : E) :
    f (E.ev4 g a) = E.ev4 (fun i => f (g i)) a := by
  induction a with
  | scalar z => exact map_intCast f _
  | x i => rfl
  | plus a b ha hb => rw [E.ev4, E.ev4, map_add, ha, hb]
  | prod a b ha hb => rw [E.ev4, E.ev4, map_mul, ha, hb]
  | power a n h => rw [E.ev4, E.ev4, map_pow, h]

lemma subst_ev (g : Ix → R) (f : Ix → E) (a : E) :
    E.ev4 g (a.subst f) = E.ev4 (fun i => E.ev4 g (f i)) a := by
  induction a with
  | scalar z | x z => rfl
  | plus a b ha hb => rw [E.subst,E.ev_add,ha,hb,E.ev4]
  | prod a b ha hb => rw [E.subst,E.ev_mul,ha,hb,E.ev4]
  | power a n h => rw [E.subst,E.ev_pow,h,E.ev4]

lemma ev0 (g : Ix → R) : E.ev4 g 0 = 0 := by rw [E.ev_num, Nat.cast_zero]
lemma ev1 (g : Ix → R) : E.ev4 g 1 = 1 := by rw [E.ev_num, Nat.cast_one]
lemma ev2 (g : Ix → R) : E.ev4 g 2 = 2 := by rw [E.ev_num]; norm_num

lemma ev_line [Algebra ℚ R] (g : Ix → R) (cs : List ℤ) :
    E.ev4 g (line cs) = pe (g 0) cs := by
  induction cs with
  | nil => rw [pe_nil]; exact ev0 g
  | cons c cs h =>
    change E.ev4 g (E.scalar c + s * line cs) = _
    rw [E.ev_add,E.ev_mul,h,pe_cons]
    rfl

lemma pe_map [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (x : R) (cs : List ℤ) :
    f (pe x cs) = pe (f x) cs := by
  induction cs with
  | nil => rw [pe_nil,map_zero,pe_nil]
  | cons c cs h => rw [pe_cons,pe_cons,map_add,map_mul,map_intCast,h]

structure Axis (g : Ix → R) (i : Ix) (r : R) (d : R →+ R) extends E.Diff d where
  coord : ∀ j, d (g j) = if i = j then r else 0

lemma Axis.calcD {g : Ix → R} {i : Ix} {r : R} {d : R →+ R} (h : Axis g i r d) (a : E) :
    d (E.ev4 g a) = r * E.ev4 g (E.pd i a) := h.toDiff.eval _ _ _ h.coord a

lemma Box.E.Diff.cross {d : R →+ R} (h : E.Diff d) (n b : R) (hb : IsUnit b) :
    d n * b - n * d b = b * b * d (frac n b) := by
  have e := h.leibniz b (frac n b)
  rw [frac_ok hb] at e
  rw [e]
  linear_combination (d b) * frac_ok hb n

lemma Box.E.Diff.cross_aux {d : R →+ R} (h : E.Diff d) (n b w : R) (hb : IsUnit b)
    (hw : IsUnit w) (h0 : d w = 0) :
    d n * b - n * d b = w * b * b * d (frac n (w*b)) := by
  have e := h.leibniz (w*b) (frac n (w*b))
  rw [frac_ok (hw.mul hb), h.leibniz w b, h0] at e
  rw [e]
  linear_combination (d b) * frac_ok (hw.mul hb) n

namespace Moments
open HahnSeries

abbrev regLS (A : Type*) [CommRing A] : CommRing (LS A) := inferInstance
local instance zr : CommRing (LS Z) := regLS Z
local instance yr : CommRing (LS Y) := regLS Y

def ze := E.ev4 zvars
def ye := E.ev4 yvars
def sD := θ Z
def qD := liftL (U:=Z) (V:=Z) dqb
def uD := liftL (U:=Z) (V:=Z) du
def vD := liftL (U:=Z) (V:=Z) dv
def zq : LS Z := C (intoZ q0)
def zc := extR (R:=ℚ) (U:=Z) constZ
def yc := extR constY

lemma zline (cs : List ℤ) : ze (line cs) = zc (pe q0 cs) := by
  rw [ze,ev_line,zc,pe_map,q0,extR_tm]
  congr 1 <;> exact Subsingleton.elim _ _

lemma yline (cs : List ℤ) : ye (line cs) = yc (pe q0 cs) := by
  rw [ye,ev_line,yc,pe_map,q0,extR_tm]
  rfl

lemma s_axis : Axis zvars 0 (tm Z) sD := by
  refine ⟨⟨(θ_isEuler Z).mul⟩,?_⟩
  intro i
  fin_cases i
  · exact (θ_isEuler Z).X
  all_goals exact θ_c _

lemma q_axis : Axis zvars 1 zq qD := by
  refine ⟨liftL_diff dqb_diff,?_⟩
  intro i
  fin_cases i
  · exact liftL_const dqb_diff
  · change liftL (U:=Z) (V:=Z) dqb (C (intoZ q0)) = C (intoZ q0)
    rw [liftL_c]
    unfold dqb dqt intoZ
    rw [RingHom.comp_apply,liftP_C,liftP_C,q0,(θ_isEuler ℚ).X]
  · change liftL (U:=Z) (V:=Z) dqb (C Polynomial.X) = 0
    rw [liftL_c,dqb,liftP_X dqt_diff,map_zero]
  · change liftL (U:=Z) (V:=Z) dqb (C (Polynomial.C Polynomial.X)) = 0
    rw [liftL_c,dqb,liftP_C,dqt,liftP_X ⟨(θ_isEuler ℚ).mul⟩,map_zero,map_zero]

lemma du_diff : E.Diff du := dp_diff _
lemma dv_diff : E.Diff dv := liftP_mul (dp_diff _)

lemma u_axis : Axis zvars 2 1 uD := by
  refine ⟨liftL_diff du_diff,?_⟩
  intro i
  fin_cases i
  · exact liftL_const du_diff
  · change uD (C (Polynomial.C (Polynomial.C q0))) = 0
    rw [uD,liftL_c]
    change C (Polynomial.derivative (Polynomial.C (Polynomial.C q0))) = (0:LS Z)
    rw [Polynomial.derivative_C,map_zero]
  · change uD (C Polynomial.X) = 1
    rw [uD,liftL_c]
    change C (Polynomial.derivative Polynomial.X) = (1:LS Z)
    rw [Polynomial.derivative_X,map_one]
  · change uD (C (Polynomial.C Polynomial.X)) = 0
    rw [uD,liftL_c]
    change C (Polynomial.derivative (Polynomial.C Polynomial.X)) = (0:LS Z)
    rw [Polynomial.derivative_C,map_zero]

lemma v_axis : Axis zvars 3 1 vD := by
  refine ⟨liftL_diff dv_diff,?_⟩
  intro i
  fin_cases i
  · exact liftL_const dv_diff
  · change vD (C (Polynomial.C (Polynomial.C q0))) = 0
    rw [vD,liftL_c,dv,liftP_C]
    change C (Polynomial.C (Polynomial.derivative (Polynomial.C q0))) = (0:LS Z)
    rw [Polynomial.derivative_C,map_zero,map_zero]
  · change vD (C Polynomial.X) = 0
    rw [vD,liftL_c,dv,liftP_X (dp_diff Q),map_zero]
  · change vD (C (Polynomial.C Polynomial.X)) = 1
    rw [vD,liftL_c,dv,liftP_C]
    change C (Polynomial.C (Polynomial.derivative Polynomial.X)) = (1:LS Z)
    rw [Polynomial.derivative_X,map_one,map_one]

end Moments
end
end KP

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL5 : CommRing (LS Z) := regLS Z
local instance yringL5 : CommRing (LS Y) := regLS Y

lemma mq0 : IsUnit q0 := isUnit_iff_ne_zero.mpr q0_ne
lemma zqU : IsUnit zq := (mq0.map intoZ).map (C : Z →+* LS Z)

lemma LU : IsUnit (ze L) := by
  apply (headEval hzvars L).unit
  simp only [L,E.ev_sub,E.ev_pow,s,q,u,v,E.ev4,zinit,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  convert (mq0.map intoZ).pow 2 using 1
  ring

lemma TU : IsUnit (ze T) := by
  apply (headEval hzvars T).unit
  simp only [T,E.ev_sub,E.ev_pow,s,q,u,v,E.ev4,zinit,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  convert (mq0.map intoZ).pow 2 using 1
  ring

lemma BU : IsUnit (ze base) := LU.mul TU
lemma UNeg (R : Type*) [CommRing R] : IsUnit ((0:R)-1) := by
  rw [zero_sub]; exact (isUnit_one (M:=R)).neg
lemma MU : IsUnit (ze mark) := by
  apply (headEval hzvars mark).unit
  have k := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr q0_sq)).map intoZ
  rw [map_sub,map_pow,map_one] at k
  simp [mark,mixed,E.ev_sub,E.ev_pow,s,q,E.ev4,zinit,
    mq0.map intoZ,k]
  exact UNeg Z

lemma yqU : IsUnit (ye q) := (mq0.map intoY).map (C : Y →+* LS Y)
lemma f1U : IsUnit (ye f1) := by
  apply (headEval hyvars f1).unit
  simp [E.ev_sub,E.ev_pow,f1,s,v,E.ev4,yinit]
lemma f0U : IsUnit (ye f0) := by
  apply (headEval hyvars f0).unit
  simp [E.ev_sub,E.ev_pow,f0,s,v,E.ev4,yinit]
  exact (isUnit_one (M:=Y)).neg
lemma fcU : IsUnit (ye fc) := by
  apply (headEval hyvars fc).unit
  simp [E.ev_sub,E.ev_pow,fc,s,v,E.ev4,yinit]
lemma ΔU : IsUnit (ye edgeD) := (f1U.mul f0U).mul fcU
lemma qmU : IsUnit (ye qMinus) := by
  apply (headEval hyvars qMinus).unit
  simp [E.ev_sub,E.ev_pow,qMinus,am,bm,s,q,v,E.ev4,yinit,mq0.map intoY]
lemma qpU : IsUnit (ye qPlus) := by
  apply (headEval hyvars qPlus).unit
  simp [E.ev_sub,E.ev_pow,qPlus,ap,bp,s,q,v,E.ev4,yinit]

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL6 : CommRing (LS Z) := regLS Z
local instance yringL6 : CommRing (LS Y) := regLS Y

def twist (i : ℤ) : ℚ →+ ℚ := ((-1:ℚ)^i) • AddMonoidHom.id ℚ

lemma twist_apply (i : ℤ) (x : ℚ) : twist i x = (-1:ℚ)^i*x := rfl

def negQ : Q →+* Q where
  toFun := diagon twist
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    ext i
    rw [coeff_diagon,twist_apply,coeff_one]
    split
    · subst i; simp
    · simp
  map_mul' a b := by
    ext n
    rw [coeff_diagon,coeff_mul,map_sum,
      expanded a b (diagon twist a) (diagon twist b) (supp_diagon _ a) (supp_diagon _ b)]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← (Finset.mem_antidiagonal.mp hij).2.2,coeff_diagon,coeff_diagon,
      twist_apply,twist_apply,twist_apply,zpow_add₀ (by norm_num : (-1:ℚ) ≠ 0)]
    ring

lemma negQ_ct (x : Q) : ct ℚ (negQ x) = ct ℚ x := by
  change (diagon twist x).coeff 0 = _
  rw [coeff_diagon,twist_apply,zpow_zero,one_mul]; rfl

lemma negQ_q0 : negQ q0 = -q0 := by
  ext i
  change (diagon twist q0).coeff i = _
  rw [coeff_diagon,twist_apply,coeff_neg,q0,tm]
  by_cases h : i = 1
  · subst i; simp
  · simp [coeff_single_of_ne h]

def flipY : Y →+* Y := Polynomial.mapRingHom negQ
def flipZ : Z →+* Z := Polynomial.mapRingHom flipY
def flipLS := extR (R:=Z) (U:=Z) flipZ
lemma flip_ct (p : LS Z) : projZ (flipLS p) = projZ p := by
  ext n
  change ct ℚ (fact Q (fact Y ((p.coeff n).map flipY))) = _
  rw [fact_map]
  change ct ℚ (fact Q ((fact Y (p.coeff n)).map negQ)) = _
  rw [fact_map,negQ_ct]
  rfl

lemma mRH {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Polynomial R) :
    Polynomial.mapRingHom f x = x.map f := rfl

lemma flip_s : flipLS (ze s) = ze s := extR_tm _
lemma flip_q : flipLS (ze q) = -ze q := by
  change extR (R:=Z) (U:=Z) flipZ (C (Polynomial.C (Polynomial.C q0))) = _
  rw [extR_c,flipZ,mRH,Polynomial.map_C,flipY,
    mRH,Polynomial.map_C,negQ_q0,map_neg,map_neg,map_neg]
  rfl

lemma flip_u : flipLS (ze u) = ze u := by
  change extR (R:=Z) (U:=Z) flipZ (C Polynomial.X) = _
  rw [extR_c,flipZ,mRH,Polynomial.map_X]
  rfl

lemma flip_v : flipLS (ze v) = ze v := by
  change extR (R:=Z) (U:=Z) flipZ (C (Polynomial.C Polynomial.X)) = _
  rw [extR_c,flipZ,mRH,Polynomial.map_C,
    flipY,mRH,Polynomial.map_X]
  rfl

end
end KP.Moments

/-! ## Odd terms and the bulk equations -/

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL7 : CommRing (LS Z) := regLS Z
local instance yringL7 : CommRing (LS Y) := regLS Y

variable {R : Type*} [CommRing R]

lemma cancelU {b x y : R} (hb : IsUnit b) (e : b*x=b*y) : x=y :=
  hb.unit.mul_right_inj.mp e

def negG : Ix → E := ![s,-q,u,v]

lemma flip_ev (a : E) : flipLS (ze a) = ze (a.subst negG) := by
  rw [ze,map_ev,subst_ev]
  have h : (fun i => flipLS (zvars i)) = fun i => E.ev4 zvars (negG i) := by
    funext i
    fin_cases i
    · exact flip_s
    · exact flip_q.trans (E.ev_neg zvars q).symm
    · exact flip_u
    · exact flip_v
  rw [h]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma checkOdd (j : ℕ) (hj : j ≤ 4) : E.check ((oddrow j).subst negG * base)
    (oddrow j * base.subst negG) = true := by
  interval_cases j <;> decide +kernel

def od (j : ℕ) := frac (ze (oddrow j)) (zq*ze base)

lemma od_flip (j : ℕ) (hj : j ≤ 4) : flipLS (od j) = -od j := by
  have h : flipLS (ze (oddrow j)) * ze base = ze (oddrow j) * flipLS (ze base) := by
    rw [flip_ev,flip_ev]
    exact E.sound (checkOdd j hj) zvars
  have ho : zq*ze base * od j = ze (oddrow j) := frac_ok (zqU.mul BU) _
  have k := congrArg flipLS ho
  rw [map_mul,map_mul,show flipLS zq = -zq from flip_q] at k
  rw [← k, ← ho] at h
  apply cancelU (((zqU.mul (BU.map flipLS)).mul BU))
  linear_combination -h

lemma od_zero (j : ℕ) (hj : j ≤ 4) : projZ (od j) = 0 := by
  have h := flip_ct (od j)
  rw [od_flip j hj,map_neg] at h
  ext n
  have h' := congrArg (fun x : Q => x.coeff n) h
  change (-(projZ (od j))).coeff n = (projZ (od j)).coeff n at h'
  rw [coeff_neg] at h'
  exact neg_eq_self.mp h'

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL8 : CommRing (LS Z) := regLS Z
local instance yringL8 : CommRing (LS Y) := regLS Y

lemma za (x y : E) : ze (x+y) = ze x + ze y := rfl
lemma zm (x y : E) : ze (x*y) = ze x * ze y := rfl
lemma zs (x y : E) : ze (x-y) = ze x - ze y := E.ev_sub _ _ _
lemma zp (x : E) (n : ℕ) : ze (x^n) = ze x ^ n := rfl
lemma zneg (x : E) : ze (-x) = -ze x := E.ev_neg _ _
lemma z1 : ze 1 = 1 := ev1 _
lemma z0 : ze 0 = 0 := ev0 _
lemma sDer (x : E) : ze (ds x) = sD (ze x) := (s_axis.calcD x).symm
lemma qDer (x : E) : ze (dq x) = qD (ze x) := (q_axis.calcD x).symm
lemma uDer (x : E) : ze (E.pd 2 x) = uD (ze x) := by
  rw [ze,u_axis.calcD,one_mul]
lemma vDer (x : E) : ze (E.pd 3 x) = vD (ze x) := by
  rw [ze,v_axis.calcD,one_mul]
lemma uMark : uD (ze mark) = 0 := by
  rw [← uDer,← z0]
  exact E.sound (show E.check (E.pd 2 mark) 0 = true by decide +kernel) _
lemma vMark : vD (ze mark) = 0 := by
  rw [← vDer,← z0]
  exact E.sound (show E.check (E.pd 3 mark) 0 = true by decide +kernel) _
lemma markZ : ze mark = zq * ze ((q^2-1)*mixed) := by
  rw [mark,zm,zm,mul_assoc,zm]
  rfl

def hh (j : ℕ) := frac (ze (H j)) (ze base)
def input := frac (ze raw) (ze base)
def qp (j : ℕ) := frac (ze (qprim j)) (ze base)
def up (j : ℕ) := frac (ze (ul j)) (ze mark*ze base)
def vp' (j : ℕ) := frac (ze (vr j)) (ze mark*ze base)
def lhs (j : ℕ) := if j=0 then input else ze (line dc) * sD (hh (j-1))
def bulk (j : ℕ) :=
  ze (line (auxC j 0)) * hh 0 + ze (line (auxC j 1)) * hh 1 +
  ze (line (auxC j 2)) * hh 2 + ze (line (auxC j 3)) * hh 3

def scale := ze mark*ze base*ze base

lemma left_ev (j : ℕ) : ze (left j) = scale * lhs j := by
  unfold lhs left scale
  split
  · rw [zm,zm,input]
    linear_combination -ze mark * ze base * frac_ok BU (ze raw)
  · rw [zm,zm,zs,zm,zm,sDer,sDer,s_axis.toDiff.cross _ _ BU,hh]
    ring

lemma sum_ev (j : ℕ) : ze (numsum j) = ze base * bulk j := by
  have e (i : ℕ) : ze (H i) = ze base*hh i := (frac_ok BU _).symm
  rw [numsum,za,za,za,zm,zm,zm,zm,e,e,e,e,bulk]
  ring

variable {R : Type*} [CommRing R]
lemma coreAlg (w b k q x o a p r t rx tx rb tb dp dr dt : R)
    (eq : w=q*k) (ea : q*b*o=a)
    (ep : p=b*b*dp) (er : rx*b-r*rb=w*b*b*dr) (et : tx*b-t*tb=w*b*b*dt)
    (hb : IsUnit b) (hw : IsUnit w) :
    (w*(b*x)+k*a)*b + w*p + (rx+tx-r-t)*b - r*rb - t*tb =
      w*b*b*(x+o+dp+(dr-frac r (w*b))+(dt-frac t (w*b))) := by
  rw [← ea,ep]
  linear_combination er + et + b * frac_ok (hw.mul hb) r +
    b * frac_ok (hw.mul hb) t - o*b^2*eq

lemma right_ev (j : ℕ) :
    ze (right j) = scale * (bulk j + od j + qD (qp j) +
      (uD (up j)-up j) + (vD (vp' j)-vp' j)) := by
  unfold right
  simp only [zs,za,zm,qDer,uDer,vDer,sum_ev]
  rw [← zs (q^2) 1,← zm (q^2-1) mixed]
  exact coreAlg _ _ _ zq _ _ _ _ _ _ _ _ _ _ _ _ _ markZ
    (frac_ok (zqU.mul BU) _) (q_axis.toDiff.cross _ _ BU)
    (u_axis.toDiff.cross_aux _ _ _ BU MU uMark)
    (v_axis.toDiff.cross_aux _ _ _ BU MU vMark) BU MU

lemma bulk_eq (j : ℕ) (hj : j ≤ 4) : lhs j = bulk j + od j + qD (qp j) +
    (uD (up j)-up j) + (vD (vp' j)-vp' j) := by
  apply cancelU ((MU.mul BU).mul BU)
  exact (left_ev j).symm.trans ((E.sound (core_ok j hj) zvars).trans (right_ev j))

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL9 : CommRing (LS Z) := regLS Z
local instance yringL9 : CommRing (LS Y) := regLS Y

lemma ya (x y : E) : ye (x+y) = ye x + ye y := rfl
lemma ym (x y : E) : ye (x*y) = ye x * ye y := rfl
lemma ys (x y : E) : ye (x-y) = ye x - ye y := E.ev_sub _ _ _
lemma yp (x : E) (n : ℕ) : ye (x^n) = ye x ^ n := rfl
lemma yneg (x : E) : ye (-x) = -ye x := E.ev_neg _ _
lemma y1 : ye 1 = 1 := ev1 _
lemma y0 : ye 0 = 0 := ev0 _

def lo := extR (R:=Z) (U:=Y) outer
def hi := extR (R:=Z) (U:=Y) inner

lemma lo_ev (a : E) : lo (ze a) = ye (a.subst loG) := by
  rw [ze,ye,map_ev,subst_ev]
  have h : (fun i => lo (zvars i)) = fun i => E.ev4 yvars (loG i) := by
    funext i
    fin_cases i
    · exact extR_tm _
    · change lo (C (Polynomial.C (Polynomial.C q0))) = C (Polynomial.C q0)
      rw [lo,extR_c]
      exact congrArg C Polynomial.coeff_C_zero
    · change lo (C Polynomial.X) = ye 0
      rw [y0,lo,extR_c,outer,show Polynomial.constantCoeff (Polynomial.X : Z) = 0 from Polynomial.coeff_X_zero,map_zero]
    · change lo (C (Polynomial.C Polynomial.X)) = C Polynomial.X
      rw [lo,extR_c]
      exact congrArg C Polynomial.coeff_C_zero
  rw [h]

lemma hi_ev (a : E) : hi (ze a) = ye (a.subst hiG) := by
  rw [ze,ye,map_ev,subst_ev]
  have h : (fun i => hi (zvars i)) = fun i => E.ev4 yvars (hiG i) := by
    funext i
    fin_cases i
    · exact extR_tm _
    · change hi (C (Polynomial.C (Polynomial.C q0))) = C (Polynomial.C q0)
      rw [hi,extR_c,inner,mRH,Polynomial.map_C]
      exact congrArg (fun x => (C (Polynomial.C x):LS Y)) Polynomial.coeff_C_zero
    · change hi (C Polynomial.X) = C Polynomial.X
      rw [hi,extR_c,inner,mRH,Polynomial.map_X]
    · change hi (C (Polynomial.C Polynomial.X)) = ye 0
      rw [hi,extR_c,inner,mRH,Polynomial.map_C,show Polynomial.constantCoeff (Polynomial.X : Y) = 0 from Polynomial.coeff_X_zero,map_zero,map_zero,y0]
  rw [h]

def ba := (1+q*s)*am*bm
def bb := q^3*(q+s)*ap*bp
lemma lo_base : lo (ze base) = ye ba * ye fc := by
  rw [lo_ev,← ym]
  exact E.sound (show E.check (base.subst loG) (ba*fc) = true by decide +kernel) _
lemma hi_base : hi (ze base) = ye bb * ye fc := by
  rw [hi_ev,← ym]
  exact E.sound (show E.check (base.subst hiG) (bb*fc) = true by decide +kernel) _
lemma cross_b : ye ba * ye bb = ye q ^ 2 * ye qMinus * ye qPlus := by
  rw [← ym,← yp,←ym,←ym]
  exact E.sound (show E.check (ba*bb) (q^2*qMinus*qPlus) = true by decide +kernel) _
lemma lo_mark : lo (ze mark) = ye mark := by rw [lo_ev]; rfl
lemma hi_mark : hi (ze mark) = ye mark := by rw [hi_ev]; rfl
lemma myU : IsUnit (ye mark) := lo_mark ▸ MU.map lo

end
end KP.Moments

/-! ## Boundary projections -/

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL10 : CommRing (LS Z) := regLS Z
local instance yringL10 : CommRing (LS Y) := regLS Y

variable {R : Type*} [CommRing R]
lemma edgeAlg (a b q m x y c h k r t i j U V : R)
    (hab : a*b=q^2*x*y) (hu : m*(a*c)*U=i) (hv : m*(b*c)*V=j)
    (e : -(h*(b*i+a*j)) = q^2*m*(x*y*k+y*r+x*t))
    (hq : IsUnit q) (hm : IsUnit m) (hx : IsUnit x) (hy : IsUnit y) (hd : IsUnit (h*c)) :
    -U + -V = frac k (h*c) + frac r (h*c*x) + frac t (h*c*y) := by
  apply cancelU ((((hq.pow 2).mul hm).mul (hx.mul hy)).mul hd)
  rw [← hu,← hv] at e
  linear_combination e + h*m*c*(U+V)*hab - q^2*m*x*y*frac_ok hd k -
    q^2*m*y*frac_ok (hd.mul hx) r - q^2*m*x*frac_ok (hd.mul hy) t

def kmid (j : ℕ) := frac (ye (kout j)) (ye edgeD)
def km (j : ℕ) := frac (ye (epm j)) (ye edgeD * ye qMinus)
def kp (j : ℕ) := frac (ye (epp j)) (ye edgeD * ye qPlus)

lemma edge_eq (j : ℕ) (hj : j ≤ 4) :
    -lo (up j) + -hi (vp' j) = kmid j + km j + kp j := by
  have hu := congrArg lo (frac_ok (MU.mul BU) (ze (ul j)))
  rw [map_mul,map_mul,lo_mark,lo_base,lo_ev] at hu
  have hv := congrArg hi (frac_ok (MU.mul BU) (ze (vr j)))
  rw [map_mul,map_mul,hi_mark,hi_base,hi_ev] at hv
  have e : -(ye (f1*f0)*(ye bb * ye ((ul j).subst loG) + ye ba * ye ((vr j).subst hiG))) =
      ye q ^ 2 * ye mark * (ye qMinus*ye qPlus*ye (kout j)+ye qPlus*ye (epm j)+ye qMinus*ye (epp j)) := by
    have k : ye (edgeL j) = ye (edgeR j) := E.sound (edges_ok j hj) yvars
    rw [edgeL,yneg] at k
    exact k
  exact edgeAlg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cross_b hu hv e yqU myU qmU qpU ΔU

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL11 : CommRing (LS Z) := regLS Z
local instance yringL11 : CommRing (LS Y) := regLS Y

/- Bounding q-exponents, in either direction, without substituting in
Laurent series. A direction +1 encodes an upper bound, -1 a lower bound. -/
def Bound (d k : ℤ) (a : Y) : Prop :=
  ∀ (i : ℕ) (j : ℤ), k < d*j → (a.coeff i).coeff j = 0

def Band (d k : ℤ) (a : LS Y) : Prop := ∀ n, Bound d k (a.coeff n)
variable {d k l : ℤ} {a b : Y} {x y : LS Y}

lemma Bound.zero (d k : ℤ) : Bound d k 0 := by simp [Bound]
lemma Bound.one (d : ℤ) : Bound d 0 1 := by
  intro i j h
  have hj : j ≠ 0 := by rintro rfl; simp at h
  rw [Polynomial.coeff_one]
  split <;> simp [hj]

lemma Bound.add (ha : Bound d k a) (hb : Bound d k b) : Bound d k (a+b) := by
  intro i j h
  rw [Polynomial.coeff_add,coeff_add,ha _ _ h,hb _ _ h,add_zero]

lemma Bound.sub (ha : Bound d k a) (hb : Bound d k b) : Bound d k (a-b) := by
  intro i j h
  rw [Polynomial.coeff_sub,coeff_sub,ha _ _ h,hb _ _ h,sub_zero]

lemma Bound.mul (ha : Bound d k a) (hb : Bound d l b) : Bound d (k+l) (a*b) := by
  intro i j h
  rw [Polynomial.coeff_mul,coeff_sum]
  apply Finset.sum_eq_zero
  intro uv _
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  rw [← (Finset.mem_antidiagonal.mp hxy).2.2, mul_add] at h
  by_cases z : k < d*xy.1
  · rw [ha _ _ z,zero_mul]
  · rw [hb _ _ (by omega),mul_zero]

lemma Bound.sum {ι : Type*} (s : Finset ι) (f : ι → Y)
    (h : ∀ i ∈ s, Bound d k (f i)) : Bound d k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Bound.unshift {r : ℚ} {e : ℤ} (hr : r ≠ 0)
    (h : Bound d (d*e-1) (Polynomial.C (single e r) * a)) : Bound d (-1) a := by
  intro i j hj
  have z := h i (j+e) (by rw [mul_add]; omega)
  rw [Polynomial.coeff_C_mul,coeff_single_mul,add_sub_cancel_right] at z
  exact (mul_eq_zero.mp z).resolve_left hr

lemma Bound.ct (h : Bound d (-1) a) : KP.ct ℚ (fact Q a) = 0 := by
  change KP.ct ℚ (∑ i ∈ a.support, a.coeff i * (i.factorial:Q)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm,← nsmul_eq_mul,map_nsmul,show KP.ct ℚ (a.coeff i) = 0 from h i 0 (by simp),smul_zero]

lemma Band.zero (d k : ℤ) : Band d k 0 := fun n => by rw [coeff_zero]; exact Bound.zero _ _
lemma Band.one (d : ℤ) : Band d 0 1 := by
  intro n; rw [coeff_one]; split
  · exact Bound.one _
  · exact Bound.zero _ _
lemma Band.ofSingle (h : Bound d k a) (n : ℤ) : Band d k (single n a) := by
  intro i; rw [coeff_single]; split
  · exact h
  · exact Bound.zero _ _
lemma Band.mono (h : Band d k x) (e : k ≤ l) : Band d l x :=
  fun n i j hj => h n i j (e.trans_lt hj)
lemma Band.add (hx : Band d k x) (hy : Band d k y) : Band d k (x+y) :=
  fun n => by rw [coeff_add]; exact (hx n).add (hy n)
lemma Band.mul (hx : Band d k x) (hy : Band d l y) : Band d (k+l) (x*y) := by
  intro n
  rw [coeff_mul]
  exact Bound.sum _ _ (fun i _ => (hx i.1).mul (hy i.2))
lemma Band.pow (hx : Band d k x) (n : ℕ) : Band d (n*k) (x^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact one _
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,pow_succ]; exact ih.mul hx

lemma Band.int (d z : ℤ) : Band d 0 (z:LS Y) := by
  intro n i j h
  have hj : j ≠ 0 := by rintro rfl; simp at h
  rw [← zsmul_one (R:=LS Y) z,coeff_smul,Polynomial.coeff_smul,coeff_smul,
    Band.one d n i j h,smul_zero]

lemma Band.ct (h : Band d (-1) x) : projY x = 0 := by
  ext n
  exact (h n).ct

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL12 : CommRing (LS Z) := regLS Z
local instance yringL12 : CommRing (LS Y) := regLS Y

variable {d e : ℤ} {r : ℚ} {D N F : LS Y}

lemma coeff0_remainder {R : Type*} [CommRing R] (x y : LS R) (n : ℤ)
    (hs : (0,n) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support n) :
    x.coeff 0 * y.coeff n =
    (x*y).coeff n - ∑ ij ∈ (Finset.antidiagonal x.isPWO_support y.isPWO_support n).erase (0,n),
      x.coeff ij.1 * y.coeff ij.2 := by
  rw [coeff_mul,eq_sub_iff_add_eq]
  exact Finset.add_sum_erase _ (fun ij => x.coeff ij.1 * y.coeff ij.2) hs

set_option maxHeartbeats 400000 in
lemma Band.quot (h : Head D (Polynomial.C (single e r))) (hr : r ≠ 0)
    (hd : Band d (d*e) D) (hn : Band d (d*e-1) N) (he : D*F=N) :
    Band d (-1) F := by
  suffices ∀ k : ℕ, ∀ n : ℤ, n < F.order+k → Bound d (-1) (F.coeff n) from
    fun n => this (n+1-F.order).toNat n (by omega)
  intro k
  induction k with
  | zero =>
    intro n h'
    rw [coeff_eq_zero_of_lt_order (by omega)]
    exact Bound.zero _ _
  | succ k ih =>
    intro n h'
    by_cases z : F.coeff n = 0
    · rw [z]; exact Bound.zero _ _
    apply Bound.unshift (e:=e) hr
    let s := Finset.antidiagonal D.isPWO_support F.isPWO_support n
    have hs : (0,n) ∈ s := by
      refine Finset.mem_antidiagonal.mpr ⟨?_, z,zero_add _⟩
      change D.coeff 0 ≠ 0
      rw [h.c]
      intro hf
      have e' := congrArg (fun p : Y => (p.coeff 0).coeff e) hf
      change ((Polynomial.C _ : Y).coeff 0).coeff e = ((0:Y).coeff 0).coeff e at e'
      rw [Polynomial.coeff_C_zero,coeff_single_same,Polynomial.coeff_zero,coeff_zero] at e'
      exact hr e'
    have hz : D.coeff 0 * F.coeff n =
        N.coeff n - ∑ ij ∈ s.erase (0,n), D.coeff ij.1 * F.coeff ij.2 := by
      rw [← he]
      exact coeff0_remainder D F n hs
    rw [← h.c,hz]
    apply (hn n).sub
    apply Bound.sum
    rintro ⟨i,j⟩ hij
    obtain ⟨hne, hh⟩ := Finset.mem_erase.mp hij
    have h1 := Finset.mem_antidiagonal.mp hh
    have hz' : i+j = n := h1.2.2
    have hh' : D.coeff i ≠ 0 := h1.1
    have hi : i ≠ 0 := fun h0 => hne (Prod.ext h0 (show j=n by omega))
    have hi' : 0 ≤ i := le_of_not_gt fun hi'' => hh' (h.van i hi'')
    exact (hd i).mul (ih j (by omega))

def qCap (d : ℤ) : E → ℤ
  | .scalar _ => 0
  | .x i => if i = 1 then d else 0
  | .plus a b => max (qCap d a) (qCap d b)
  | .prod a b => qCap d a + qCap d b
  | .power a k => k * qCap d a

lemma yBand (d : ℤ) (a : E) : Band d (qCap d a) (ye a) := by
  induction a with
  | scalar z => exact Band.int _ _
  | x i =>
    fin_cases i
    · exact Band.ofSingle (Bound.one d) _
    · change Band d d (single (0:ℤ) (Polynomial.C q0))
      apply Band.ofSingle
      intro i j hj
      have h : j ≠ 1 := by rintro rfl; simp at hj
      rw [Polynomial.coeff_C]
      split
      · exact coeff_single_of_ne h
      · exact coeff_zero
    · exact Band.zero d _
    · change Band d 0 (single (0:ℤ) (Polynomial.X : Y))
      apply Band.ofSingle
      intro i j hj
      have h : j ≠ 0 := by rintro rfl; simp at hj
      rw [Polynomial.coeff_X]
      split <;> simp [h]
  | plus a b ha hb =>
    exact (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))
  | prod a b ha hb => exact ha.mul hb
  | power a n ha => exact ha.pow n

lemma yLineBand (d : ℤ) (c : List ℤ) : Band d 0 (ye (line c)) := by
  have h : qCap d (line c) = 0 := by
    induction c with
    | nil => rfl
    | cons z c ih =>
      change max (0:ℤ) (0 + qCap d (line c)) = 0
      rw [ih]; decide
  rw [← h]
  exact yBand _ _

lemma yTabBand (d k : ℤ) (c : List (ℕ × ℕ × ℕ × List ℤ))
    (h : ∀ i ∈ c, (i.1:ℤ)*d ≤ k) : Band d k (ye (tab c)) := by
  induction c with
  | nil => rw [show tab [] = 0 from rfl,y0]; exact Band.zero _ _
  | cons row c ih =>
    obtain ⟨a,b,l,z⟩ := row
    have h' : (a:ℤ)*d ≤ k := h _ (List.mem_cons_self ..)
    have hq : Band d d (ye q) := yBand d q
    have hu : Band d 0 (ye u) := yBand d u
    have hv : Band d 0 (ye v) := yBand d v
    have ht := (((hq.pow a).mul (hu.pow b)).mul (hv.pow l)).mul (yLineBand d z)
    simp only [mul_zero,add_zero] at ht
    exact (ht.mono h').add (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL13 : CommRing (LS Z) := regLS Z
local instance yringL13 : CommRing (LS Y) := regLS Y

lemma headMinus : Head (ye edgeD * ye qMinus) (Polynomial.C (single (6:ℤ) (-1:ℚ))) := by
  have p : (single (6:ℤ) (-1:ℚ) : Q) = -q0 ^ 6 := by
    rw [q0,tm,single_pow,one_pow]
    exact single_neg 6 1
  rw [p,map_neg,map_pow]
  convert headEval hyvars (edgeD*qMinus) using 1
  · rfl
  simp only [edgeD,qMinus,f1,f0,fc,am,bm,E.ev_sub,E.ev_mul,E.ev_pow,E.ev_add,ev1]
  change -(Polynomial.C q0)^6 = (1+0+(0^2-0)*Polynomial.X)*(0^2*Polynomial.X-1)*
    (0^4*Polynomial.X+0^2*Polynomial.X-0^2+1)*
    (Polynomial.C q0*(Polynomial.C q0+0)*(Polynomial.C q0^2+(1-Polynomial.X)*0*Polynomial.C q0+0^2*Polynomial.X)*
      (Polynomial.C q0^2-0^2*Polynomial.X))
  ring

lemma headPlus : Head (ye edgeD * ye qPlus) (Polynomial.C (single (0:ℤ) (-1:ℚ))) := by
  rw [show (single (0:ℤ) (-1:ℚ) : Q) = -1 by rw [single_neg]; rfl,map_neg,map_one]
  convert headEval hyvars (edgeD*qPlus) using 1
  · rfl
  simp only [edgeD,qPlus,f1,f0,fc,ap,bp,E.ev_sub,E.ev_mul,E.ev_pow,E.ev_add,ev1]
  change -(1:Y) = (1+0+(0^2-0)*Polynomial.X)*(0^2*Polynomial.X-1)*
    (0^4*Polynomial.X+0^2*Polynomial.X-0^2+1)*
    ((1+0*Polynomial.C q0)*(1+(1-Polynomial.X)*0*Polynomial.C q0+0^2*Polynomial.X*Polynomial.C q0^2)*
      (1-0^2*Polynomial.X*Polynomial.C q0^2))
  ring

lemma tails (j : ℕ) (hj : j ≤ 4) : projY (km j) = 0 ∧ projY (kp j) = 0 := by
  have hx : ∀ w ∈ edgeParts j, w.1 < 6 := by
    simpa [qBound,List.all_eq_true] using qBound_ok j hj
  constructor
  · apply Band.ct (d:=1)
    apply Band.quot headMinus (by norm_num) _ _ (frac_ok (ΔU.mul qmU) (ye (epm j)))
    · exact yBand 1 (edgeD*qMinus)
    · apply yTabBand
      intro i hi
      have := hx i hi
      omega
  · apply Band.ct (d:=-1)
    apply Band.quot headPlus (by norm_num) _ _ (frac_ok (ΔU.mul qpU) (ye (epp j)))
    · exact yBand (-1) (edgeD*qPlus)
    · apply yTabBand
      intro i hi
      obtain ⟨⟨a,b,l,z⟩,he,rfl⟩ := List.mem_map.mp hi
      have ha : a < 6 := hx _ he
      change ((6-a:ℕ):ℤ)*(-1) ≤ -1*0-1
      omega

end
end KP.Moments

/-! ## Closing the differential system -/

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL14 : CommRing (LS Z) := regLS Z
local instance yringL14 : CommRing (LS Y) := regLS Y

def nW : ℕ → E
  | 4 => s*(s-1)
  | 5 => s^2
  | 6 => s^2*(1+s^2)
  | _ => 0
def dW : ℕ → E
  | 4 => f1
  | 5 => f0
  | 6 => fc
  | _ => 1

def w (i : ℕ) := frac (ye (nW i)) (ye (dW i))
def pw (i : ℕ) := projY (w i)

lemma kmid_ev (j : ℕ) :
    kmid j = ye (line (auxC j 4))*w 4 + ye (line (auxC j 5))*w 5 +
      ye (line (auxC j 6))*w 6 + ye (line (auxC j 7))*1 := by
  have w1 : ye f1 * w 4 = ye s*(ye s-1) := by
    rw [← y1,←ys,← ym]; exact frac_ok f1U _
  have w0 : ye f0 * w 5 = ye s ^ 2 := frac_ok f0U _
  have wc : ye fc * w 6 = ye s ^ 2*(1+ye s ^ 2) := by
    rw [← y1]; exact frac_ok fcU _
  apply cancelU ΔU
  rw [kmid,frac_ok ΔU,kout]
  simp only [ya,ym,yp,ys,y1]
  rw [edgeD,ym,ym]
  linear_combination -ye (line (auxC j 4)) * ye f0 * ye fc * w1 -
    ye (line (auxC j 5)) * ye f1 * ye fc * w0 -
    ye (line (auxC j 6)) * ye f1 * ye f0 * wc

lemma projY_one : projY 1 = 1 := by
  ext n
  change ct ℚ (fact Q ((1:LS Y).coeff n)) = _
  rw [coeff_one,coeff_one]
  split
  · rw [← map_one (Polynomial.C : Q →+* Y), fact_C]
    exact coeff_single_same 0 (1:ℚ)
  · rw [map_zero,map_zero]

lemma ylin (c : List ℤ) (z : LS Y) : projY (ye (line c)*z) = pe q0 c * projY z := by
  rw [yline]
  exact ymul _ _

lemma zlin (c : List ℤ) (z : LS Z) : projZ (ze (line c)*z) = pe q0 c * projZ z := by
  rw [zline]
  exact zmul _ _

def syD := θ Y
def tD := liftL (U:=Y) (V:=Y) (dp Q)
def at0 := extR (R:=Y) (U:=Q) Polynomial.constantCoeff
def short : Ix → E := ![s,q,0,0]
def shortVars : Ix → LS Q := ![tm Q,C q0,0,0]

lemma sy_axis : KP.Axis yvars 0 (tm Y) syD := by
  refine ⟨⟨(θ_isEuler Y).mul⟩,?_⟩
  intro i
  fin_cases i
  · exact (θ_isEuler Y).X
  · exact θ_c _
  · exact map_zero _
  · exact θ_c _
lemma t_axis : KP.Axis yvars 3 1 tD := by
  refine ⟨liftL_diff (dp_diff Q),?_⟩
  intro i
  fin_cases i
  · exact liftL_const (dp_diff Q)
  · change tD (C (Polynomial.C q0)) = 0
    rw [tD,liftL_c]
    change C (Polynomial.derivative (Polynomial.C q0)) = (0:LS Y)
    rw [Polynomial.derivative_C,map_zero]
  · exact map_zero _
  · change tD (C Polynomial.X) = 1
    rw [tD,liftL_c]
    change C (Polynomial.derivative Polynomial.X) = (1:LS Y)
    rw [Polynomial.derivative_X,map_one]
lemma syDer (x : E) : ye (ds x) = syD (ye x) := (sy_axis.calcD x).symm
lemma tDer (x : E) : ye (E.pd 3 x) = tD (ye x) := by rw [ye,t_axis.calcD,one_mul]

lemma yEuler (y : LS Y) : projY (syD y) = θ ℚ (projY y) := by
  unfold projY ymom syD
  rw [AddMonoidHom.comp_apply,liftL_θ,liftL_θ]
  rfl

lemma eval_at0 (a : E) : at0 (ye a) = E.ev4 shortVars (a.subst short) := by
  rw [ye,map_ev,subst_ev]
  have h : (fun i => at0 (yvars i)) = fun i => E.ev4 shortVars (short i) := by
    funext i
    fin_cases i
    · exact extR_tm _
    · change at0 (C (Polynomial.C q0)) = C q0
      rw [at0,extR_c]
      exact congrArg C Polynomial.coeff_C_zero
    · exact (map_zero at0).trans (ev0 shortVars).symm
    · change at0 (C Polynomial.X) = E.ev4 shortVars 0
      rw [at0,extR_c,show Polynomial.constantCoeff (Polynomial.X : Y) = 0 from Polynomial.coeff_X_zero,map_zero,ev0]
  rw [h]

lemma yIBP (p : LS Y) (hp : at0 p = 0) : projY (tD p) = projY p := by
  rw [← sub_eq_zero,← map_sub]
  ext n
  have hh := congrArg (fun z : LS Q => z.coeff n) hp
  change Polynomial.constantCoeff (p.coeff n) = 0 at hh
  change ct ℚ (fact Q (Polynomial.derivative (p.coeff n)-p.coeff n)) = 0
  rw [fact_ibp,hh,neg_zero,map_zero]

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL15 : CommRing (LS Z) := regLS Z
local instance yringL15 : CommRing (LS Y) := regLS Y

def numer (i : ℕ) := line (nc i i)*nW i + line (nc i 7)*dW i
def wcL (i : ℕ) := line dc * (ds (nW i)*dW i - nW i*ds (dW i))
def wcR (i : ℕ) := E.pd 3 (numer i)*dW i - numer i*E.pd 3 (dW i)
def wPrim (i : ℕ) := frac (ye (numer i)) (ye (dW i))

lemma dWU (i : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) : IsUnit (ye (dW i)) := by
  interval_cases i
  · exact f1U
  · exact f0U
  · exact fcU

lemma wc_cert (i : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) : E.check (wcL i) (wcR i) = true := by
  interval_cases i <;> decide +kernel
lemma w0_cert (i : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) :
    E.check ((numer i).subst short) 0 = true := by
  interval_cases i <;> decide +kernel

lemma wPrim0 (i : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) : at0 (wPrim i) = 0 := by
  rw [wPrim,map_frac _ _ _ (dWU i ha hb),eval_at0,
    E.sound (w0_cert i ha hb),ev0,frac,mul_zero]

lemma wPrim_ev (i : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) :
    wPrim i = ye (line (nc i i))*w i + ye (line (nc i 7))*1 := by
  have h := dWU i ha hb
  apply cancelU h
  rw [wPrim,frac_ok h,numer,ya,ym,ym,w]
  linear_combination -ye (line (nc i i)) * frac_ok h (ye (nW i))

lemma wpe (i : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) :
    ye (line dc) * syD (w i) = tD (wPrim i) := by
  have h := dWU i ha hb
  have e : ye (wcL i) = ye (wcR i) := E.sound (wc_cert i ha hb) yvars
  simp only [wcL,wcR,ym,ys,syDer,tDer] at e
  rw [sy_axis.toDiff.cross _ _ h,t_axis.toDiff.cross _ _ h] at e
  apply cancelU (h.mul h)
  rw [mul_left_comm]
  exact e

lemma wdiff (i : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) :
    pe q0 (nc i i)*pw i + pe q0 (nc i 7)*1 = pe q0 dc * θ ℚ (pw i) := by
  have e := congrArg projY (wpe i ha hb)
  rw [ylin,yEuler,yIBP _ (wPrim0 i ha hb),wPrim_ev i ha hb,map_add,ylin,ylin,projY_one] at e
  exact e.symm

end
end KP.Moments

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringL16 : CommRing (LS Z) := regLS Z
local instance yringL16 : CommRing (LS Y) := regLS Y

def states : Fin 8 → Q :=
  ![projZ (hh 0), projZ (hh 1), projZ (hh 2), projZ (hh 3), pw 4, pw 5, pw 6, 1]
lemma sum8 (g : Fin 8 → Q) : ∑ i, g i =
    g 0 + g 1 + g 2 + g 3 + (g 4 + g 5 + g 6 + g 7) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  abel

lemma projEdge (j : ℕ) (hj : j ≤ 4) :
    projZ (uD (up j)-up j) + projZ (vD (vp' j)-vp' j) =
      pe q0 (auxC j 4)*pw 4 + pe q0 (auxC j 5)*pw 5 +
      pe q0 (auxC j 6)*pw 6 + pe q0 (auxC j 7)*1 := by
  have a : projZ (uD (up j)-up j) = -projY (lo (up j)) := project_u _
  have b : projZ (vD (vp' j)-vp' j) = -projY (hi (vp' j)) := project_v _
  rw [a,b,← map_neg projY,← map_neg projY,← map_add,edge_eq j hj,map_add,map_add,(tails j hj).1,
    (tails j hj).2,add_zero,add_zero,kmid_ev]
  simp only [map_add,ylin,projY_one,pw]

lemma projBulk (j : ℕ) (hj : j ≤ 4) :
    ∑ i : Fin 8, pe q0 (auxC j i.val) * states i = projZ (lhs j) := by
  rw [sum8,bulk_eq j hj,map_add,map_add,map_add,map_add,od_zero j hj,
    show projZ (qD (qp j)) = 0 from qEuler _,add_zero,add_zero,add_assoc (projZ _),projEdge j hj,bulk]
  simp only [map_add,zlin]
  rfl

lemma dc0_ne : pe q0 dc0 ≠ 0 := by
  intro h
  have h' := congrArg (fun x : Q => (x*1).coeff 3) h
  change (pe (tm ℚ) dc0 * 1).coeff 3 = ((0:Q)*1).coeff 3 at h'
  simp only [dc0,pe_coeff,pe_nil,zero_mul,coeff_zero,coeff_one] at h'
  norm_num at h'

lemma dc_ne : pe q0 dc ≠ 0 := by
  intro h
  have h' := congrArg (fun x : Q => (x*1).coeff 2) h
  change (pe (tm ℚ) dc * 1).coeff 2 = ((0:Q)*1).coeff 2 at h'
  simp only [dc,pe_coeff,pe_nil,zero_mul,coeff_zero,coeff_one] at h'
  norm_num at h'

lemma early (j : Fin 8) (hj : j.val < 4) :
    ∑ i : Fin 8, pe q0 (nc j.val i.val) * states i = pe q0 dc * θ ℚ (states j) := by
  have h := projBulk (j.val+1) (by omega)
  have e : states j = projZ (hh j.val) := by
    have hh' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hh' with rfl|rfl|rfl|rfl <;> rfl
  simp only [auxC,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,lhs,zlin,sD,sEuler] at h
  rw [e]
  exact h

lemma allStates (A : Q) (ha : projZ input = pe q0 dc0 * A) :
    States q0 (θ ℚ) A states := by
  refine ⟨θ_isEuler ℚ, ?_, ?_, rfl, dc0_ne, dc_ne⟩
  · exact (projBulk 0 (by decide)).trans ha
  intro j
  by_cases h : j.val < 4
  · exact early j h
  rw [sum8]
  have hh' : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hh' with rfl|rfl|rfl|rfl
  · have e := wdiff 4 (by decide) (by decide)
    simpa [states,pe_nil,nc] using e
  · have e := wdiff 5 (by decide) (by decide)
    simpa [states,pe_nil,nc] using e
  · have e := wdiff 6 (by decide) (by decide)
    simpa [states,pe_nil,nc] using e
  · simp [states,pe_nil,nc,(θ_isEuler ℚ).one]

end
end KP.Moments

/-! ## Permutation counting and path contraction -/

namespace KP.Paths
open OMA.S_oeis_a110128

/- Credit: the path reduction through a_eq_path_sum and the local
extension calculations below are adapted from @ToshikiShimizu's merged
oeis-a110128.R1.H3. No other unmerged step or reduction is required.
We use the resulting finite sums at arbitrary length, not a startup table. -/
/-! ### Part 1: 1D adjacent-edge contraction on `Equiv.Perm (Fin M)` -/

def insertAt {m : ℕ} (j : Fin (m + 1)) (y : Fin m) : Fin (m + 1) :=
  if y.val < j.val then ⟨y.val, by omega⟩ else ⟨y.val + 1, by omega⟩

def removeAt {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) : Fin m :=
  if h : x.val < j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

lemma insertAt_ne {m : ℕ} (j : Fin (m + 1)) (y : Fin m) : insertAt j y ≠ j := by
  unfold insertAt
  split_ifs <;> simp [Fin.ext_iff] <;> omega

lemma removeAt_insertAt {m : ℕ} (j : Fin (m + 1)) (y : Fin m) :
    removeAt j (insertAt j y) (insertAt_ne j y) = y := by
  by_cases hy : y.val < j.val
  · simp [insertAt, removeAt, hy, Fin.ext_iff]
  · simp [insertAt, removeAt, hy, show ¬ y.val + 1 < j.val by omega, Fin.ext_iff]

lemma insertAt_removeAt {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) :
    insertAt j (removeAt j x hx) = x := by
  unfold insertAt removeAt
  have hne : x.val ≠ j.val := fun h => hx (Fin.ext h)
  split_ifs <;> simp [Fin.ext_iff] at * <;> omega

def insertPerm {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x = i then j else insertAt j (g (removeAt i x hx))
  invFun y := if hy : y = j then i else insertAt i (g.symm (removeAt j y hy))
  left_inv x := by
    by_cases hx : x = i
    · subst hx; simp
    · simp only [hx, ↓reduceDIte, insertAt_ne, removeAt_insertAt, Equiv.symm_apply_apply,
        insertAt_removeAt]
  right_inv y := by
    by_cases hy : y = j
    · subst hy; simp
    · simp only [hy, ↓reduceDIte, insertAt_ne, removeAt_insertAt, Equiv.apply_symm_apply,
        insertAt_removeAt]

lemma insertPerm_apply_self {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    insertPerm i j g i = j := by
  simp [insertPerm]

lemma insertPerm_apply_ne {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m))
    {x : Fin (m + 1)} (hx : x ≠ i) :
    insertPerm i j g x = insertAt j (g (removeAt i x hx)) := by
  simp [insertPerm, hx]

def deletePerm {m : ℕ} (i : Fin (m + 1)) (f : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin m) where
  toFun x := removeAt (f i) (f (insertAt i x)) (fun h => insertAt_ne i x (f.injective h))
  invFun y := removeAt i (f.symm (insertAt (f i) y))
    (fun h => insertAt_ne (f i) y (by have := congrArg f h; rw [Equiv.apply_symm_apply] at this; exact this))
  left_inv x := by
    simp only [insertAt_removeAt, Equiv.symm_apply_apply, removeAt_insertAt]
  right_inv y := by
    simp only [insertAt_removeAt, Equiv.apply_symm_apply, removeAt_insertAt]

lemma deletePerm_insertPerm {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    deletePerm i (insertPerm i j g) = g := by
  ext x
  simp only [deletePerm, Equiv.coe_fn_mk, insertPerm_apply_self,
    insertPerm_apply_ne i j g (insertAt_ne i x), removeAt_insertAt]

lemma insertPerm_deletePerm {m : ℕ} (i : Fin (m + 1)) (f : Equiv.Perm (Fin (m + 1))) :
    insertPerm i (f i) (deletePerm i f) = f := by
  apply Equiv.ext; intro x
  by_cases hx : x = i
  · subst hx; simp [insertPerm_apply_self]
  · rw [insertPerm_apply_ne i (f i) (deletePerm i f) hx]
    dsimp [deletePerm]
    rw [insertAt_removeAt, insertAt_removeAt]

def Valid1D (M : ℕ) (E : Finset ℕ) (f : Equiv.Perm (Fin M)) : Prop :=
  ∀ e ∈ E, ∀ h : e + 1 < M, Nat.dist (f ⟨e, by omega⟩).val (f ⟨e + 1, h⟩).val = 1

instance (M : ℕ) (E : Finset ℕ) (f : Equiv.Perm (Fin M)) : Decidable (Valid1D M E f) :=
  inferInstanceAs (Decidable (∀ e ∈ E, ∀ h : e + 1 < M,
    Nat.dist (f ⟨e, by omega⟩).val (f ⟨e + 1, h⟩).val = 1))

def runs (E : Finset ℕ) : ℕ :=
  (E.filter (fun e => e = 0 ∨ e - 1 ∉ E)).card

lemma nat_dist_eq_one_iff (a b : ℕ) : Nat.dist a b = 1 ↔ (a + 1 = b ∨ b + 1 = a) := by
  unfold Nat.dist
  omega

lemma removeAt_dist_one {m : ℕ} (j x y : Fin (m + 1)) (hx : x ≠ j) (hy : y ≠ j)
    (hd : Nat.dist x.val y.val = 1) :
    Nat.dist (removeAt j x hx).val (removeAt j y hy).val = 1 := by
  unfold removeAt
  have hnx : x.val ≠ j.val := fun h => hx (Fin.ext h)
  have hny : y.val ≠ j.val := fun h => hy (Fin.ext h)
  rw [nat_dist_eq_one_iff] at hd ⊢
  split_ifs <;> simp <;> omega

lemma insertAt_dist_one_of_ne {m : ℕ} (j : Fin (m + 1)) (x y : Fin m)
    (hd : Nat.dist x.val y.val = 1)
    (hnsplit : ¬ ((x.val + 1 = j.val ∧ y.val = j.val) ∨ (y.val + 1 = j.val ∧ x.val = j.val))) :
    Nat.dist (insertAt j x).val (insertAt j y).val = 1 := by
  unfold insertAt
  rw [nat_dist_eq_one_iff] at hd ⊢
  split_ifs <;> simp <;> omega

lemma runs_erase_max {E : Finset ℕ} (hne : E.Nonempty) :
    let e := E.max' hne
    runs E = runs (E.erase e) + if (e = 0 ∨ e - 1 ∉ E) then 1 else 0 := by
  intro e
  have he : e ∈ E := Finset.max'_mem E hne
  have hmax : ∀ x ∈ E, x ≤ e := fun x hx => Finset.le_max' E x hx
  have hfilt : (E.erase e).filter (fun x => x = 0 ∨ x - 1 ∉ E.erase e) =
      (E.filter (fun x => x = 0 ∨ x - 1 ∉ E)).erase e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne_x, hxE⟩, hcond⟩
      refine ⟨hne_x, hxE, ?_⟩
      rcases hcond with rfl | hnot
      · left; rfl
      · right; intro hmem
        apply hnot
        have hne1 : x - 1 ≠ e := by have := hmax x hxE; omega
        exact ⟨hne1, hmem⟩
    · rintro ⟨hne_x, hxE, hcond⟩
      refine ⟨⟨hne_x, hxE⟩, ?_⟩
      rcases hcond with rfl | hnot
      · left; rfl
      · right; rintro ⟨_, hmem⟩
        exact hnot hmem
  unfold runs
  rw [hfilt]
  split_ifs with hcond
  · have hmem : e ∈ E.filter (fun x => x = 0 ∨ x - 1 ∉ E) := Finset.mem_filter.mpr ⟨he, hcond⟩
    have := Finset.card_erase_add_one hmem
    omega
  · have hnot : e ∉ E.filter (fun x => x = 0 ∨ x - 1 ∉ E) := by
      simp only [Finset.mem_filter, he, true_and]; exact hcond
    rw [Finset.erase_eq_of_notMem hnot, add_zero]

lemma card_valid1D :
    ∀ (k M : ℕ) (E : Finset ℕ), E.card = k → (∀ e ∈ E, e + 1 < M) →
    (Finset.univ.filter (Valid1D M E)).card = 2 ^ runs E * (M - E.card).factorial
  | 0, M, E, hcard, _ => by
    have hE : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE
    have hf : Finset.univ.filter (Valid1D M ∅) = (Finset.univ : Finset (Equiv.Perm (Fin M))) := by
      ext f; simp [Valid1D]
    rw [hf, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [runs]
  | k + 1, M, E, hcard, hbound => by
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    set e := E.max' hne with he_def
    have heE : e ∈ E := Finset.max'_mem E hne
    have hmax : ∀ x ∈ E, x ≤ e := fun x hx => Finset.le_max' E x hx
    have hltM : e + 1 < M := hbound e heE
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    let E' := E.erase e
    have hE'card : E'.card = k := by
      have := Finset.card_erase_of_mem heE
      dsimp only [E']
      omega
    have hE'bound : ∀ x ∈ E', x + 1 < m := by
      intro x hx
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hne_x : x ≠ e := (Finset.mem_erase.mp hx).1
      have := hmax x hxE
      omega
    have ih := card_valid1D k m E' hE'card hE'bound
    let i : Fin (m + 1) := ⟨e + 1, hltM⟩
    have hdelete_valid : ∀ f : Equiv.Perm (Fin (m + 1)),
        Valid1D (m + 1) E f → Valid1D m E' (deletePerm i f) := by
      intro f hf x hx hxm
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hne_x : x ≠ e := (Finset.mem_erase.mp hx).1
      have hle_e : x ≤ e := hmax x hxE
      have h1 : insertAt i ⟨x, by omega⟩ = ⟨x, by omega⟩ := by
        unfold insertAt; simp [i, show x < e + 1 by omega]
      have h2 : insertAt i ⟨x + 1, hxm⟩ = ⟨x + 1, by omega⟩ := by
        unfold insertAt; simp [i, show x + 1 < e + 1 by omega]
      have hd := hf x hxE (by omega)
      simp only [deletePerm, Equiv.coe_fn_mk, h1, h2]
      exact removeAt_dist_one (f i) (f ⟨x, by omega⟩) (f ⟨x + 1, by omega⟩) _ _ hd
    have hruns := runs_erase_max hne
    dsimp only at hruns
    rw [← he_def] at hruns
    by_cases hiso : e = 0 ∨ e - 1 ∉ E
    · -- Case A: e is an isolated edge -> 2-to-1 bijection with Bool × Valid1D m E'
      rw [if_pos hiso] at hruns
      let S_hi := Finset.univ.filter (Valid1D (m + 1) E)
      let S_lo := (Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter (Valid1D m E'))
      have hbij : S_hi.card = S_lo.card := by
        apply Finset.card_bij
          (fun f hf => (decide ((f ⟨e, by omega⟩).val < (f i).val), deletePerm i f))
        · intro f hf
          simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product] at hf ⊢
          exact hdelete_valid f hf
        · intro f1 hf1 f2 hf2 heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hb, hdel⟩ := heq
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
          have hd1 : Nat.dist (f1 ⟨e, by omega⟩).val (f1 i).val = 1 := hf1 e heE hltM
          have hd2 : Nat.dist (f2 ⟨e, by omega⟩).val (f2 i).val = 1 := hf2 e heE hltM
          have hfe1 : insertAt i ⟨e, by omega⟩ = ⟨e, by omega⟩ := by
            unfold insertAt; simp [i]
          have hfi_eq : f1 i = f2 i := by
            have hge : deletePerm i f1 ⟨e, by omega⟩ = deletePerm i f2 ⟨e, by omega⟩ :=
              congrArg (fun g => g ⟨e, by omega⟩) hdel
            simp only [deletePerm, Equiv.coe_fn_mk, hfe1, removeAt] at hge
            rw [nat_dist_eq_one_iff] at hd1 hd2
            ext
            by_cases h1 : (f1 ⟨e, by omega⟩).val < (f1 i).val
            · have h2 : (f2 ⟨e, by omega⟩).val < (f2 i).val := by
                have := of_decide_eq_true (hb ▸ decide_eq_true h1); exact this
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hge
              omega
            · have h2 : ¬ (f2 ⟨e, by omega⟩).val < (f2 i).val := by
                intro h2
                have := of_decide_eq_true (hb.symm ▸ decide_eq_true h2)
                exact h1 this
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hge
              omega
          rw [← insertPerm_deletePerm i f1, ← insertPerm_deletePerm i f2, hfi_eq, hdel]
        · rintro ⟨b, g⟩ hbg
          simp only [S_lo, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hbg
          let ge := g ⟨e, by omega⟩
          let j : Fin (m + 1) := if b then ⟨ge.val + 1, by omega⟩ else ⟨ge.val, by omega⟩
          let f := insertPerm i j g
          refine ⟨f, ?_, ?_⟩
          · simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
            intro x hx hxlt
            by_cases hxe : x = e
            · subst hxe
              have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
              have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
                unfold removeAt; simp [i]
              change Nat.dist (f ⟨e, by omega⟩).val (f i).val = 1
              rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
              unfold insertAt
              cases b <;> simp [j, ge, nat_dist_eq_one_iff]
            · have hxE' : x ∈ E' := Finset.mem_erase.mpr ⟨hxe, hx⟩
              have hlt_e : x + 1 < e := by
                have hle := hmax x hx
                rcases hiso with he0 | hnot
                · omega
                · have hne1 : x ≠ e - 1 := fun h => hnot (h ▸ hx)
                  omega
              have hne1 : (⟨x, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
              have hne2 : (⟨x + 1, hxlt⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
              have hr1 : removeAt i ⟨x, by omega⟩ hne1 = ⟨x, by omega⟩ := by
                unfold removeAt; simp [i, show x < e + 1 by omega]
              have hr2 : removeAt i ⟨x + 1, hxlt⟩ hne2 = ⟨x + 1, by omega⟩ := by
                unfold removeAt; simp [i, show x + 1 < e + 1 by omega]
              rw [insertPerm_apply_ne i j g hne1, insertPerm_apply_ne i j g hne2, hr1, hr2]
              have hgx : g ⟨x, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have hgx1 : g ⟨x + 1, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              apply insertAt_dist_one_of_ne j _ _ (hbg x hxE' (by omega))
              have h1 : (g ⟨x, by omega⟩).val ≠ ge.val := fun h => hgx (Fin.ext h)
              have h2 : (g ⟨x + 1, by omega⟩).val ≠ ge.val := fun h => hgx1 (Fin.ext h)
              cases b <;> simp [j] <;> omega
          · ext1
            · have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
              have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
                unfold removeAt; simp [i]
              dsimp only
              rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
              unfold insertAt
              cases b <;> simp [j, ge]
            · exact deletePerm_insertPerm i j g
      change S_hi.card = _
      rw [hbij]
      simp only [S_lo, Finset.card_product, Finset.card_univ, Fintype.card_bool, ih]
      rw [hruns, pow_succ', show m + 1 - E.card = m - E'.card by omega]
      ring
    · -- Case B: 0 < e ∧ e - 1 ∈ E -> 1-to-1 bijection with Valid1D m E'
      rw [if_neg hiso, add_zero] at hruns
      push Not at hiso
      obtain ⟨he0, hem1E⟩ := hiso
      have hem1E' : e - 1 ∈ E' := Finset.mem_erase.mpr ⟨by omega, hem1E⟩
      let S_hi := Finset.univ.filter (Valid1D (m + 1) E)
      let S_lo := Finset.univ.filter (Valid1D m E')
      have hbij : S_hi.card = S_lo.card := by
        apply Finset.card_bij (fun f _ => deletePerm i f)
        · intro f hf
          simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact hdelete_valid f hf
        · intro f1 hf1 f2 hf2 hdel
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
          have hfe_ins : insertAt i ⟨e, by omega⟩ = ⟨e, by omega⟩ := by unfold insertAt; simp [i]
          have hfem1_ins : insertAt i ⟨e - 1, by omega⟩ = ⟨e - 1, by omega⟩ := by
            unfold insertAt; simp [i, show e - 1 < e + 1 by omega]
          have hd_e1 : Nat.dist (f1 ⟨e, by omega⟩).val (f1 i).val = 1 := hf1 e heE hltM
          have hd_e2 : Nat.dist (f2 ⟨e, by omega⟩).val (f2 i).val = 1 := hf2 e heE hltM
          have hd_m1 := hf1 (e - 1) hem1E (by omega)
          have hd_m2 := hf2 (e - 1) hem1E (by omega)
          have hne_1 : f1 ⟨e - 1, by omega⟩ ≠ f1 i := fun h => by
            have := congrArg Fin.val (f1.injective h); simp [i] at this
          have hne_2 : f2 ⟨e - 1, by omega⟩ ≠ f2 i := fun h => by
            have := congrArg Fin.val (f2.injective h); simp [i] at this
          have hge : deletePerm i f1 ⟨e, by omega⟩ = deletePerm i f2 ⟨e, by omega⟩ :=
            congrArg (fun g => g ⟨e, by omega⟩) hdel
          have hgm : deletePerm i f1 ⟨e - 1, by omega⟩ = deletePerm i f2 ⟨e - 1, by omega⟩ :=
            congrArg (fun g => g ⟨e - 1, by omega⟩) hdel
          simp only [deletePerm, Equiv.coe_fn_mk, hfe_ins, hfem1_ins, removeAt] at hge hgm
          rw [nat_dist_eq_one_iff] at hd_e1 hd_e2 hd_m1 hd_m2
          have hfi_eq : f1 i = f2 i := by
            have hne1v : (f1 ⟨e - 1, by omega⟩).val ≠ (f1 i).val := fun h => hne_1 (Fin.ext h)
            have hne2v : (f2 ⟨e - 1, by omega⟩).val ≠ (f2 i).val := fun h => hne_2 (Fin.ext h)
            have hidx : e - 1 + 1 = e := by omega
            have hm1' : (f1 ⟨e - 1, by omega⟩).val + 1 = (f1 ⟨e, by omega⟩).val ∨
                (f1 ⟨e, by omega⟩).val + 1 = (f1 ⟨e - 1, by omega⟩).val := by
              simpa [hidx] using hd_m1
            have hm2' : (f2 ⟨e - 1, by omega⟩).val + 1 = (f2 ⟨e, by omega⟩).val ∨
                (f2 ⟨e, by omega⟩).val + 1 = (f2 ⟨e - 1, by omega⟩).val := by
              simpa [hidx] using hd_m2
            ext
            split_ifs at hge hgm <;> simp only [Fin.mk.injEq] at hge hgm <;> omega
          rw [← insertPerm_deletePerm i f1, ← insertPerm_deletePerm i f2, hfi_eq, hdel]
        · intro g hg
          simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          let ge := g ⟨e, by omega⟩
          let gm := g ⟨e - 1, by omega⟩
          let j : Fin (m + 1) := if gm.val < ge.val then ⟨ge.val + 1, by omega⟩ else ⟨ge.val, by omega⟩
          let f := insertPerm i j g
          refine ⟨f, ?_, deletePerm_insertPerm i j g⟩
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdm : Nat.dist gm.val ge.val = 1 := by
            have := hg (e - 1) hem1E' (by omega)
            simpa [gm, ge, show e - 1 + 1 = e by omega] using this
          rw [nat_dist_eq_one_iff] at hdm
          intro x hx hxlt
          by_cases hxe : x = e
          · subst hxe
            have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
            have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
              unfold removeAt; simp [i]
            change Nat.dist (f ⟨e, by omega⟩).val (f i).val = 1
            rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
            by_cases hlt : gm.val < ge.val <;>
              simp [j, ge, hlt, insertAt, nat_dist_eq_one_iff] <;> omega
          · have hxE' : x ∈ E' := Finset.mem_erase.mpr ⟨hxe, hx⟩
            have hle_e : x ≤ e - 1 := by have := hmax x hx; omega
            have hne1 : (⟨x, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
            have hne2 : (⟨x + 1, hxlt⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
            have hr1 : removeAt i ⟨x, by omega⟩ hne1 = ⟨x, by omega⟩ := by
              unfold removeAt; simp [i, show x < e + 1 by omega]
            have hr2 : removeAt i ⟨x + 1, hxlt⟩ hne2 = ⟨x + 1, by omega⟩ := by
              unfold removeAt; simp [i, show x + 1 < e + 1 by omega]
            rw [insertPerm_apply_ne i j g hne1, insertPerm_apply_ne i j g hne2, hr1, hr2]
            apply insertAt_dist_one_of_ne j _ _ (hg x hxE' (by omega))
            by_cases hxm : x = e - 1
            · subst hxm
              have h1 : g ⟨e - 1, by omega⟩ = gm := rfl
              have h2 : g ⟨e - 1 + 1, by omega⟩ = ge := by
                congr 1; ext; dsimp only; omega
              rw [h1, h2]
              dsimp only [j]
              split_ifs <;> simp <;> omega
            · have hlt_m : x + 1 < e := by omega
              have hgx : g ⟨x, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have hgx1 : g ⟨x + 1, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have h1 : (g ⟨x, by omega⟩).val ≠ ge.val := fun h => hgx (Fin.ext h)
              have h2 : (g ⟨x + 1, by omega⟩).val ≠ ge.val := fun h => hgx1 (Fin.ext h)
              dsimp only [j]
              split_ifs <;> simp <;> omega
      change S_hi.card = _
      rw [hbij, ih, hruns, show m + 1 - E.card = m - E'.card by omega]

/-! ### Part 2: Inclusion-exclusion and even/odd path decomposition -/

def Violates {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin (n - 2)) : Prop :=
  Nat.dist (p ⟨e.val, by omega⟩).val (p ⟨e.val + 2, by omega⟩).val = 2

instance {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin (n - 2)) :
    Decidable (Violates p e) :=
  inferInstanceAs (Decidable (Nat.dist (p ⟨e.val, by omega⟩).val (p ⟨e.val + 2, by omega⟩).val = 2))

lemma admissible_iff_not_violates {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Admissible p ↔ ∀ e : Fin (n - 2), ¬ Violates p e := by
  unfold Admissible Violates
  constructor
  · intro h e
    exact h ⟨e.val, by omega⟩ ⟨e.val + 2, by omega⟩ rfl
  · intro h i j hij
    have hi : i.val < n - 2 := by omega
    have hj : j = ⟨i.val + 2, by omega⟩ := Fin.ext hij
    rw [hj]
    exact h ⟨i.val, hi⟩

lemma a_eq_ie (n : ℕ) :
    (a n : ℤ) = ∑ S : Finset (Fin (n - 2)),
      (-1 : ℤ) ^ S.card * ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) := by
  have h1 : ∀ S : Finset (Fin (n - 2)),
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) =
        ∑ p : Equiv.Perm (Fin n), if (∀ e ∈ S, Violates p e) then (1 : ℤ) else 0 := by
    intro S
    simp [Finset.sum_boole]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold a
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  let B : Finset (Fin (n - 2)) := Finset.univ.filter (fun e => Violates p e)
  have hsub : ∀ S : Finset (Fin (n - 2)), (∀ e ∈ S, Violates p e) ↔ S ∈ B.powerset := by
    intro S
    simp [B, Finset.mem_powerset, Finset.subset_iff]
  simp_rw [hsub, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun S : Finset (Fin (n - 2)) => S ∈ B.powerset)) = B.powerset := by
    ext S; simp
  rw [hfilt]
  have hpow : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = if B = ∅ then 1 else 0 := by
    by_cases hB : B = ∅
    · rw [hB]; simp
    · rw [if_neg hB]
      have hsum : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = ((-1 : ℤ) + 1) ^ B.card := by
        rw [add_pow, Finset.sum_powerset_apply_card (f := fun k => (-1 : ℤ) ^ k)]
        apply Finset.sum_congr rfl
        intro k _
        simp [mul_comm]
      rw [hsum]
      simp [Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB)]
  rw [hpow]
  have hBemp : B = ∅ ↔ ∀ e : Fin (n - 2), ¬ Violates p e := by
    simp [B, Finset.eq_empty_iff_forall_notMem]
  by_cases h : Admissible p
  · have h' := (admissible_iff_not_violates p).mp h
    simp [h, hBemp.mpr h']
  · have h' : ¬ ∀ e : Fin (n - 2), ¬ Violates p e := mt (admissible_iff_not_violates p).mpr h
    simp [h, mt hBemp.mp h']

def Le (n : ℕ) : ℕ := (n + 1) / 2
def Lo (n : ℕ) : ℕ := n / 2

abbrev PathCfg (L : ℕ) : Type :=
  { sc : Finset (Fin (L - 1)) × (Fin L → Bool) //
    ∀ e ∈ sc.1, sc.2 ⟨e.val, by omega⟩ = sc.2 ⟨e.val + 1, by omega⟩ }

instance (L : ℕ) : Fintype (PathCfg L) :=
  inferInstanceAs (Fintype { sc : Finset (Fin (L - 1)) × (Fin L → Bool) //
    ∀ e ∈ sc.1, sc.2 ⟨e.val, by omega⟩ = sc.2 ⟨e.val + 1, by omega⟩ })

def cfgVe {L : ℕ} (sc : PathCfg L) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => !sc.1.2 i)).card

def cfgEdges {L : ℕ} (sc : PathCfg L) (b : Bool) : Finset (Fin (L - 1)) :=
  sc.1.1.filter (fun e => sc.1.2 ⟨e.val, by omega⟩ == b)

def cfgKe {L : ℕ} (sc : PathCfg L) : ℕ := (cfgEdges sc false).card
def cfgKo {L : ℕ} (sc : PathCfg L) : ℕ := (cfgEdges sc true).card

def cfgRuns {L : ℕ} (sc : PathCfg L) (b : Bool) : ℕ :=
  ((cfgEdges sc b).filter (fun e => e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1)).card

def cfgWeight {L : ℕ} (sc : PathCfg L) : ℤ :=
  (-1 : ℤ) ^ sc.1.1.card * (2 : ℤ) ^ (cfgRuns sc false + cfgRuns sc true)

/-- Compress the indices of `Fin L` where `c i = b` into `Fin M`, and map `cfgEdges sc b` to adjacent edges on `Fin M`. -/
def compressIdx {L : ℕ} (c : Fin L → Bool) (b : Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j.val < i.val ∧ c j = b)).card

lemma compressIdx_lt {L : ℕ} (c : Fin L → Bool) (b : Bool) (i : Fin L) (hi : c i = b) :
    compressIdx c b i < (Finset.univ.filter (fun j : Fin L => c j = b)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [hi], by simp⟩
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2

lemma compressIdx_strictMono {L : ℕ} (c : Fin L → Bool) (b : Bool)
    {i1 i2 : Fin L} (h1 : c i1 = b) (hlt : i1.val < i2.val) :
    compressIdx c b i1 < compressIdx c b i2 := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, h1⟩
    · simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨by omega, hj.2⟩

lemma compressIdx_succ {L : ℕ} (c : Fin L → Bool) (b : Bool)
    (e : ℕ) (he : e + 1 < L) (h0 : c ⟨e, by omega⟩ = b) :
    compressIdx c b ⟨e + 1, he⟩ = compressIdx c b ⟨e, by omega⟩ + 1 := by
  unfold compressIdx
  have hset : Finset.univ.filter (fun j : Fin L => j.val < e + 1 ∧ c j = b) =
      insert ⟨e, by omega⟩ (Finset.univ.filter (fun j : Fin L => j.val < e ∧ c j = b)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hlt, hcb⟩
      by_cases hje : j.val = e
      · left; exact hje
      · right; exact ⟨by omega, hcb⟩
    · rintro (rfl | ⟨hlt, hcb⟩)
      · exact ⟨by omega, h0⟩
      · exact ⟨by omega, hcb⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

def compressEdges {L : ℕ} (sc : PathCfg L) (b : Bool) : Finset ℕ :=
  (cfgEdges sc b).image (fun e => compressIdx sc.1.2 b ⟨e.val, by omega⟩)

lemma compressEdges_card {L : ℕ} (sc : PathCfg L) (b : Bool) :
    (compressEdges sc b).card = (cfgEdges sc b).card := by
  unfold compressEdges
  apply Finset.card_image_of_injOn
  intro e1 he1 e2 he2 heq
  simp only [Finset.mem_coe, cfgEdges, Finset.mem_filter, beq_iff_eq] at he1 he2
  rcases lt_trichotomy e1.val e2.val with hlt | hval | hgt
  · have := compressIdx_strictMono sc.1.2 b he1.2 (i2 := ⟨e2.val, by omega⟩) hlt
    dsimp only at heq; omega
  · exact Fin.ext hval
  · have := compressIdx_strictMono sc.1.2 b he2.2 (i2 := ⟨e1.val, by omega⟩) hgt
    dsimp only at heq; omega

lemma compressEdges_bound {L : ℕ} (sc : PathCfg L) (b : Bool) :
    ∀ x ∈ compressEdges sc b, x + 1 < (Finset.univ.filter (fun j : Fin L => sc.1.2 j = b)).card := by
  intro x hx
  unfold compressEdges at hx
  rw [Finset.mem_image] at hx
  obtain ⟨e, he, rfl⟩ := hx
  simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he
  have h1 : sc.1.2 ⟨e.val + 1, by omega⟩ = b := by rw [← sc.2 e he.1]; exact he.2
  rw [← compressIdx_succ sc.1.2 b e.val (by omega) he.2]
  exact compressIdx_lt sc.1.2 b ⟨e.val + 1, by omega⟩ h1

lemma compressEdges_runs {L : ℕ} (sc : PathCfg L) (b : Bool) :
    runs (compressEdges sc b) = cfgRuns sc b := by
  unfold runs cfgRuns compressEdges
  let f : Fin (L - 1) → ℕ := fun e => compressIdx sc.1.2 b ⟨e.val, by omega⟩
  have hinj : Set.InjOn f (cfgEdges sc b) := by
    intro e1 he1 e2 he2 heq
    simp only [Finset.mem_coe, cfgEdges, Finset.mem_filter, beq_iff_eq] at he1 he2
    rcases lt_trichotomy e1.val e2.val with hlt | hval | hgt
    · have := compressIdx_strictMono sc.1.2 b he1.2 (i2 := ⟨e2.val, by omega⟩) hlt
      change compressIdx sc.1.2 b ⟨e1.val, by omega⟩ = compressIdx sc.1.2 b ⟨e2.val, by omega⟩ at heq
      omega
    · exact Fin.ext hval
    · have := compressIdx_strictMono sc.1.2 b he2.2 (i2 := ⟨e1.val, by omega⟩) hgt
      change compressIdx sc.1.2 b ⟨e1.val, by omega⟩ = compressIdx sc.1.2 b ⟨e2.val, by omega⟩ at heq
      omega
  have hiff : ∀ e ∈ cfgEdges sc b,
      (f e = 0 ∨ f e - 1 ∉ (cfgEdges sc b).image f) ↔
      (e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1) := by
    intro e he
    simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he
    constructor
    · intro h
      by_cases he0 : e.val = 0
      · exact Or.inl he0
      · right
        intro hlt hm
        rcases h with hf0 | hnot
        · have hm_b : sc.1.2 ⟨e.val - 1, by omega⟩ = b := by
            have := sc.2 ⟨e.val - 1, hlt⟩ hm
            have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at this
            rw [this]; exact he.2
          have hpos := compressIdx_strictMono sc.1.2 b hm_b (i2 := ⟨e.val, by omega⟩) (by dsimp only; omega)
          change compressIdx sc.1.2 b ⟨e.val, by omega⟩ = 0 at hf0
          omega
        · apply hnot
          rw [Finset.mem_image]
          have hm_b : sc.1.2 ⟨e.val - 1, by omega⟩ = b := by
            have := sc.2 ⟨e.val - 1, hlt⟩ hm
            have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at this
            rw [this]; exact he.2
          refine ⟨⟨e.val - 1, hlt⟩, Finset.mem_filter.mpr ⟨hm, by simp [hm_b]⟩, ?_⟩
          have hsucc := compressIdx_succ sc.1.2 b (e.val - 1) (by omega) hm_b
          have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hsucc
          change compressIdx sc.1.2 b ⟨e.val - 1, by omega⟩ = compressIdx sc.1.2 b ⟨e.val, by omega⟩ - 1
          omega
    · intro h
      by_cases hf0 : f e = 0
      · exact Or.inl hf0
      · right
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨e', he', heq⟩ := hmem
        simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he'
        have hlt : e'.val < e.val := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heqv | hgt
          · have : e' = e := Fin.ext heqv.symm
            rw [this] at heq
            omega
          · have := compressIdx_strictMono sc.1.2 b he.2 (i2 := ⟨e'.val, by omega⟩) hgt
            change f e < f e' at this
            omega
        rcases h with he0 | hnot
        · omega
        · by_cases hstep : e'.val = e.val - 1
          · have he'eq : (⟨e.val - 1, by omega⟩ : Fin (L - 1)) = e' := Fin.ext (by dsimp only; omega)
            exact hnot (by omega) (he'eq ▸ he'.1)
          · -- e'.val + 1 < e.val, and both e'.val and e'.val + 1 have color b!
            have he'1_b : sc.1.2 ⟨e'.val + 1, by omega⟩ = b := by
              rw [← sc.2 e' he'.1]; exact he'.2
            have h1 := compressIdx_succ sc.1.2 b e'.val (by omega) he'.2
            have h2 := compressIdx_strictMono sc.1.2 b he'1_b (i2 := ⟨e.val, by omega⟩) (by dsimp only; omega)
            change compressIdx sc.1.2 b ⟨e'.val, by omega⟩ = compressIdx sc.1.2 b ⟨e.val, by omega⟩ - 1 at heq
            omega
  have hset : ((cfgEdges sc b).image f).filter (fun x => x = 0 ∨ x - 1 ∉ (cfgEdges sc b).image f) =
      ((cfgEdges sc b).filter (fun e => e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1)).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hx⟩
      have hx' : f e = 0 ∨ f e - 1 ∉ (cfgEdges sc b).image f := by
        simpa [Finset.mem_image] using hx
      exact ⟨e, ⟨he, (hiff e he).mp hx'⟩, rfl⟩
    · rintro ⟨e, ⟨he, hcond⟩, rfl⟩
      have hx' := (hiff e he).mpr hcond
      exact ⟨⟨e, he, rfl⟩, by simpa [Finset.mem_image] using hx'⟩
  rw [hset]
  exact Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))

lemma runs_disjoint_shift (E1 E2 : Finset ℕ) (M1 : ℕ)
    (h1 : ∀ x ∈ E1, x + 1 < M1) :
    runs (E1 ∪ E2.image (· + M1)) = runs E1 + runs E2 := by
  let E2' := E2.image (· + M1)
  have hdisj : Disjoint E1 E2' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, _, rfl⟩ := hx2
    have := h1 _ hx1
    omega
  have hfilt : (E1 ∪ E2').filter (fun x => x = 0 ∨ x - 1 ∉ E1 ∪ E2') =
      E1.filter (fun x => x = 0 ∨ x - 1 ∉ E1) ∪
      (E2.filter (fun y => y = 0 ∨ y - 1 ∉ E2)).image (· + M1) := by
    ext x
    simp only [E2', Finset.mem_filter, Finset.mem_union, Finset.mem_image, not_or]
    constructor
    · rintro ⟨hx1 | ⟨y, hy, rfl⟩, hcond⟩
      · left
        refine ⟨hx1, ?_⟩
        rcases hcond with rfl | ⟨hnot1, _⟩
        · left; rfl
        · right; exact hnot1
      · right
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        rcases hcond with h0 | ⟨_, hnot2⟩
        · left; omega
        · by_cases hy0 : y = 0
          · left; exact hy0
          · right; intro hym
            apply hnot2
            exact ⟨y - 1, hym, by omega⟩
    · rintro (⟨hx1, hcond⟩ | ⟨y, ⟨hy, hcond⟩, rfl⟩)
      · refine ⟨Or.inl hx1, ?_⟩
        rcases hcond with rfl | hnot1
        · left; rfl
        · right
          refine ⟨hnot1, ?_⟩
          rintro ⟨y, _, hyq⟩
          have := h1 x hx1
          omega
      · refine ⟨Or.inr ⟨y, hy, rfl⟩, ?_⟩
        rcases hcond with rfl | hnot2
        · by_cases hM1 : M1 = 0
          · left; omega
          · right
            refine ⟨?_, ?_⟩
            · intro hm1; have := h1 _ hm1; omega
            · rintro ⟨z, _, hz⟩; omega
        · right
          refine ⟨?_, ?_⟩
          · intro hm1; have := h1 _ hm1; omega
          · rintro ⟨z, hz, hzeq⟩
            apply hnot2
            have : z = y - 1 := by omega
            rwa [← this]
  unfold runs
  change ((E1 ∪ E2').filter (fun x => x = 0 ∨ x - 1 ∉ E1 ∪ E2')).card = _
  rw [hfilt, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1)]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_filter] at hx1
  rw [Finset.mem_image] at hx2
  obtain ⟨y, _, rfl⟩ := hx2
  have := h1 _ hx1.1
  omega

/-- Equivalence between `Fin n` and `Fin (Le n) ⊕ Fin (Lo n)` via parity. -/
def splitParity (n : ℕ) : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n) where
  toFun i :=
    if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by unfold Le; omega⟩
    else Sum.inr ⟨i.val / 2, by unfold Lo; omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have := j.isLt; unfold Lo at this; omega⟩
  left_inv i := by
    by_cases h : i.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega
  right_inv s := by
    cases s with
    | inl j => simp [Fin.ext_iff]
    | inr j => simp [Fin.ext_iff]; omega

lemma splitParity_two_mul {n k : ℕ} (hk : 2 * k < n) :
    splitParity n ⟨2 * k, hk⟩ = Sum.inl ⟨k, by unfold Le; omega⟩ := by
  simp [splitParity, Fin.ext_iff]

lemma splitParity_two_mul_add_one {n k : ℕ} (hk : 2 * k + 1 < n) :
    splitParity n ⟨2 * k + 1, hk⟩ = Sum.inr ⟨k, by unfold Lo; omega⟩ := by
  have hne : (2 * k + 1) % 2 ≠ 0 := by omega
  simp [splitParity, hne, Fin.ext_iff]; omega

/-- Equivalence between `Fin (n - 2)` and `Fin (Le n - 1) ⊕ Fin (Lo n - 1)`. -/
def splitEdgeParity (n : ℕ) : Fin (n - 2) ≃ Fin (Le n - 1) ⊕ Fin (Lo n - 1) where
  toFun e :=
    if h : e.val % 2 = 0 then Sum.inl ⟨e.val / 2, by unfold Le; omega⟩
    else Sum.inr ⟨e.val / 2, by unfold Lo; omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have := j.isLt; unfold Lo at this; omega⟩
  left_inv e := by
    by_cases h : e.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega
  right_inv s := by
    cases s with
    | inl j => simp [Fin.ext_iff]
    | inr j => simp [Fin.ext_iff]; omega

def profileOf {n : ℕ} (p : Equiv.Perm (Fin n)) : (Fin (Le n) → Bool) × (Fin (Lo n) → Bool) :=
  (fun i => decide ((p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1),
   fun i => decide ((p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1))

lemma card_perm_with_profile_and_edges {n : ℕ}
    (sce : PathCfg (Le n)) (sco : PathCfg (Lo n))
    (hve : cfgVe sce + cfgVe sco = Le n) :
    let S : Finset (Fin (n - 2)) :=
      sce.1.1.image (fun e => (splitEdgeParity n).symm (Sum.inl e)) ∪
      sco.1.1.image (fun e => (splitEdgeParity n).symm (Sum.inr e))
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      profileOf p = (sce.1.2, sco.1.2) ∧ ∀ e ∈ S, Violates p e)).card =
      2 ^ (cfgRuns sce false + cfgRuns sco false + cfgRuns sce true + cfgRuns sco true) *
      (Le n - (cfgKe sce + cfgKe sco)).factorial *
      (Lo n - (cfgKo sce + cfgKo sco)).factorial := by
  intro S
  set M1f := (Finset.univ.filter (fun i : Fin (Le n) => sce.1.2 i = false)).card
  set M2f := (Finset.univ.filter (fun i : Fin (Lo n) => sco.1.2 i = false)).card
  set M1t := (Finset.univ.filter (fun i : Fin (Le n) => sce.1.2 i = true)).card
  set M2t := (Finset.univ.filter (fun i : Fin (Lo n) => sco.1.2 i = true)).card
  have hM1f : M1f = cfgVe sce := by unfold M1f cfgVe; congr 1; ext i; simp
  have hM2f : M2f = cfgVe sco := by unfold M2f cfgVe; congr 1; ext i; simp
  have hMf : M1f + M2f = Le n := by rw [hM1f, hM2f]; exact hve
  have h1tot : M1f + M1t = Le n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Le n))))
      (p := fun i => sce.1.2 i = false)
    simpa [M1f, M1t] using this
  have h2tot : M2f + M2t = Lo n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Lo n))))
      (p := fun i => sco.1.2 i = false)
    simpa [M2f, M2t] using this
  have hMt : M1t + M2t = Lo n := by omega
  -- Combined compressed edge sets on Fin (Le n) and Fin (Lo n)
  let Ef : Finset ℕ := compressEdges sce false ∪ (compressEdges sco false).image (· + M1f)
  let Et : Finset ℕ := compressEdges sce true ∪ (compressEdges sco true).image (· + M1t)
  have hEf_bound : ∀ x ∈ Ef, x + 1 < Le n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · have := compressEdges_bound sce false x h1; omega
    · rw [Finset.mem_image] at h2; obtain ⟨y, hy, rfl⟩ := h2
      have := compressEdges_bound sco false y hy; omega
  have hEt_bound : ∀ x ∈ Et, x + 1 < Lo n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · have := compressEdges_bound sce true x h1; omega
    · rw [Finset.mem_image] at h2; obtain ⟨y, hy, rfl⟩ := h2
      have := compressEdges_bound sco true y hy; omega
  have hEf_card : Ef.card = cfgKe sce + cfgKe sco := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1f),
      compressEdges_card, compressEdges_card]
    · rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2; obtain ⟨y, _, rfl⟩ := hx2
      have := compressEdges_bound sce false (y + M1f) hx1; omega
  have hEt_card : Et.card = cfgKo sce + cfgKo sco := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1t),
      compressEdges_card, compressEdges_card]
    · rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2; obtain ⟨y, _, rfl⟩ := hx2
      have := compressEdges_bound sce true (y + M1t) hx1; omega
  have hEf_runs : runs Ef = cfgRuns sce false + cfgRuns sco false := by
    rw [runs_disjoint_shift _ _ M1f (compressEdges_bound sce false),
      compressEdges_runs, compressEdges_runs]
  have hEt_runs : runs Et = cfgRuns sce true + cfgRuns sco true := by
    rw [runs_disjoint_shift _ _ M1t (compressEdges_bound sce true),
      compressEdges_runs, compressEdges_runs]
  -- Build equivalence `posEquiv : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n)` mapping false-positions to inl and true-positions to inr
  let toSlot : Fin n → Fin (Le n) ⊕ Fin (Lo n) := fun x =>
    match splitParity n x with
    | Sum.inl i =>
      if h : sce.1.2 i = false then Sum.inl ⟨compressIdx sce.1.2 false i, by have := compressIdx_lt sce.1.2 false i h; omega⟩
      else Sum.inr ⟨compressIdx sce.1.2 true i, by have := compressIdx_lt sce.1.2 true i (by cases h' : sce.1.2 i <;> simp_all); omega⟩
    | Sum.inr i =>
      if h : sco.1.2 i = false then Sum.inl ⟨M1f + compressIdx sco.1.2 false i, by have := compressIdx_lt sco.1.2 false i h; omega⟩
      else Sum.inr ⟨M1t + compressIdx sco.1.2 true i, by have := compressIdx_lt sco.1.2 true i (by cases h' : sco.1.2 i <;> simp_all); omega⟩
  have htoSlot_inj : Function.Injective toSlot := by
    intro x1 x2 heq
    apply (splitParity n).injective
    dsimp only [toSlot] at heq
    cases h1 : splitParity n x1 with
    | inl i1 =>
      cases h2 : splitParity n x2 with
      | inl i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sce.1.2 i1 = false <;> by_cases c2 : sce.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sce.1.2 false c1 hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sce.1.2 false c2 hgt; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sce.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have c2' : sce.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sce.1.2 true c1' hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sce.1.2 true c2' hgt; omega
      | inr i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sce.1.2 i1 = false <;> by_cases c2 : sco.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          have := compressIdx_lt sce.1.2 false i1 c1; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sce.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have := compressIdx_lt sce.1.2 true i1 c1'; omega
    | inr i1 =>
      cases h2 : splitParity n x2 with
      | inl i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sco.1.2 i1 = false <;> by_cases c2 : sce.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          have := compressIdx_lt sce.1.2 false i2 c2; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c2' : sce.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          have := compressIdx_lt sce.1.2 true i2 c2'; omega
      | inr i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sco.1.2 i1 = false <;> by_cases c2 : sco.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sco.1.2 false c1 hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sco.1.2 false c2 hgt; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sco.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have c2' : sco.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sco.1.2 true c1' hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sco.1.2 true c2' hgt; omega
  have hcard_eq : Fintype.card (Fin n) = Fintype.card (Fin (Le n) ⊕ Fin (Lo n)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold Le Lo; omega
  let posEquiv : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n) :=
    Equiv.ofBijective toSlot ((Fintype.bijective_iff_injective_and_card toSlot).mpr ⟨htoSlot_inj, hcard_eq⟩)
  -- Now biject `Valid1D (Le n) Ef × Valid1D (Lo n) Et` with our filtered permutations!
  let buildPerm : Equiv.Perm (Fin (Le n)) × Equiv.Perm (Fin (Lo n)) → Equiv.Perm (Fin n) :=
    fun ⟨fe, fo⟩ => posEquiv.trans ((Equiv.sumCongr fe fo).trans (splitParity n).symm)
  have hbuild_inj : Function.Injective buildPerm := by
    rintro ⟨fe1, fo1⟩ ⟨fe2, fo2⟩ heq
    have hsum : Equiv.sumCongr fe1 fo1 = Equiv.sumCongr fe2 fo2 := by
      ext s
      have := congrArg (fun p => splitParity n (p (posEquiv.symm s))) heq
      simpa [buildPerm] using this
    apply Prod.ext
    · apply Equiv.ext; intro x
      have h := congrArg (fun e => e (Sum.inl x)) hsum
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h
      exact h
    · apply Equiv.ext; intro x
      have h := congrArg (fun e => e (Sum.inr x)) hsum
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h
      exact h
  have hcard_bij :
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
        profileOf p = (sce.1.2, sco.1.2) ∧ ∀ e ∈ S, Violates p e)).card =
      ((Finset.univ.filter (Valid1D (Le n) Ef)) ×ˢ (Finset.univ.filter (Valid1D (Lo n) Et))).card := by
    symm
    apply Finset.card_bij (fun fg _ => buildPerm fg)
    · rintro ⟨fe, fo⟩ hfg
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
      obtain ⟨hfe, hfo⟩ := hfg
      constructor
      · -- profileOf (buildPerm (fe, fo)) = (sce.1.2, sco.1.2)
        ext i
        · simp only [profileOf, buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot,
            splitParity_two_mul]
          by_cases hc : sce.1.2 i = false
          · simp [dif_pos hc, hc, splitParity]
          · have hc' : sce.1.2 i = true := Bool.eq_true_of_not_eq_false hc
            simp [dif_neg hc, hc', splitParity]
        · simp only [profileOf, buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot,
            splitParity_two_mul_add_one]
          by_cases hc : sco.1.2 i = false
          · simp [dif_pos hc, hc, splitParity]
          · have hc' : sco.1.2 i = true := Bool.eq_true_of_not_eq_false hc
            simp [dif_neg hc, hc', splitParity]
      · -- ∀ e ∈ S, Violates (buildPerm (fe, fo)) e
        intro e heS
        simp only [S, Finset.mem_union, Finset.mem_image] at heS
        rcases heS with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
        · unfold Violates
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hce : sce.1.2 ⟨e'.val, by omega⟩ = sce.1.2 ⟨e'.val + 1, by omega⟩ := sce.2 e' he'
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2]
          by_cases hc : sce.1.2 ⟨e'.val, by omega⟩ = false
          · have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hce, hc]
            simp only [dif_pos hc, dif_pos hc2, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
              Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sce.1.2 false e'.val (by omega) hc
            have hmemEf : compressIdx sce.1.2 false ⟨e'.val, by omega⟩ ∈ Ef := by
              apply Finset.mem_union_left
              unfold compressEdges
              exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc]⟩, rfl⟩
            have hd := hfe _ hmemEf (hEf_bound _ hmemEf)
            have hfin : (⟨compressIdx sce.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sce.1.2 false ⟨e'.val, by omega⟩ + 1, hEf_bound _ hmemEf⟩ := by
              ext; exact hidx
            rw [hfin]
            unfold Nat.dist at hd ⊢; omega
          · have hc' : sce.1.2 ⟨e'.val, by omega⟩ = true := Bool.eq_true_of_not_eq_false hc
            have hc2 : ¬ sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hce]; exact hc
            have hc2' : sce.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← hce, hc']
            simp only [dif_neg hc, dif_neg hc2, Equiv.sumCongr_apply, Sum.map_inr,
              splitParity, Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sce.1.2 true e'.val (by omega) hc'
            have hmemEt : compressIdx sce.1.2 true ⟨e'.val, by omega⟩ ∈ Et := by
              apply Finset.mem_union_left
              unfold compressEdges
              exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc']⟩, rfl⟩
            have hd := hfo _ hmemEt (hEt_bound _ hmemEt)
            have hfin : (⟨compressIdx sce.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 true ⟨e'.val + 1, by omega⟩ hc2'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sce.1.2 true ⟨e'.val, by omega⟩ + 1, hEt_bound _ hmemEt⟩ := by
              ext; exact hidx
            rw [hfin]
            unfold Nat.dist at hd ⊢; omega
        · unfold Violates
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hco : sco.1.2 ⟨e'.val, by omega⟩ = sco.1.2 ⟨e'.val + 1, by omega⟩ := sco.2 e' he'
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2]
          by_cases hc : sco.1.2 ⟨e'.val, by omega⟩ = false
          · have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hco, hc]
            simp only [dif_pos hc, dif_pos hc2, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
              Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sco.1.2 false e'.val (by omega) hc
            have hmemEf : compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f ∈ Ef := by
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              exact ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩,
                Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc]⟩, rfl⟩, rfl⟩
            have hd := hfe _ hmemEf (hEf_bound _ hmemEf)
            have hfin1 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f, by have := hEf_bound _ hmemEf; omega⟩ := by
              ext; dsimp; omega
            have hfin2 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f + 1, hEf_bound _ hmemEf⟩ := by
              ext; dsimp; omega
            rw [hfin1, hfin2]
            unfold Nat.dist at hd ⊢; omega
          · have hc' : sco.1.2 ⟨e'.val, by omega⟩ = true := Bool.eq_true_of_not_eq_false hc
            have hc2 : ¬ sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hco]; exact hc
            have hc2' : sco.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← hco, hc']
            simp only [dif_neg hc, dif_neg hc2, Equiv.sumCongr_apply, Sum.map_inr,
              splitParity, Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sco.1.2 true e'.val (by omega) hc'
            have hmemEt : compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t ∈ Et := by
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              exact ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩,
                Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc']⟩, rfl⟩, rfl⟩
            have hd := hfo _ hmemEt (hEt_bound _ hmemEt)
            have hfin1 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val, by omega⟩ hc'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t, by have := hEt_bound _ hmemEt; omega⟩ := by
              ext; dsimp; omega
            have hfin2 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val + 1, by omega⟩ hc2'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t + 1, hEt_bound _ hmemEt⟩ := by
              ext; dsimp; omega
            rw [hfin1, hfin2]
            unfold Nat.dist at hd ⊢; omega
    · intro fg1 _ fg2 _ h; exact hbuild_inj h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hprof, hviol⟩ := hp
      -- Extract fe and fo from `q := posEquiv.symm.trans (p.trans (splitParity n))`
      let q : Equiv.Perm (Fin (Le n) ⊕ Fin (Lo n)) := posEquiv.symm.trans (p.trans (splitParity n))
      have hq_pres : ∀ x : Fin n, (posEquiv x).isLeft = (splitParity n (p x)).isLeft := by
        intro x
        have hpe : ∀ i : Fin (Le n), decide ((p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1) = sce.1.2 i :=
          congrFun (congrArg Prod.fst hprof)
        have hpo : ∀ i : Fin (Lo n), decide ((p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1) = sco.1.2 i :=
          congrFun (congrArg Prod.snd hprof)
        simp only [posEquiv, Equiv.ofBijective_apply, toSlot]
        cases hsp : splitParity n x with
        | inl i =>
          have hx : x = ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩ := by
            have := congrArg (splitParity n).symm hsp
            rw [Equiv.symm_apply_apply] at this
            exact this
          subst hx
          have hci := hpe i
          cases hc : sce.1.2 i
          · simp only [hc, ↓reduceDIte, Sum.isLeft_inl]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 0 := by
              have := of_decide_eq_false hci; omega
            simp [splitParity, hmod]
          · simp only [hc, Bool.true_eq_false, ↓reduceDIte, Sum.isLeft_inr]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1 := of_decide_eq_true hci
            simp [splitParity, show (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 ≠ 0 by omega]
        | inr i =>
          have hx : x = ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩ := by
            have := congrArg (splitParity n).symm hsp
            rw [Equiv.symm_apply_apply] at this
            exact this
          subst hx
          have hci := hpo i
          cases hc : sco.1.2 i
          · simp only [hc, ↓reduceDIte, Sum.isLeft_inl]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 0 := by
              have := of_decide_eq_false hci; omega
            simp [splitParity, hmod]
          · simp only [hc, Bool.true_eq_false, ↓reduceDIte, Sum.isLeft_inr]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := of_decide_eq_true hci
            simp [splitParity, show (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 ≠ 0 by omega]
      have hq_inl : ∀ a : Fin (Le n), ∃ b : Fin (Le n), q (Sum.inl a) = Sum.inl b := by
        intro a
        have h := hq_pres (posEquiv.symm (Sum.inl a))
        simp only [Equiv.apply_symm_apply, Sum.isLeft_inl] at h
        cases hq : q (Sum.inl a) with
        | inl b => exact ⟨b, rfl⟩
        | inr b =>
          have : (q (Sum.inl a)).isLeft = false := by simp [hq]
          rw [show splitParity n (p (posEquiv.symm (Sum.inl a))) = q (Sum.inl a) from rfl] at h
          rw [this] at h; cases h
      have hq_inr : ∀ a : Fin (Lo n), ∃ b : Fin (Lo n), q (Sum.inr a) = Sum.inr b := by
        intro a
        have h := hq_pres (posEquiv.symm (Sum.inr a))
        simp only [Equiv.apply_symm_apply, Sum.isLeft_inr] at h
        cases hq : q (Sum.inr a) with
        | inl b =>
          have : (q (Sum.inr a)).isLeft = true := by simp [hq]
          rw [show splitParity n (p (posEquiv.symm (Sum.inr a))) = q (Sum.inr a) from rfl] at h
          rw [this] at h; cases h
        | inr b => exact ⟨b, rfl⟩
      choose fe_fn hfe_fn using hq_inl
      choose fo_fn hfo_fn using hq_inr
      have hfe_inj : Function.Injective fe_fn := by
        intro a1 a2 h
        have : q (Sum.inl a1) = q (Sum.inl a2) := by rw [hfe_fn, hfe_fn, h]
        exact Sum.inl.inj (q.injective this)
      have hfo_inj : Function.Injective fo_fn := by
        intro a1 a2 h
        have : q (Sum.inr a1) = q (Sum.inr a2) := by rw [hfo_fn, hfo_fn, h]
        exact Sum.inr.inj (q.injective this)
      let fe : Equiv.Perm (Fin (Le n)) := Equiv.ofBijective fe_fn (Finite.injective_iff_bijective.mp hfe_inj)
      let fo : Equiv.Perm (Fin (Lo n)) := Equiv.ofBijective fo_fn (Finite.injective_iff_bijective.mp hfo_inj)
      have hbuild_eq : buildPerm (fe, fo) = p := by
        apply Equiv.ext; intro x
        have hq_eq : Equiv.sumCongr fe fo (posEquiv x) = q (posEquiv x) := by
          cases hpx : posEquiv x with
          | inl a => simp [fe, hfe_fn a]
          | inr a => simp [fo, hfo_fn a]
        have := congrArg (splitParity n).symm hq_eq
        simpa [buildPerm, q] using this
      refine ⟨(fe, fo), ?_, hbuild_eq⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · -- Valid1D (Le n) Ef fe
        intro x hx hxlt
        simp only [Ef, Finset.mem_union, Finset.mem_image, compressEdges, cfgEdges,
          Finset.mem_filter, beq_iff_eq] at hx
        rcases hx with ⟨e', ⟨he', hc⟩, rfl⟩ | ⟨y, ⟨e', ⟨he', hc⟩, rfl⟩, rfl⟩
        · have heS : (splitEdgeParity n).symm (Sum.inl e') ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← sce.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
            Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sce.1.2 false e'.val (by omega) hc
          have hfin : (⟨compressIdx sce.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sce.1.2 false ⟨e'.val, by omega⟩ + 1, hxlt⟩ := by ext; exact hidx
          rw [hfin] at hv
          unfold Nat.dist at hv ⊢; omega
        · have heS : (splitEdgeParity n).symm (Sum.inr e') ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← sco.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
            Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sco.1.2 false e'.val (by omega) hc
          have hfin1 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f, by omega⟩ := by ext; dsimp; omega
          have hfin2 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f + 1, hxlt⟩ := by ext; dsimp; omega
          rw [hfin1, hfin2] at hv
          unfold Nat.dist at hv ⊢; omega
      · -- Valid1D (Lo n) Et fo
        intro x hx hxlt
        simp only [Et, Finset.mem_union, Finset.mem_image, compressEdges, cfgEdges,
          Finset.mem_filter, beq_iff_eq] at hx
        rcases hx with ⟨e', ⟨he', hc⟩, rfl⟩ | ⟨y, ⟨e', ⟨he', hc⟩, rfl⟩, rfl⟩
        · have heS : (splitEdgeParity n).symm (Sum.inl e') ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← sce.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, Bool.true_eq_false, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
            splitParity, Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sce.1.2 true e'.val (by omega) hc
          have hfin : (⟨compressIdx sce.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 true ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sce.1.2 true ⟨e'.val, by omega⟩ + 1, hxlt⟩ := by ext; exact hidx
          rw [hfin] at hv
          unfold Nat.dist at hv ⊢; omega
        · have heS : (splitEdgeParity n).symm (Sum.inr e') ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← sco.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, Bool.true_eq_false, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
            splitParity, Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sco.1.2 true e'.val (by omega) hc
          have hfin1 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t, by omega⟩ := by ext; dsimp; omega
          have hfin2 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t + 1, hxlt⟩ := by ext; dsimp; omega
          rw [hfin1, hfin2] at hv
          unfold Nat.dist at hv ⊢; omega
  rw [hcard_bij, Finset.card_product, card_valid1D Ef.card (Le n) Ef rfl hEf_bound,
    card_valid1D Et.card (Lo n) Et rfl hEt_bound, hEf_runs, hEt_runs, hEf_card, hEt_card]
  ring

lemma a_eq_path_sum (n : ℕ) :
    (a n : ℤ) = ∑ sce : PathCfg (Le n), ∑ sco : PathCfg (Lo n),
      if cfgVe sce + cfgVe sco = Le n then
        cfgWeight sce * cfgWeight sco *
          ((Le n - (cfgKe sce + cfgKe sco)).factorial : ℤ) *
          ((Lo n - (cfgKo sce + cfgKo sco)).factorial : ℤ)
      else 0 := by
  rw [a_eq_ie]
  -- Partition each `S` by `profileOf p`, then re-index `S` via `splitEdgeParity n`
  have hpart : ∀ S : Finset (Fin (n - 2)),
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) =
        ∑ ce : Fin (Le n) → Bool, ∑ co : Fin (Lo n) → Bool,
          ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            profileOf p = (ce, co) ∧ ∀ e ∈ S, Violates p e)).card : ℤ) := by
    intro S
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e))
      (t := (Finset.univ : Finset ((Fin (Le n) → Bool) × (Fin (Lo n) → Bool))))
      (f := profileOf) (fun _ _ => Finset.mem_univ _)
    rw [hcard, Nat.cast_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ce _
    apply Finset.sum_congr rfl; intro co _
    congr 2; ext p; simp [and_comm]
  simp_rw [hpart]
  -- Re-index S : Finset (Fin (n - 2)) as (Se, So) : Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1))
  let toS : Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1)) → Finset (Fin (n - 2)) :=
    fun ⟨Se, So⟩ =>
      Se.image (fun e => (splitEdgeParity n).symm (Sum.inl e)) ∪
      So.image (fun e => (splitEdgeParity n).symm (Sum.inr e))
  have htoS_bij : Function.Bijective toS := by
    let invS : Finset (Fin (n - 2)) → Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1)) :=
      fun S =>
        (Finset.univ.filter (fun e => (splitEdgeParity n).symm (Sum.inl e) ∈ S),
         Finset.univ.filter (fun e => (splitEdgeParity n).symm (Sum.inr e) ∈ S))
    refine Function.bijective_iff_has_inverse.mpr ⟨invS, ?_, ?_⟩
    · rintro ⟨Se, So⟩
      ext e
      · simp only [invS, toS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inl.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, or_false]
      · simp only [invS, toS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inr.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, false_or]
    · intro S
      ext e
      simp only [toS, invS, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases h : splitEdgeParity n e with
      | inl e' =>
        have he : e = (splitEdgeParity n).symm (Sum.inl e') := by rw [← h, Equiv.symm_apply_apply]
        rw [he]
        simp
      | inr e' =>
        have he : e = (splitEdgeParity n).symm (Sum.inr e') := by rw [← h, Equiv.symm_apply_apply]
        rw [he]
        simp
  rw [← Fintype.sum_equiv (Equiv.ofBijective toS htoS_bij) _ _ (fun _ => rfl)]
  simp only [Equiv.ofBijective_apply]
  rw [Fintype.sum_prod_type]
  -- Pull ∑ ce, ∑ co inside and match with PathCfg
  have hcard_toS : ∀ Se So, (toS (Se, So)).card = Se.card + So.card := by
    intro Se So
    unfold toS
    have hinj1 : Function.Injective (fun e => (splitEdgeParity n).symm (Sum.inl e)) :=
      (splitEdgeParity n).symm.injective.comp Sum.inl_injective
    have hinj2 : Function.Injective (fun e => (splitEdgeParity n).symm (Sum.inr e)) :=
      (splitEdgeParity n).symm.injective.comp Sum.inr_injective
    rw [Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨e1, _, rfl⟩ := hx1
    obtain ⟨e2, _, h2⟩ := hx2
    have := (splitEdgeParity n).symm.injective h2
    cases this
  -- Swap sums to ∑ (Se, ce), ∑ (So, co)
  have hzero_bad : ∀ Se So ce co,
      (¬ (∀ e ∈ Se, ce ⟨e.val, by omega⟩ = ce ⟨e.val + 1, by omega⟩) ∨
       ¬ (∀ e ∈ So, co ⟨e.val, by omega⟩ = co ⟨e.val + 1, by omega⟩) ∨
       (Finset.univ.filter (fun i : Fin (Le n) => !ce i)).card +
       (Finset.univ.filter (fun i : Fin (Lo n) => !co i)).card ≠ Le n) →
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
        profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card = 0 := by
    intro Se So ce co hbad
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hprof, hviol⟩
    rcases hbad with hbe | hbo | hbv
    · apply hbe
      intro e he
      have hv := hviol _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      unfold Violates at hv
      have h1 : ce ⟨e.val, by omega⟩ = decide ((p ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1) :=
        (congrFun (congrArg Prod.fst hprof) ⟨e.val, by omega⟩).symm
      have h2 : ce ⟨e.val + 1, by omega⟩ = decide ((p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1) := by
        have ht := (congrFun (congrArg Prod.fst hprof) ⟨e.val + 1, by omega⟩).symm
        dsimp only [profileOf] at ht
        have hfin : (⟨2 * (e.val + 1), by have := e.isLt; unfold Le at this; omega⟩ : Fin n) =
            ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at ht; exact ht
      rw [h1, h2]
      have hval : ((splitEdgeParity n).symm (Sum.inl e)).val = 2 * e.val := rfl
      have hfin1 : (⟨((splitEdgeParity n).symm (Sum.inl e)).val, by omega⟩ : Fin n) =
          ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext hval
      have hfin2 : (⟨((splitEdgeParity n).symm (Sum.inl e)).val + 2, by omega⟩ : Fin n) =
          ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext (by dsimp; rw [hval])
      rw [hfin1, hfin2] at hv
      unfold Nat.dist at hv
      by_cases hp1 : (p ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1
      · have hp2 : (p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1 := by omega
        simp [hp1, hp2]
      · have hp2 : (p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 ≠ 1 := by omega
        simp [hp1, hp2]
    · apply hbo
      intro e he
      have hv := hviol _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      unfold Violates at hv
      have h1 : co ⟨e.val, by omega⟩ = decide ((p ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1) :=
        (congrFun (congrArg Prod.snd hprof) ⟨e.val, by omega⟩).symm
      have h2 : co ⟨e.val + 1, by omega⟩ = decide ((p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1) := by
        have ht := (congrFun (congrArg Prod.snd hprof) ⟨e.val + 1, by omega⟩).symm
        dsimp only [profileOf] at ht
        have hfin : (⟨2 * (e.val + 1) + 1, by have := e.isLt; unfold Lo at this; omega⟩ : Fin n) =
            ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at ht; exact ht
      rw [h1, h2]
      have hval : ((splitEdgeParity n).symm (Sum.inr e)).val = 2 * e.val + 1 := rfl
      have hfin1 : (⟨((splitEdgeParity n).symm (Sum.inr e)).val, by omega⟩ : Fin n) =
          ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext hval
      have hfin2 : (⟨((splitEdgeParity n).symm (Sum.inr e)).val + 2, by omega⟩ : Fin n) =
          ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext (by dsimp; rw [hval])
      rw [hfin1, hfin2] at hv
      unfold Nat.dist at hv
      by_cases hp1 : (p ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1
      · have hp2 : (p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := by omega
        simp [hp1, hp2]
      · have hp2 : (p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 ≠ 1 := by omega
        simp [hp1, hp2]
    · apply hbv
      -- Number of positions with even output value equals number of even values in Fin n, which is Le n!
      have htot : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card = Le n := by
        have hbij : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card =
            (Finset.univ.filter (fun y : Fin n => y.val % 2 = 0)).card := by
          apply Finset.card_bij (fun x _ => p x)
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
          · intro x1 _ x2 _ h; exact p.injective h
          · intro y hy; exact ⟨p.symm y, by simpa using hy, by simp⟩
        rw [hbij]
        have hbij2 : (Finset.univ.filter (fun y : Fin n => y.val % 2 = 0)).card = (Finset.univ : Finset (Fin (Le n))).card := by
          apply Finset.card_bij (fun y hy => ⟨y.val / 2, by unfold Le; omega⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro y1 hy1 y2 hy2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
            simp only [Fin.mk.injEq] at h
            ext; omega
          · intro j _
            exact ⟨⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩, by simp, by ext; simp⟩
        rw [hbij2, Finset.card_univ, Fintype.card_fin]
      have hsplit : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card =
          (Finset.univ.filter (fun i : Fin (Le n) => !ce i)).card +
          (Finset.univ.filter (fun i : Fin (Lo n) => !co i)).card := by
        rw [← Finset.card_disjSum]
        apply Finset.card_bij (fun x _ => splitParity n x)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          cases hsp : splitParity n x with
          | inl i =>
            have hx' : x = ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩ := by
              have := congrArg (splitParity n).symm hsp; rw [Equiv.symm_apply_apply] at this; exact this
            rw [hx'] at hx
            have h1 := congrFun (congrArg Prod.fst hprof) i
            dsimp only [profileOf] at h1
            simp only [Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← h1]; simp [hx]
          | inr i =>
            have hx' : x = ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩ := by
              have := congrArg (splitParity n).symm hsp; rw [Equiv.symm_apply_apply] at this; exact this
            rw [hx'] at hx
            have h1 := congrFun (congrArg Prod.snd hprof) i
            dsimp only [profileOf] at h1
            simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← h1]; simp [hx]
        · intro x1 _ x2 _ h; exact (splitParity n).injective h
        · intro s hs
          cases s with
          | inl i =>
            simp only [Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have h1 := congrFun (congrArg Prod.fst hprof) i
            dsimp only [profileOf] at h1
            rw [← h1] at hs
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 0 := by
              have : ¬ (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1 := by simpa using hs
              omega
            exact ⟨⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩, by simp [hmod], splitParity_two_mul _⟩
          | inr i =>
            simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have h1 := congrFun (congrArg Prod.snd hprof) i
            dsimp only [profileOf] at h1
            rw [← h1] at hs
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 0 := by
              have : ¬ (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := by simpa using hs
              omega
            exact ⟨⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩, by simp [hmod], splitParity_two_mul_add_one _⟩
      rw [hsplit] at htot; exact htot
  -- Rewrite LHS as sum over PathCfg (Le n) × PathCfg (Lo n)
  let F : (Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool)) →
          (Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool)) → ℤ :=
    fun ⟨Se, ce⟩ ⟨So, co⟩ =>
      (-1 : ℤ) ^ (Se.card + So.card) *
        ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
          profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card : ℤ)
  have hlhs : ∑ Se : Finset (Fin (Le n - 1)), ∑ So : Finset (Fin (Lo n - 1)),
      (-1 : ℤ) ^ (toS (Se, So)).card *
        ∑ ce : Fin (Le n) → Bool, ∑ co : Fin (Lo n) → Bool,
          ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card : ℤ) =
      ∑ pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool),
        ∑ po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool), F pe po := by
    simp_rw [hcard_toS, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro Se _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ce _
    rw [Fintype.sum_prod_type]
  rw [hlhs]
  -- Restrict to PathCfg (Le n) and PathCfg (Lo n) since invalid terms vanish
  have hsub1 : ∀ pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool),
      ∑ po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool), F pe po =
        ∑ sco : PathCfg (Lo n), F pe sco.1 := by
    intro pe
    rw [← Fintype.sum_subtype_add_sum_subtype
      (p := fun po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool) =>
        ∀ e ∈ po.1, po.2 ⟨e.val, by omega⟩ = po.2 ⟨e.val + 1, by omega⟩)]
    have h0 : ∑ x : {po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool) //
        ¬ ∀ e ∈ po.1, po.2 ⟨e.val, by omega⟩ = po.2 ⟨e.val + 1, by omega⟩}, F pe x.1 = 0 := by
      apply Finset.sum_eq_zero; intro x _
      dsimp only [F]
      rw [hzero_bad pe.1 x.1.1 pe.2 x.1.2 (Or.inr (Or.inl x.2))]
      simp
    rw [h0, add_zero]
  simp_rw [hsub1]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool) =>
      ∀ e ∈ pe.1, pe.2 ⟨e.val, by omega⟩ = pe.2 ⟨e.val + 1, by omega⟩)]
  have h0e : ∑ x : {pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool) //
      ¬ ∀ e ∈ pe.1, pe.2 ⟨e.val, by omega⟩ = pe.2 ⟨e.val + 1, by omega⟩},
      ∑ sco : PathCfg (Lo n), F x.1 sco.1 = 0 := by
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro sco _
    dsimp only [F]
    rw [hzero_bad x.1.1 sco.1.1 x.1.2 sco.1.2 (Or.inl x.2)]
    simp
  rw [h0e, add_zero]
  apply Finset.sum_congr rfl; intro sce _
  apply Finset.sum_congr rfl; intro sco _
  dsimp only [F]
  split_ifs with hve
  · rw [card_perm_with_profile_and_edges sce sco hve]
    unfold cfgWeight
    push_cast
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  · rw [hzero_bad sce.1.1 sco.1.1 sce.1.2 sco.1.2 (Or.inr (Or.inr hve))]
    simp

abbrev lastColor {k : ℕ} (sc : PathCfg (k + 1)) : Bool :=
  sc.1.2 ⟨k, Nat.lt_succ_self k⟩

def lastEdge {k : ℕ} (sc : PathCfg (k + 1)) : Bool :=
  if h : 0 < k then decide (⟨k - 1, by omega⟩ ∈ sc.1.1) else false


end KP.Paths

namespace KP.Paths
def prefixOf {k : ℕ} : PathCfg (k + 2) → PathCfg (k + 1) := fun sc =>
  ⟨(Finset.univ.filter (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1)) ∈ sc.1.1),
    fun i : Fin (k + 1) => sc.1.2 ⟨i.val, by omega⟩), by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact sc.2 ⟨e.val, by omega⟩ he⟩
def extendCfg {k : ℕ} : PathCfg (k + 1) → Bool → Bool → Option (PathCfg (k + 2)) :=
  fun sc cNew eNew =>
    if hok : eNew = true → cNew = lastColor sc then
      some ⟨(sc.1.1.image (fun e => ⟨e.val, by omega⟩) ∪
              (if eNew then {⟨k, Nat.lt_succ_self k⟩} else ∅),
             fun i : Fin (k + 2) => if h : i.val < k + 1 then sc.1.2 ⟨i.val, h⟩ else cNew), by
        intro e he
        simp only [Finset.mem_union, Finset.mem_image] at he
        rcases he with ⟨e', he', rfl⟩ | he_last
        · simp only [show e'.val < k + 1 by omega, show e'.val + 1 < k + 1 by omega, ↓reduceDIte]
          exact sc.2 e' he'
        · split_ifs at he_last with heN
          · rw [Finset.mem_singleton] at he_last
            subst he_last
            simp only [Nat.lt_succ_self, ↓reduceDIte, lt_irrefl]
            have h := (hok heN).symm
            unfold lastColor at h
            exact h
          · simp at he_last⟩
    else none
-- Key stats of `sc' = extendCfg sc cNew eNew`
lemma hstep_stats {k : ℕ} : ∀ (sc : PathCfg (k + 1)) (cNew eNew : Bool) (sc' : PathCfg (k + 2)),
    extendCfg sc cNew eNew = some sc' →
    lastColor sc' = cNew ∧
    lastEdge sc' = eNew ∧
    cfgVe sc' = cfgVe sc + (if cNew = false then 1 else 0) ∧
    cfgKe sc' = cfgKe sc + (if eNew = true ∧ cNew = false then 1 else 0) ∧
    cfgKo sc' = cfgKo sc + (if eNew = true ∧ cNew = true then 1 else 0) ∧
    cfgWeight sc' = cfgWeight sc *
      (if eNew = false then 1 else if lastEdge sc = false then -2 else -1) := by
  intro sc cNew eNew sc' hext
  unfold extendCfg at hext
  by_cases hok : eNew = true → cNew = lastColor sc
  swap
  · rw [dif_neg hok] at hext; cases hext
  rw [dif_pos hok] at hext
  injection hext with hsc'
  have hlc' : lastColor sc' = cNew := by rw [← hsc']; simp [lastColor]
  have hle' : lastEdge sc' = eNew := by
    rw [← hsc']
    unfold lastEdge
    simp only [Nat.succ_pos, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
    cases eNew
    · simp; intro x _; have := x.isLt; omega
    · simp
  have hve' : cfgVe sc' = cfgVe sc + (if cNew = false then 1 else 0) := by
    rw [← hsc']
    unfold cfgVe
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    · simp [Fin.last]
  have hdisj : Disjoint (sc.1.1.image (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))))
      (if eNew = true then {⟨k, Nat.lt_succ_self k⟩} else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1; obtain ⟨a, _, rfl⟩ := hx1
    split_ifs at hx2
    · rw [Finset.mem_singleton] at hx2; simp [Fin.ext_iff] at hx2; omega
    · simp at hx2
  have hcedges : ∀ b : Bool,
      cfgEdges sc' b =
      (cfgEdges sc b).image (fun e => ⟨e.val, by omega⟩) ∪
        (if eNew = true ∧ cNew = b then {⟨k, Nat.lt_succ_self k⟩} else ∅) := by
    intro b
    rw [← hsc']
    ext e
    simp only [cfgEdges, Finset.mem_filter, Finset.mem_union, Finset.mem_image, beq_iff_eq]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩ | hlast, hcb⟩
      · left
        simp only [show a.val < k + 1 by omega, ↓reduceDIte] at hcb
        exact ⟨a, ⟨ha, hcb⟩, rfl⟩
      · right
        split_ifs at hlast with heN
        · rw [Finset.mem_singleton] at hlast; subst hlast
          simp only [Nat.lt_succ_self, ↓reduceDIte] at hcb
          have hcb' : cNew = b := by rw [hok heN]; exact hcb
          simp [heN, hcb']
        · simp at hlast
    · rintro (⟨a, ⟨ha, hcb⟩, rfl⟩ | hlast)
      · exact ⟨Or.inl ⟨a, ha, rfl⟩, by simp [show a.val < k + 1 by omega, hcb]⟩
      · split_ifs at hlast with hcond
        · rw [Finset.mem_singleton] at hlast; subst hlast
          refine ⟨Or.inr (by simp [hcond.1]), ?_⟩
          dsimp only
          simp only [Nat.lt_succ_self, ↓reduceDIte]
          have hcb : lastColor sc = b := by rw [← hok hcond.1, hcond.2]
          exact hcb
        · simp at hlast
  have hke' : cfgKe sc' = cfgKe sc + (if eNew = true ∧ cNew = false then 1 else 0) := by
    unfold cfgKe
    rw [hcedges false, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
    · split_ifs <;> simp
    · exact hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
        (by split_ifs <;> simp_all)
  have hko' : cfgKo sc' = cfgKo sc + (if eNew = true ∧ cNew = true then 1 else 0) := by
    unfold cfgKo
    rw [hcedges true, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
    · split_ifs <;> simp
    · exact hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
        (by split_ifs <;> simp_all)
  have hruns_b : ∀ b : Bool,
      cfgRuns sc' b =
      cfgRuns sc b + (if eNew = true ∧ cNew = b ∧ lastEdge sc = false then 1 else 0) := by
    intro b
    unfold cfgRuns
    rw [hcedges b, ← hsc']
    dsimp only
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · congr 1
      · rw [← Finset.card_image_of_injective
          (f := fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))) _
          (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
        apply congrArg Finset.card
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hcond⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rcases hcond with h0 | hnot
          · exact Or.inl h0
          · right; intro hlt hm
            exact (hnot (by omega)).1 ⟨⟨a.val - 1, hlt⟩, hm, rfl⟩
        · rintro ⟨a, ⟨ha, hcond⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rcases hcond with h0 | hnot
          · exact Or.inl h0
          · right; intro hlt
            refine ⟨?_, ?_⟩
            · rintro ⟨a', ha', haeq⟩
              have : a' = ⟨a.val - 1, by omega⟩ := Fin.ext (by simpa [Fin.ext_iff] using haeq)
              exact hnot (by omega) (this ▸ ha')
            · split_ifs
              · rw [Finset.mem_singleton]; intro heq; simp [Fin.ext_iff] at heq; omega
              · simp
      · by_cases hcond : eNew = true ∧ cNew = b
        · simp only [hcond, and_self, ↓reduceIte, true_and, Finset.filter_singleton]
          have hle_iff : (k = 0 ∨ ∀ h : k - 1 < k + 2 - 1,
              (⟨k - 1, h⟩ : Fin (k + 2 - 1)) ∉ sc.1.1.image (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))) ∪
                {⟨k, Nat.lt_succ_self k⟩}) ↔ lastEdge sc = false := by
            unfold lastEdge
            by_cases hk0 : k = 0
            · subst hk0; simp
            · simp only [hk0, false_or, show 0 < k by omega, ↓reduceDIte, decide_eq_false_iff_not,
                Finset.mem_union, Finset.mem_image, not_or]
              constructor
              · intro h hm
                exact (h (by omega)).1 ⟨⟨k - 1, by omega⟩, hm, rfl⟩
              · intro hnot _
                refine ⟨?_, ?_⟩
                · rintro ⟨a', ha', haeq⟩
                  have : a' = ⟨k - 1, by omega⟩ := Fin.ext (by simpa [Fin.ext_iff] using haeq)
                  exact hnot (this ▸ ha')
                · rw [Finset.mem_singleton]; intro heq; simp [Fin.ext_iff] at heq; omega
          split_ifs with hp hl hl
          · simp
          · exact absurd (hle_iff.mp hp) hl
          · exact absurd (hle_iff.mpr hl) hp
          · simp
        · have hcond' : ¬ (eNew = true ∧ cNew = b ∧ lastEdge sc = false) := fun h => hcond ⟨h.1, h.2.1⟩
          simp [hcond, hcond']
    · exact (hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
        (by split_ifs <;> simp_all)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hw' : cfgWeight sc' = cfgWeight sc *
      (if eNew = false then 1 else if lastEdge sc = false then -2 else -1) := by
    have hcard_u : sc'.1.1.card = sc.1.1.card + (if eNew = true then 1 else 0) := by
      rw [← hsc']
      dsimp only
      rw [Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
      · split_ifs <;> simp
      · exact hdisj
    unfold cfgWeight
    rw [hruns_b false, hruns_b true, hcard_u]
    cases eNew <;> cases cNew <;> cases hle : lastEdge sc <;> simp [pow_add] <;> ring
  exact ⟨hlc', hle', hve', hke', hko', hw'⟩
-- Express each bucket at k+1 as a sum over PathCfg (k+1) using extendCfg!
lemma hbucket_eq {R : Type*} [AddCommMonoid R] (k : ℕ) (wt : PathCfg (k+2) → R) :
    ∀ (lc le_ : Bool),
    (∑ sc : PathCfg (k+2), if lastColor sc = lc ∧ lastEdge sc = le_ then wt sc else 0) =
      ∑ sc : PathCfg (k + 1),
        match extendCfg sc lc le_ with
        | some sc' => wt sc'
        | none => 0 := by
  intro lc le_
  rw [← Finset.sum_filter]
  have hfilt_eq : ∑ sc : PathCfg (k + 1),
      (match extendCfg sc lc le_ with
      | some sc' => wt sc'
      | none => 0) =
      ∑ sc ∈ Finset.univ.filter (fun sc : PathCfg (k + 1) =>
        ∃ sc', extendCfg sc lc le_ = some sc'),
        match extendCfg sc lc le_ with
        | some sc' => wt sc'
        | none => 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro sc _
    cases hext : extendCfg sc lc le_ with
    | none => simp
    | some sc' => simp
  rw [hfilt_eq]
  symm
  apply Finset.sum_bij (fun sc hsc =>
    (extendCfg sc lc le_).get (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc
      obtain ⟨sc', hsc'⟩ := hsc; simp [hsc']))
  · intro sc hsc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc ⊢
    obtain ⟨sc', hsc'⟩ := hsc
    have hget : (extendCfg sc lc le_).get (by rw [hsc']; rfl) = sc' := by simp [hsc']
    rw [hget]
    have hs := hstep_stats sc lc le_ sc' hsc'
    exact ⟨hs.1, hs.2.1⟩
  · intro sc1 hsc1 sc2 hsc2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc1 hsc2
    obtain ⟨sc1', h1⟩ := hsc1
    obtain ⟨sc2', h2⟩ := hsc2
    have hsc_eq : sc1' = sc2' := by simpa [h1, h2] using heq
    subst hsc_eq
    -- prefixOf recovers sc from sc'
    have hpre : ∀ sc, extendCfg sc lc le_ = some sc1' → prefixOf sc1' = sc := by
      intro sc hext
      unfold extendCfg at hext
      by_cases hok : le_ = true → lc = lastColor sc
      · rw [dif_pos hok] at hext; injection hext with hsc'; subst hsc'
        apply Subtype.ext; apply Prod.ext
        · ext e
          simp only [prefixOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro (⟨a, ha, haeq⟩ | hlast)
            · have : a = e := Fin.ext (by simpa [Fin.ext_iff] using haeq); rwa [← this]
            · split_ifs at hlast
              · rw [Finset.mem_singleton] at hlast; simp [Fin.ext_iff] at hlast; omega
              · simp at hlast
          · intro he; exact Or.inl ⟨e, he, rfl⟩
        · ext i; simp [prefixOf]; intro h; omega
      · rw [dif_neg hok] at hext; cases hext
    rw [← hpre sc1 h1, hpre sc2 h2]
  · intro sc' hsc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc'
    obtain ⟨hlc', hle'⟩ := hsc'
    let sc := prefixOf sc'
    have hok : le_ = true → lc = lastColor sc := by
      intro hleT
      rw [← hle'] at hleT
      unfold lastEdge at hleT
      simp only [Nat.succ_pos, ↓reduceDIte, decide_eq_true_eq] at hleT
      have := sc'.2 ⟨k, Nat.lt_succ_self k⟩ hleT
      rw [← hlc']; exact this.symm
    have hext : extendCfg sc lc le_ = some sc' := by
      unfold extendCfg
      rw [dif_pos hok]
      congr 1; apply Subtype.ext; apply Prod.ext
      · ext e
        simp only [Finset.mem_union, Finset.mem_image, sc, prefixOf, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases hek : e.val < k
        · constructor
          · rintro (⟨a, ha, haeq⟩ | hlast)
            · rw [← haeq]; exact ha
            · split_ifs at hlast
              · rw [Finset.mem_singleton] at hlast; simp [Fin.ext_iff] at hlast; omega
              · simp at hlast
          · intro he
            exact Or.inl ⟨⟨e.val, hek⟩, he, Fin.ext rfl⟩
        · have he_eq : e = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := e.isLt; omega)
          subst he_eq
          constructor
          · rintro (⟨a, _, ha⟩ | hlast)
            · simp [Fin.ext_iff] at ha; omega
            · split_ifs at hlast with hleT
              · rw [← hle'] at hleT
                unfold lastEdge at hleT
                simpa [Nat.succ_pos] using hleT
              · simp at hlast
          · intro hm
            right
            have hleT : le_ = true := by
              rw [← hle']; unfold lastEdge; simpa [Nat.succ_pos] using hm
            simp [hleT]
      · ext i
        by_cases hi : i.val < k + 1
        · dsimp only [prefixOf]; rw [dif_pos hi]; rfl
        · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
          subst hi_eq; simp [← hlc', lastColor]
    refine ⟨sc, ?_, by simp [hext]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨sc', hext⟩
  · intro sc hsc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc
    obtain ⟨sc', hsc'⟩ := hsc
    simp [hsc']

end KP.Paths

/-! ## Cubic recursion for the two-colour path polynomials -/

namespace KP.Paths
open Finset
variable {R : Type*} [CommRing R] {L : ℕ}

lemma verts (sc : PathCfg L) : cfgVe sc ≤ L := by
  unfold cfgVe
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

lemma bothColors (sc : PathCfg L) :
    (univ.filter fun i => sc.1.2 i = true).card = L-cfgVe sc := by
  have h := Finset.card_filter_add_card_filter_not (s:=univ) (fun i => sc.1.2 i = false)
  simp only [Finset.card_univ,Fintype.card_fin,Bool.not_eq_false] at h
  unfold cfgVe
  simp only [Bool.not_eq_true']
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact h)

lemma edgeBound (sc : PathCfg L) (b : Bool) :
    (cfgEdges sc b).card ≤ (univ.filter fun i => sc.1.2 i = b).card := by
  apply Finset.card_le_card_of_injOn (fun e => (⟨e.val,by omega⟩ : Fin L))
  · intro i hi
    simp only [Finset.mem_coe,cfgEdges,Finset.mem_filter] at hi ⊢
    exact ⟨mem_univ _,beq_iff_eq.mp hi.2⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (fun x : Fin L => x.val) h)

lemma boundE (sc : PathCfg L) : cfgKe sc ≤ cfgVe sc := by
  simpa [cfgKe,cfgVe] using edgeBound sc false
lemma boundO (sc : PathCfg L) : cfgKo sc ≤ L-cfgVe sc := by
  rw [← bothColors]
  exact edgeBound _ _

variable (a b x y : R)
def atom (sc : PathCfg L) :=
  (cfgWeight sc : R) * a ^ cfgVe sc * b ^ (L-cfgVe sc) *
    x ^ (cfgVe sc-cfgKe sc) * y ^ (L-cfgVe sc-cfgKo sc)

def ph (n : ℕ) := ∑ sc : PathCfg n, atom a b x y sc
def cell (n : ℕ) (c e : Bool) := ∑ sc : PathCfg (n+1),
  if lastColor sc = c ∧ lastEdge sc = e then atom a b x y sc else 0

lemma cell_sum (n : ℕ) :
    ph a b x y (n+1) =
    cell a b x y n false false + cell a b x y n false true +
    cell a b x y n true false + cell a b x y n true true := by
  unfold cell ph
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro sc _
  cases lastColor sc <;> cases lastEdge sc <;> simp

def move (k : ℕ) (sc : PathCfg (k+1)) (c e : Bool) :=
  match extendCfg sc c e with
  | some sc' => atom a b x y sc'
  | none => 0

lemma move0 (k : ℕ) (sc : PathCfg (k+1)) (c : Bool) :
    move a b x y k sc c false =
      (if c then b*y else a*x) * atom a b x y sc := by
  have h : ∃ t, extendCfg sc c false = some t := by simp [extendCfg]
  obtain ⟨t, ht⟩ := h
  have h0 := verts sc
  have h1 := boundE sc
  have h2 := boundO sc
  obtain ⟨_,_,hv,he,ho,hw⟩ := hstep_stats sc c false t ht
  unfold move
  rw [ht]
  change atom a b x y t = _
  unfold atom
  rw [hv,he,ho,hw]
  cases c
  · simp only [Bool.false_eq_true,↓reduceIte,false_and,Nat.add_zero,mul_one]
    rw [show k+2-(cfgVe sc+1)=k+1-cfgVe sc by omega,
      show cfgVe sc+1-cfgKe sc=cfgVe sc-cfgKe sc+1 by omega,pow_succ,pow_succ]
    ring
  · simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,false_and,Nat.add_zero,mul_one]
    rw [show k+2-cfgVe sc=k+1-cfgVe sc+1 by omega,
      show k+1-cfgVe sc+1-cfgKo sc=k+1-cfgVe sc-cfgKo sc+1 by omega,pow_succ,pow_succ]
    ring

lemma move1 (k : ℕ) (sc : PathCfg (k+1)) (c : Bool) :
    move a b x y k sc c true =
    (if c then b else a) *
      (-2 * (if lastColor sc = c ∧ lastEdge sc = false then atom a b x y sc else 0) -
      (if lastColor sc = c ∧ lastEdge sc = true then atom a b x y sc else 0)) := by
  by_cases hc : lastColor sc = c
  swap
  · simp [move,extendCfg,hc,Ne.symm hc]
  have h : ∃ t, extendCfg sc c true = some t := by simp [extendCfg,hc]
  obtain ⟨t, ht⟩ := h
  have h0 := verts sc
  obtain ⟨_,_,hv,he,ho,hw⟩ := hstep_stats sc c true t ht
  unfold move
  rw [ht]
  change atom a b x y t = _
  unfold atom
  rw [hv,he,ho,hw,hc]
  cases c
  · simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,true_and,Nat.add_zero]
    rw [show k+2-(cfgVe sc+1)=k+1-cfgVe sc by omega,Nat.add_sub_add_right,pow_succ]
    cases lastEdge sc <;> simp <;> ring
  · simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,true_and,Nat.add_zero]
    rw [show k+2-cfgVe sc=k+1-cfgVe sc+1 by omega,Nat.add_sub_add_right,pow_succ]
    cases lastEdge sc <;> simp <;> ring

lemma cell0 (k : ℕ) (c : Bool) :
    cell a b x y (k+1) c false = (if c then b*y else a*x) * ph a b x y (k+1) := by
  rw [cell,hbucket_eq,ph,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun sc _ => move0 _ _ _ _ k sc c)
lemma cell1 (k : ℕ) (c : Bool) :
    cell a b x y (k+1) c true =
      (if c then b else a) * (-2*cell a b x y k c false - cell a b x y k c true) := by
  rw [cell,hbucket_eq,cell,cell,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun sc _ => move1 _ _ _ _ k sc c)
end KP.Paths
namespace KP.Paths
variable {R : Type*} [CommRing R] (a b x y : R)

lemma ph0 : ph a b x y 0 = 1 := by
  let sc0 : PathCfg 0 := ⟨(∅, Fin.elim0), by simp⟩
  have huniv : (Finset.univ : Finset (PathCfg 0)) = {sc0} := by
    ext sc; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext; apply Prod.ext
    · ext e; exact Fin.elim0 e
    · ext i; exact Fin.elim0 i
  unfold ph atom; rw [huniv, Finset.sum_singleton]
  have hve : cfgVe sc0 = 0 := by simp [cfgVe, sc0]
  have hke : cfgKe sc0 = 0 := by simp [cfgKe, cfgEdges, sc0]
  have hko : cfgKo sc0 = 0 := by simp [cfgKo, cfgEdges, sc0]
  have hw : cfgWeight sc0 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc0]

  simp [hve,hke,hko,hw]

lemma cell_init (c e : Bool) :
    cell a b x y 0 c e = if e then 0 else if c then b*y else a*x := by
  classical
  -- PathCfg 1 has exactly 2 elements: c 0 = false and c 0 = true, with S = ∅
  let sc0 : PathCfg 1 := ⟨(∅, fun _ => false), by simp⟩
  let sc1 : PathCfg 1 := ⟨(∅, fun _ => true), by simp⟩
  have huniv : (Finset.univ : Finset (PathCfg 1)) = {sc0, sc1} := by
    ext sc
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hS : sc.1.1 = ∅ := by ext e; exact Fin.elim0 e
    cases hc : sc.1.2 0
    · left; apply Subtype.ext; apply Prod.ext hS; ext i; fin_cases i; exact hc
    · right; apply Subtype.ext; apply Prod.ext hS; ext i; fin_cases i; exact hc
  have hne : sc0 ≠ sc1 := by
    intro h; have := congrFun (congrArg (fun x => x.1.2) h) 0; simp [sc0, sc1] at this
  have hve0 : cfgVe sc0 = 1 := by decide
  have hve1 : cfgVe sc1 = 0 := by decide
  have hke0 : cfgKe sc0 = 0 := by simp [cfgKe, cfgEdges, sc0]
  have hke1 : cfgKe sc1 = 0 := by simp [cfgKe, cfgEdges, sc1]
  have hko0 : cfgKo sc0 = 0 := by simp [cfgKo, cfgEdges, sc0]
  have hko1 : cfgKo sc1 = 0 := by simp [cfgKo, cfgEdges, sc1]
  have hw0 : cfgWeight sc0 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc0]
  have hw1 : cfgWeight sc1 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc1]
  have hlc0 : lastColor sc0 = false := rfl
  have hlc1 : lastColor sc1 = true := rfl
  have hle0 : lastEdge sc0 = false := rfl
  have hle1 : lastEdge sc1 = false := rfl

  rw [cell,huniv,Finset.sum_pair hne]
  cases c <;> cases e <;> simp [atom,hve0,hve1,hke0,hke1,hko0,hko1,hw0,hw1,hlc0,hlc1,hle0,hle1]

lemma cell_f (k : ℕ) : cell a b x y k false false = a*x*ph a b x y k := by
  cases k
  · rw [cell_init,ph0,mul_one]; rfl
  · exact cell0 _ _ _ _ _ _
lemma cell_t (k : ℕ) : cell a b x y k true false = b*y*ph a b x y k := by
  cases k
  · rw [cell_init,ph0,mul_one]; rfl
  · exact cell0 _ _ _ _ _ _

def cT := a*x+b*y
def cA := cT a b x y - a - b
def cB := a*b*(x+y-1)-a^2*x-b^2*y
def cD := -(a*b*cT a b x y)

lemma unfoldH (k : ℕ) : ph a b x y (k+1) = cT a b x y * ph a b x y k +
    cell a b x y k false true + cell a b x y k true true := by
  rw [cell_sum,cell_f,cell_t,cT]; ring

lemma step_f (k : ℕ) : cell a b x y (k+1) false true =
    a * (-2*(a*x*ph a b x y k)-cell a b x y k false true) := by
  rw [cell1,cell_f]; rfl
lemma step_t (k : ℕ) : cell a b x y (k+1) true true =
    b * (-2*(b*y*ph a b x y k)-cell a b x y k true true) := by
  rw [cell1,cell_t]; rfl

lemma ph1 : ph a b x y 1 = cT a b x y := by
  rw [unfoldH _ _ _ _ 0,ph0,cell_init,cell_init]
  simp
lemma ph2 : ph a b x y 2 = cA a b x y * cT a b x y + cB a b x y + a*b := by
  rw [unfoldH _ _ _ _ 1,step_f _ _ _ _ 0,step_t _ _ _ _ 0,ph0,ph1,cell_init,cell_init]
  simp only [↓reduceIte,cA,cT,cB]
  ring

lemma ph3 (k : ℕ) : ph a b x y (k+3) = cA a b x y * ph a b x y (k+2) +
    cB a b x y * ph a b x y (k+1) + cD a b x y * ph a b x y k := by
  rw [unfoldH _ _ _ _ (k+2), unfoldH _ _ _ _ (k+1),
    step_f _ _ _ _ (k+1),step_t _ _ _ _ (k+1),
    step_f _ _ _ _ k,step_t _ _ _ _ k,unfoldH _ _ _ _ k,cA,cB,cD,cT]
  ring
end KP.Paths

/-! ## Recovering the counts by parity and factorial moments -/

namespace KP.Paths
variable {L : ℕ}
def swapCfg (sc : PathCfg L) : PathCfg L :=
  ⟨(sc.1.1,fun i => !sc.1.2 i),by
    intro e he
    exact congrArg Bool.not (sc.2 e he)⟩

lemma swapTwice (sc : PathCfg L) : swapCfg (swapCfg sc) = sc := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i
  exact Bool.not_not _

def swapPerm (L : ℕ) : Equiv.Perm (PathCfg L) :=
  ⟨swapCfg,swapCfg,swapTwice,swapTwice⟩

lemma swapVe (sc : PathCfg L) : cfgVe (swapCfg sc) = L-cfgVe sc := by
  rw [← bothColors]
  simp [cfgVe,swapCfg]

lemma swapEdges (sc : PathCfg L) (b : Bool) : cfgEdges (swapCfg sc) b = cfgEdges sc (!b) := by
  ext e
  cases b <;> simp [cfgEdges,swapCfg]

lemma swapRuns (sc : PathCfg L) (b : Bool) : cfgRuns (swapCfg sc) b = cfgRuns sc (!b) := by
  unfold cfgRuns
  rw [swapEdges]
  rfl

lemma swapWeight (sc : PathCfg L) : cfgWeight (swapCfg sc) = cfgWeight sc := by
  unfold cfgWeight
  rw [swapRuns,swapRuns,add_comm]
  rfl
end KP.Paths

namespace KP.Moments
open Paths HahnSeries
noncomputable section
variable {L : ℕ}
def pq : Z := intoZ q0
def piq : Z := intoZ (single (-1 : ℤ) 1)
def pu : Z := Polynomial.X
def pv : Z := Polynomial.C Polynomial.X
def weight (sc : PathCfg L) := atom pq piq pu pv sc
def f := ph pq piq pu pv

lemma pq_piq : pq * piq = 1 := by
  rw [pq,piq,← map_mul,q0,tm,single_mul_single,show (1:ℤ)+ -1=0 by decide,mul_one]
  exact map_one _

def qm (j : ℤ) : Z := intoZ (single j 1)
lemma qm_add (a b : ℤ) : qm a * qm b = qm (a+b) := by
  rw [qm,qm,← map_mul,single_mul_single,mul_one]
  rfl
lemma qm_pow (a : ℤ) (b : ℕ) : qm a ^ b = qm ((b:ℤ)*a) := by
  rw [qm,← map_pow,single_pow,one_pow,nsmul_eq_mul]; rfl

lemma weight_eq (sc : PathCfg L) :
    weight sc = (cfgWeight sc : Z) * qm (2*(cfgVe sc:ℤ)-L) *
      pu^(cfgVe sc-cfgKe sc) * pv^(L-cfgVe sc-cfgKo sc) := by
  unfold weight atom
  have h := verts sc
  rw [mul_assoc _ (pq^_),show pq=qm 1 from rfl,show piq=qm (-1) from rfl,qm_pow,qm_pow,qm_add,
    show (cfgVe sc:ℤ)*1+↑(L-cfgVe sc)*(-1)=2*(cfgVe sc:ℤ)-L by omega]

def traceQ : Z →+ ℚ := (ct ℚ).comp both
lemma ct_nat (x : Q) (n : ℕ) : ct ℚ (x * n) = ct ℚ x * n := by
  rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,mul_comm]
lemma gcast {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : ℤ) :
    f z = z := map_intCast f z
lemma trace_mono (c : ℤ) (j : ℤ) (m n : ℕ) :
    traceQ ((c:Z) * qm j * pu^m * pv^n) =
      if j=0 then (c:ℚ) * m.factorial * n.factorial else 0 := by
  have h : (c:Z) * qm j * pu^m * pv^n =
      Polynomial.C (Polynomial.C (single j (c:ℚ)) * Polynomial.X ^ n) * Polynomial.X ^ m := by
    rw [qm,pu,pv,← gcast (R:=Q) (S:=Z) intoZ c,← map_mul]
    have e : (c:Q) * single j 1 = single j (c:ℚ) := by
      rw [← map_intCast (C : ℚ →+* Q),C_apply,single_mul_single,zero_add,mul_one]
    rw [e,intoZ,RingHom.comp_apply,map_mul,map_pow]
    ring
  rw [h]
  change ct ℚ (fact Q (fact Y _)) = _
  rw [fact_mul_X_pow,← map_natCast (Polynomial.C : Q →+* Y),mul_comm,fact_C_mul,
    fact_mul_X_pow,mul_comm (m.factorial:Q),ct_nat,ct_nat]
  have h' : ct ℚ (single j (c:ℚ)) = if j=0 then (c:ℚ) else 0 := by
    change (single j (c:ℚ)).coeff 0 = _
    simp [coeff_single,eq_comm]
  rw [h']
  split <;> ring
end
end KP.Moments

namespace KP.Moments
open Paths HahnSeries OMA.S_oeis_a110128
noncomputable section
variable {L M : ℕ}

lemma gmcast {R : Type*} [CommRing R] (a b : ℤ) : ((a*b:ℤ):R)=(a:R)*b := Int.cast_mul _ _
lemma monomialAlg {R : Type*} [CommRing R] (t x y a b i j e f : R) :
    t * (x*a*i*e) * (y*b*j*f) = x*y*(t*a*b)*(i*j)*(e*f) := by ring
lemma tracePair (j : ℤ) (p : PathCfg L) (r : PathCfg M) :
    traceQ (qm j * weight p * weight r) =
    if j+(2*(cfgVe p:ℤ)-L)+(2*(cfgVe r:ℤ)-M) = 0 then
      ((cfgWeight p*cfgWeight r : ℤ) : ℚ) *
      (cfgVe p-cfgKe p+(cfgVe r-cfgKe r)).factorial *
      (L-cfgVe p-cfgKo p+(M-cfgVe r-cfgKo r)).factorial else 0 := by
  rw [weight_eq,weight_eq,←trace_mono (cfgWeight p*cfgWeight r)
    (j+(2*(cfgVe p:ℤ)-L)+(2*(cfgVe r:ℤ)-M))]
  rw [←qm_add,←qm_add,_root_.pow_add,_root_.pow_add,gmcast (R:=Z)]
  exact congrArg traceQ (monomialAlg (R:=Z) _ _ _ _ _ _ _ _ _)

lemma traceShift (p : PathCfg L) (r : PathCfg M) :
    traceQ (qm ((L:ℤ)-M) * weight (swapCfg p) * weight (swapCfg r)) =
      traceQ (qm ((M:ℤ)-L) * weight p * weight r) := by
  have hp := verts p
  have hr := verts r
  rw [tracePair,tracePair,swapWeight,swapWeight,swapVe,swapVe]
  simp only [cfgKe,cfgKo,swapEdges,Bool.not_true,Bool.not_false]
  rw [Nat.sub_sub_self hp,Nat.sub_sub_self hr]
  split_ifs
  · ring
  · omega
  · omega
  · rfl

lemma traceExpand (j : ℤ) (L M : ℕ) :
    traceQ (qm j * f L * f M) =
      ∑ p : PathCfg L, ∑ r : PathCfg M, traceQ (qm j * weight p * weight r) := by
  unfold f ph weight
  rw [Finset.mul_sum _ _ (qm j),Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum,map_sum]

lemma traceForward (n : ℕ) (p : PathCfg (Le n)) (r : PathCfg (Lo n)) :
    traceQ (qm ((Lo n:ℤ)-Le n) * weight p * weight r) =
      ((if cfgVe p + cfgVe r = Le n then
        cfgWeight p * cfgWeight r *
          ((Le n - (cfgKe p + cfgKe r)).factorial : ℤ) *
          ((Lo n - (cfgKo p + cfgKo r)).factorial : ℤ)
      else 0 : ℤ) : ℚ) := by
  have hp := verts p
  have hr := verts r
  have ep := boundE p
  have er := boundE r
  have op := boundO p
  have or' := boundO r
  rw [tracePair]
  split_ifs
  · rw [show cfgVe p-cfgKe p+(cfgVe r-cfgKe r)=Le n-(cfgKe p+cfgKe r) by omega,
      show Le n-cfgVe p-cfgKo p+(Lo n-cfgVe r-cfgKo r)=Lo n-(cfgKo p+cfgKo r) by omega]
    push_cast
    rfl
  · omega
  · omega
  · simp

lemma traceF (n : ℕ) :
    traceQ (qm ((Lo n:ℤ)-Le n) * f (Le n) * f (Lo n)) = (a n:ℚ) := by
  rw [show (a n:ℚ)=((a n:ℤ):ℚ) by simp,a_eq_path_sum]
  rw [traceExpand,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl (fun r _ => traceForward n p r)

lemma traceB (n : ℕ) :
    traceQ (qm ((Le n:ℤ)-Lo n) * f (Le n) * f (Lo n)) = (a n:ℚ) := by
  rw [← traceF]
  rw [traceExpand,traceExpand]
  symm
  apply Fintype.sum_equiv (swapPerm _)
  intro p
  apply Fintype.sum_equiv (swapPerm _)
  intro r
  exact (traceShift p r).symm
end
end KP.Moments

/-! ## Symmetric-square system for the generating function -/

namespace KP.Box
/- The symmetric square of the three-term path recursion: data for
a 2×2 linear system after eliminating the offset-two series. -/
def cP := q^2*u+v
def cA := cP-q^2-1
def cB := q^2*(u+v-1)-q^4*u-v
def cD := -cP
def cR := cA*cP+cB+q^2
def t := s^2

def m00 := q^4-t*q^2*cA^2-t^2*cB^2-t^3*q^2*cD^2-2*cA*cD*t^3*cB
def m01 := -(2*cA*cB*t^2+2*cA*cD*t^3*(cA+t*cD)+2*cB*cD*t^3)
def m10 := -(q^2*cA+t^2*cD*cB)
def m11 := q^2-t*cB-t^2*cD*(cA+t*cD)
def b0 := q^4+t*q^2*cP^2+t^2*cR^2-t*q^2*cA^2-t^2*cA^2*cP^2-
  t^2*cB^2-2*cA*cB*t^2*cP+2*cA*cD*t^3*q^2
def b1 := q^2*cP+t*cR*cP-q^2*cA-t*cA*cP^2-t*cB*cP+t^2*cD*q^2
def det := m00*m11-m01*m10
def r0 := b0*m11-b1*m01
def r1 := m00*b1-m10*b0

open Moments
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma detL : E.check det (base * L.subst negG) = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma detR : E.check det (base.subst negG * L) = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma initCheck : E.check (line dc0*(2*q^2*r0+s*(q^2+1)*r1))
    (q^2*(raw * L.subst negG + raw.subst negG * L)) = true := by decide +kernel
end KP.Box

namespace KP.Moments
open HahnSeries
noncomputable section
variable {R : Type*} [CommRing R]

def evenS (a : ℕ → R) : LS R := HahnSeries.ofSuppBddBelow
    (fun i : ℤ => if 0 ≤ i ∧ i%2 = 0 then a (i.toNat / 2) else 0) (by
      refine ⟨0,fun x h => ?_⟩
      by_contra z
      exact h (if_neg (fun k => z k.1)))

lemma even_coeff (a : ℕ → R) (i : ℤ) :
    (evenS a).coeff i = if 0 ≤ i ∧ i%2 = 0 then a (i.toNat / 2) else 0 := rfl

lemma even_even (a : ℕ → R) (i : ℕ) : (evenS a).coeff (2*i) = a i := by
  rw [even_coeff,if_pos (by omega),show (2*(i:ℤ)).toNat/2=i by omega]

lemma even_odd (a : ℕ → R) (i : ℕ) : (evenS a).coeff (2*i+1) = 0 := by
  rw [even_coeff,if_neg (by omega)]

lemma prod_add (a b : ℕ → R) :
    evenS (fun i => a i + b i) = evenS a + evenS b := by
  ext n
  rw [coeff_add,even_coeff,even_coeff,even_coeff]
  split <;> simp

lemma prod_scale (x : R) (a : ℕ → R) :
    evenS (fun i => x*a i) = C x * evenS a := by
  ext n
  rw [C_apply,coeff_single_mul,sub_zero,even_coeff,even_coeff]
  split <;> simp

lemma prod_shift (a : ℕ → R) :
    evenS a - C (a 0) = tm R ^ 2 * evenS (fun i => a (i+1)) := by
  rw [tm,single_pow,one_pow,show (2:ℕ) • (1:ℤ) = 2 by decide]
  ext n
  rw [coeff_sub,C_apply,coeff_single_mul,one_mul,even_coeff,even_coeff]
  by_cases h0 : n = 0
  · simp [h0]
  rw [coeff_single_of_ne h0,sub_zero]
  split_ifs <;> first | rfl | omega | congr 1; omega

def pairS (a b : ℕ → R) := evenS (fun i => a i*b i)

lemma pairStep (q : R) (a b c d : ℕ → R)
    (ha : ∀ i, q*a (i+1) = c i) (hb : ∀ i, q*b (i+1) = d i) :
    C q ^ 2 * (pairS a b - C (a 0)*C (b 0)) = tm R ^ 2 * pairS c d := by
  rw [pairS,← map_mul,prod_shift,← map_pow,mul_left_comm,← prod_scale]
  congr 2
  funext i
  rw [← ha i,← hb i]; ring

lemma pairL (a b c : ℕ → R) (x y z : R) :
    pairS a (fun i => x*c i + y*b i + z*a i) =
      C x * pairS a c + C y * pairS a b + C z * pairS a a := by
  unfold pairS
  rw [← prod_scale,← prod_scale,← prod_scale,← prod_add,← prod_add]
  congr 1
  funext i
  ring

lemma pairM (a b c : ℕ → R) (x y z : R) :
    pairS b (fun i => x*c i + y*b i + z*a i) =
      C x * pairS b c + C y * pairS b b + C z * pairS a b := by
  unfold pairS
  rw [← prod_scale,← prod_scale,← prod_scale,← prod_add,← prod_add]
  congr 1
  funext i
  ring

lemma pairR (a b c : ℕ → R) (x y z : R) :
    pairS c (fun i => x*c i + y*b i + z*a i) =
      C x * pairS c c + C y * pairS b c + C z * pairS a c := by
  unfold pairS
  rw [← prod_scale,← prod_scale,← prod_scale,← prod_add,← prod_add]
  congr 1
  funext i
  ring

lemma pairSquare (a b c : ℕ → R) (x y z : R) :
    pairS (fun i => x*c i + y*b i + z*a i) (fun i => x*c i + y*b i + z*a i) =
      C x ^ 2 * pairS c c + C y ^ 2 * pairS b b + C z ^ 2 * pairS a a +
      2*C x*C y*pairS b c + 2*C x*C z*pairS a c + 2*C y*C z*pairS a b := by
  unfold pairS
  have h : (2:LS R) = C (2:R) := (map_ofNat _ _).symm
  simp only [h,← map_pow,← map_mul,← prod_scale,← prod_add]
  congr 1
  funext i
  ring
end
end KP.Moments

namespace KP.Moments
variable {R : Type*} [CommRing R]
structure Squares (q t P A B D H u v w x y z : R) : Prop where
  h00 : q^2*(u-1)=t*x
  h01 : q^2*(v-P)=t*y
  h02 : q^2*(w-H)=t*(A*y+B*x+q^2*D*v)
  h11 : q^2*(x-P^2)=t*z
  h12 : q^2*(y-P*H)=t*(A*z+B*y+q^2*D*w)
  h22 : q^2*(z-H^2)=t*(A^2*z+B^2*x+(q^2*D)^2*u+2*A*B*y+2*A*(q^2*D)*w+2*B*(q^2*D)*v)

variable {q t P A B D H u v w x y z : R}
lemma Squares.rec2 (h : Squares q t P A B D H u v w x y z)
    (hq : IsUnit q) (hh : H=A*P+B+q^2) :
    w=B*u+(A+t*D)*v+q^2 := by
  apply cancelU (hq.pow 2)
  linear_combination h.h02-A*h.h01-B*h.h00+q^2*hh

lemma Squares.rec1 (h : Squares q t P A B D H u v w x y z)
    (hq : IsUnit q) (hh : H=A*P+B+q^2) :
    -(q^2*A+t^2*D*B)*u + (q^2-t*B-t^2*D*(A+t*D))*v =
      q^2*P+t*H*P-q^2*A-t*A*P^2-t*B*P+t^2*D*q^2 := by
  apply cancelU (hq.pow 2)
  linear_combination t*h.h12 + (q^2-t*B)*h.h01 - A*t*h.h11 - q^2*A*h.h00 +
    q^2*t^2*D*h.rec2 hq hh

lemma Squares.rec0 (h : Squares q t P A B D H u v w x y z)
    (hq : IsUnit q) (hh : H=A*P+B+q^2) :
    (q^4-t*q^2*A^2-t^2*B^2-t^3*q^2*D^2-2*A*D*t^3*B)*u +
    (-(2*A*B*t^2+2*A*D*t^3*(A+t*D)+2*B*D*t^3))*v =
    q^4+t*q^2*P^2+t^2*H^2-t*q^2*A^2-t^2*A^2*P^2-t^2*B^2-2*A*B*t^2*P+2*A*D*t^3*q^2 := by
  apply cancelU (hq.pow 2)
  linear_combination t^2*h.h22+(q^2-t*A^2)*(q^2*h.h00 + t*h.h11) -
    t^2*B^2*h.h00 -2*A*B*t^2*h.h01 + q^2*2*A*D*t^3*h.rec2 hq hh

lemma cramer2 {a b c d e f m n : R} (h : a*m+b*n=e) (k : c*m+d*n=f) :
    (a*d-b*c)*m=e*d-f*b ∧ (a*d-b*c)*n=a*f-c*e := by
  constructor
  · linear_combination d*h-b*k
  · linear_combination a*k-c*h
end KP.Moments

namespace KP.Moments
open HahnSeries
noncomputable section
variable {R : Type*} [CommRing R]

lemma squareStep (a b c : ℕ → R) (q P A B D H : R)
    (ha : ∀ i, q*a (i+1)=b i) (hb : ∀ i, q*b (i+1)=c i)
    (hc : ∀ i, q*c (i+1)=A*c i+B*b i+q^2*D*a i)
    (ea : a 0=1) (eb : b 0=P) (ec : c 0=H) :
    Squares (C q) (tm R ^ 2) (C P) (C A) (C B) (C D) (C H)
      (pairS a a) (pairS a b) (pairS a c) (pairS b b) (pairS b c) (pairS c c) := by
  let r := fun i => A*c i+B*b i+q^2*D*a i
  have hc' : ∀ i, q*c (i+1)=r i := hc
  constructor
  · simpa only [ea,map_one,one_mul] using pairStep _ _ _ _ _ ha ha
  · simpa only [ea,eb,map_one,one_mul] using pairStep _ _ _ _ _ ha hb
  · simpa only [ea,ec,map_one,one_mul,r,pairM,map_mul,map_pow] using pairStep _ _ _ _ _ ha hc'
  · simpa only [eb,pow_two] using pairStep _ _ _ _ _ hb hb
  · simpa only [eb,ec,r,pairR,map_mul,map_pow] using pairStep _ _ _ _ _ hb hc'
  · have e := pairStep _ _ _ _ _ hc' hc'
    rw [ec,←pow_two] at e
    simpa only [r,pairSquare,map_mul,map_pow] using e

lemma scaledRec (a b x y : R) (hab : a*b=1)
    (f : ℕ → R) (hf : f = Paths.ph a b x y)
    (P A B D H : R) (hp : P = a^2*x+y) (ha : A=P-a^2-1)
    (hb : B=a^2*(x+y-1)-a^4*x-y) (hd : D= -P) (hh : H=A*P+B+a^2) :
    f 0=1 ∧ a*f 1=P ∧ a^2*f 2=H ∧
      (∀ i, a*(a^2*f (i+3))=A*(a^2*f (i+2))+B*(a*f (i+1))+a^2*D*f i) := by
  have tp : a * Paths.cT a b x y = P := by
    rw [Paths.cT,hp]; linear_combination y*hab
  have ta : a * Paths.cA a b x y = A := by
    rw [Paths.cA,ha]; linear_combination tp - hab
  have tb : a^2 * Paths.cB a b x y = B := by
    rw [Paths.cB,hb]
    linear_combination (a^2*(x+y-1)-y*(a*b+1))*hab
  have td : a * Paths.cD a b x y = D := by
    rw [Paths.cD,hd]
    linear_combination -tp-a*Paths.cT a b x y*hab
  subst f
  refine ⟨Paths.ph0 _ _ _ _,by rw [Paths.ph1,tp],?_,?_⟩
  · rw [Paths.ph2,hh,←ta,←tp,←tb,hab]
    ring
  · intro i
    rw [Paths.ph3,←ta,←tb,←td]; ring
end
end KP.Moments

/-! ## Identifying the rational input and its coefficients -/

namespace KP.Moments
open Box HahnSeries
noncomputable section
local instance zringG5 : CommRing (LS Z) := regLS Z
local instance yringG5 : CommRing (LS Y) := regLS Y

def pZ := pq^2*pu+pv
def aZ := pZ-pq^2-1
def bZ := pq^2*(pu+pv-1)-pq^4*pu-pv
def dZ := -pZ
def rZ := aZ*pZ+bZ+pq^2

def second (i : ℕ) := pq*f (i+1)
def third (i : ℕ) := pq^2*f (i+2)
def g0 := pairS f f
def g1 := pairS f second

lemma cMapSub {R : Type*} [CommRing R] (a b : R) : (C (a-b) : LS R) = C a-C b := map_sub _ _ _
lemma cMapNeg {R : Type*} [CommRing R] (a : R) : (C (-a) : LS R) = -C a := map_neg _ _
lemma czSub (a b : Z) : (C (a-b) : LS Z) = C a-C b := cMapSub (R:=Z) a b
lemma czNeg (a : Z) : (C (-a) : LS Z) = -C a := cMapNeg (R:=Z) a
lemma cpZ : C pZ = ze cP := by
  rw [pZ,cP,map_add,map_mul,map_pow]; rfl
lemma caZ : C aZ = ze cA := by
  rw [aZ,cA,czSub,czSub,map_pow,map_one,cpZ,zs,zs,z1]; rfl
lemma cbZ : C bZ = ze cB := by
  rw [bZ,cB]
  simp only [map_add,czSub,map_mul,map_pow,map_one,za,zs,zm,zp,z1]
  rfl
lemma cdZ : C dZ = ze cD := by rw [dZ,cD,czNeg,cpZ,zneg]
lemma crZ : C rZ = ze cR := by
  rw [rZ,cR,map_add,map_add,map_mul,map_pow,caZ,cpZ,cbZ]
  rfl

lemma initS : Squares (ze q) (ze t) (ze cP) (ze cA) (ze cB) (ze cD) (ze cR)
    g0 g1 (pairS f third) (pairS second second)
    (pairS second third) (pairS third third) := by
  obtain ⟨h0,h1,h2,h3⟩ := scaledRec pq piq pu pv pq_piq f rfl pZ aZ bZ dZ rZ rfl rfl rfl rfl rfl
  have hb (i : ℕ) : pq*second (i+1) = third i := by rw [second,third,pow_two,mul_assoc]
  rw [←cpZ,←caZ,←cbZ,←cdZ,←crZ]
  exact squareStep f second third pq pZ aZ bZ dZ rZ (fun _ => rfl) hb h3 h0 h1 h2

lemma matrixSol : ze det * g0 = ze r0 ∧ ze det * g1 = ze r1 := by
  have hq : IsUnit (ze q) := zqU
  have hh : ze cR = ze cA * ze cP + ze cB + ze q^2 := rfl
  have hm0 : ze m00 * g0 + ze m01 * g1 = ze b0 := by
    simp only [m00,m01,b0,za,zs,zm,zp,zneg,show ze 2 = 2 from ev2 zvars]
    exact initS.rec0 hq hh
  have hm1 : ze m10 * g0 + ze m11 * g1 = ze b1 := by
    simp only [m10,m11,b1,za,zs,zm,zp,zneg]
    exact initS.rec1 hq hh
  simp only [det,r0,r1,zs,zm]
  exact cramer2 hm0 hm1

lemma det_left : ze det = ze base * flipLS (ze L) := by
  rw [flip_ev]
  exact E.sound detL zvars
lemma det_right : ze det = flipLS (ze base) * ze L := by
  rw [flip_ev]
  exact E.sound detR zvars
set_option maxRecDepth 5000 in
lemma det_init : ze (line dc0)*(2*ze q^2*ze r0+ze s*(ze q^2+1)*ze r1) =
    ze q^2*(ze raw * flipLS (ze L) + flipLS (ze raw)*ze L) := by
  have h : ze (line dc0*(2*q^2*r0+s*(q^2+1)*r1)) =
      ze (q^2*(raw * L.subst negG + raw.subst negG * L)) := E.sound initCheck zvars
  simp only [za,zm,zp,z1,show ze 2=2 from ev2 zvars] at h
  rw [flip_ev,flip_ev]
  exact h

def gS := evenS (fun i => f (i+1)*f i)
def bothA := 2*g0 + tm Z * C (pq+piq) * gS
def half : Q := C (1/2:ℚ)
def answer := half * projZ bothA

lemma g1q : g1 = ze q*gS := by
  change pairS f second = C pq*gS
  unfold pairS gS
  refine Eq.trans ?_ (prod_scale (R:=Z) pq (fun i => f (i+1)*f i))
  apply congrArg (evenS (R:=Z))
  funext i
  rw [second]; ring

lemma eqAlg {R : Type*} [CommRing R] {x y a b c d e f i j k l m n o p s q r : R}
    (uq : IsUnit q) (um : IsUnit m)
    (q1 : q*r=1) (m1 : m=a*d) (m2 : m=b*c)
    (ln : m*x=n) (lo : m*y=o) (ix : a*i=e) (jx : b*j=f)
    (gh : y=q*l) (val : k=2*x+s*(q+r)*l)
    (check : p*(2*q^2*n+s*(q^2+1)*o)=q^2*(e*d+f*c)) :
    p*k=i+j := by
  apply cancelU ((uq.pow 2).mul um)
  rw [←ln,←lo,←ix,←jx,gh] at check
  rw [val]
  linear_combination check - q^2*i*m1 - q^2*j*m2 + q*p*s*l*m*q1

lemma input_eq : ze (line dc0)*bothA = input + flipLS input := by
  have e : ze base*input=ze raw := frac_ok BU _
  have h := congrArg flipLS e
  rw [map_mul] at h
  have hq : ze q*C piq=1 := by
    change (C pq : LS Z)*C piq=1
    rw [←map_mul,pq_piq,map_one]
  have he : bothA = 2*g0 + ze s*(ze q+C piq)*gS := by rw [bothA,map_add]; rfl
  have um : IsUnit (ze det) := by rw [det_left]; exact BU.mul (LU.map flipLS)
  exact eqAlg (R:=LS Z) zqU um
    hq det_left det_right matrixSol.1 matrixSol.2 e h g1q he det_init

lemma input_proj : projZ input = pe q0 dc0 * answer := by
  have hh : half * 2 = (1:Q) := by
    rw [half,← map_ofNat (C : ℚ →+* Q) 2,←map_mul,show (1/2:ℚ)*2=1 by norm_num,map_one]
  have e := congrArg projZ input_eq
  rw [zlin,map_add,flip_ct,← two_mul] at e
  rw [answer,mul_left_comm,e,←mul_assoc,hh,one_mul]

open OMA.S_oeis_a110128 Paths

lemma traceEven (i : ℕ) : traceQ (f i*f i) = (a (2*i) : ℚ) := by
  have e := traceF (2*i)
  rw [show Lo (2*i)=i by unfold Lo; omega,show Le (2*i)=i by unfold Le; omega,
    sub_self,show qm 0 = 1 from map_one intoZ, one_mul] at e
  exact e

lemma traceOdd (i : ℕ) :
    traceQ ((pq+piq)*(f (i+1)*f i)) = 2*(a (2*i+1):ℚ) := by
  have e := traceF (2*i+1)
  have k := traceB (2*i+1)
  rw [show Lo (2*i+1)=i by unfold Lo; omega,show Le (2*i+1)=i+1 by unfold Le; omega] at e k
  rw [show (i:ℤ)-↑(i+1:ℕ) = -1 by omega] at e
  rw [show ↑(i+1:ℕ)-(i:ℤ) = 1 by omega] at k
  rw [add_mul,map_add,← mul_assoc,← mul_assoc, two_mul]
  exact congrArg₂ (·+·) k e

lemma coeff_A (n : ℤ) : bothA.coeff n =
    (evenS (fun i => f i*f i)).coeff n + (evenS (fun i => f i*f i)).coeff n +
    (pq+piq) * (evenS (fun i => f (i+1)*f i)).coeff (n-1) := by
  rw [bothA,two_mul,mul_assoc,coeff_add,coeff_add,tm,coeff_single_mul,one_mul,C_apply,coeff_single_mul,
    sub_zero]
  rfl

lemma even_A (i : ℕ) : traceQ (bothA.coeff (2*i)) = 2*(a (2*i):ℚ) := by
  rw [coeff_A,even_even,even_coeff,if_neg (by omega),mul_zero,add_zero,map_add,traceEven,two_mul (a (2*i):ℚ)]

lemma odd_A (i : ℕ) : traceQ (bothA.coeff (2*i+1)) = 2*(a (2*i+1):ℚ) := by
  rw [coeff_A,even_odd,add_sub_cancel_right,even_even,zero_add,zero_add,traceOdd]

lemma answer_coeff (n : ℕ) : answer.coeff n = (a n : ℚ) := by
  have e : traceQ (bothA.coeff n) = 2*(a n:ℚ) := by
    obtain ⟨i,rfl|rfl⟩ : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
    · push_cast; exact even_A _
    · push_cast; exact odd_A _
  rw [answer,half,C_apply,coeff_single_mul,sub_zero]
  change 1/2*traceQ (bothA.coeff n) = _
  rw [e]
  ring

end
end KP.Moments

theorem OMA.solution : type_of% @OMA.S_oeis_a110128.main := by
  exact KP.conclude KP.Moments.answer KP.Moments.states
    (KP.Moments.allStates _ KP.Moments.input_proj) KP.Moments.answer_coeff

import OMAReductions.R_mo_334975_R1

-- Credit: @damred
open Filter OMA.S_mo_334975

-- At scale u^6, nonnegative A prevents cancellation. The two sides
-- of the enclosing integer rectangle have lengths u^2 and 2u^3.
private def rectangle (u : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico 0 (↑(u ^ 2) : ℤ) ×ˢ Finset.Ico (-(↑(u ^ 3) : ℤ)) (↑(u ^ 3) : ℤ)

private theorem rect_card (u : ℕ) : (rectangle u).card = 2 * u ^ 5 := by
  rw [rectangle, Finset.card_product, Int.card_Ico, Int.card_Ico, sub_zero, Int.toNat_natCast,
    sub_neg_eq_add, ← Nat.cast_add, Int.toNat_natCast]
  ring

private theorem enclosed (X : ℝ) (u : ℕ) (hu : X < (u : ℝ) ^ 6) :
    curvesUpTo X ∩ {p : ℤ × ℤ | 0 ≤ p.1} ⊆ (rectangle u : Set (ℤ × ℤ)) := by
  rintro ⟨A, B⟩ ⟨⟨_, _, h⟩, hA⟩
  change 0 ≤ A at hA
  have ha : 0 ≤ A ^ 3 := pow_nonneg hA _
  have hb : 0 ≤ B ^ 2 := sq_nonneg _
  have bound : 16 * |4 * A ^ 3 + 27 * B ^ 2| < (u : ℤ) ^ 6 := by
    exact_mod_cast h.trans_lt hu
  rw [abs_of_nonneg (by linarith)] at bound
  have a : A < (u : ℤ) ^ 2 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [← pow_mul, show 2 * 3 = 6 by rfl]
    linarith
  have b : |B| < (u : ℤ) ^ 3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, show 3 * 2 = 6 by rfl, sq_abs]
    linarith
  rw [Finset.mem_coe, rectangle, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico,
    Nat.cast_pow, Nat.cast_pow]
  exact ⟨⟨hA, a⟩, (abs_lt.mp b).1.le, (abs_lt.mp b).2⟩

theorem OMA.solution : OMA.R_mo_334975_R1.H1 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((128 / ε) ^ 6)] with X hx hlarge
  -- Pick a power of two t with t^6 ≤ X < (2t)^6.
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 64)
  let t : ℕ := 2 ^ j
  have hpow : (t : ℝ) ^ 6 = 64 ^ j := by
    dsimp [t]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have upper : X < ((↑(2 * t) : ℝ)) ^ 6 := by
    push_cast
    rw [mul_pow, hpow, mul_comm]
    rw [pow_succ] at hj'
    norm_num at hj' ⊢
    exact hj'
  have large : 128 / ε < (↑(2 * t) : ℝ) :=
    lt_of_pow_lt_pow_left₀ 6 (by positivity) (hlarge.trans_lt upper)
  have he : 64 ≤ ε * (t : ℝ) := by
    have := (div_lt_iff₀ hε).mp large
    push_cast at this
    linarith
  refine (Set.encard_mono (enclosed X (2 * t) upper)).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, rect_card, ENat.natCast_le_natCast]
  apply Nat.le_floor
  push_cast
  calc
    _ = 64 * (t : ℝ) ^ 5 := by ring
    _ ≤ (ε * t) * (t : ℝ) ^ 5 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = ε * (t : ℝ) ^ 6 := by ring
    _ ≤ ε * X := mul_le_mul_of_nonneg_left (hpow.trans_le hj) hε.le

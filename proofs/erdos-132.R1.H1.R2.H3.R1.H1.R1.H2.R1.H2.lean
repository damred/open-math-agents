import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1
-- Credit: @damred

/-!
Proof. Let `d = v - u`. Take a vertex `p` of the triangle and its other vertices `q`, `r`.
Expanding `|p - v| ≤ c`, `|q - u| ≤ c`, `|r - u| ≤ c` with `|u - v| = |q - p| = |r - p| = c` gives
`|p - u|^2 ≤ -2 ⟪p - u, X⟫` for `X = u - v`, `q - p` and `r - p`. If `d = α (q - p) + β (r - p)` with
`α, β ≥ 0`, adding these with weights `1, α, β` gives `(1 + α + β) |p - u|^2 ≤ 0`, so `p = u`
(lemma `pin`). With `u` and `v` swapped, `-d` in the same cone gives `p = v`.
Writing `d = l (y - x) + m (z - x)` (the triangle's sides span the plane), the six sign cases of
`l`, `m`, `l + m` put `d` or `-d` in the edge cone of `x`, `y` or `z`: some vertex equals `u` or `v`,
which the hypotheses exclude. (Geometrically: the 60-degree edge cones of the three vertices and
their opposites cover all directions; this is why the only diameters of a Reuleaux triangle join
a vertex to the opposite arc.)
-/

namespace OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2

/-- If `u - v + α (q - p) + β (r - p) = 0` with `α, β ≥ 0`, the distance constraints pin `p` to `u`. -/
theorem pin {p0 p1 q0 q1 r0 r1 u0 u1 v0 v1 c α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hq : (q0 - p0) ^ 2 + (q1 - p1) ^ 2 = c ^ 2) (hr : (r0 - p0) ^ 2 + (r1 - p1) ^ 2 = c ^ 2)
    (huv : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = c ^ 2)
    (hpv : (p0 - v0) ^ 2 + (p1 - v1) ^ 2 ≤ c ^ 2) (hqu : (q0 - u0) ^ 2 + (q1 - u1) ^ 2 ≤ c ^ 2)
    (hru : (r0 - u0) ^ 2 + (r1 - u1) ^ 2 ≤ c ^ 2)
    (e0 : (u0 - v0) + α * (q0 - p0) + β * (r0 - p0) = 0)
    (e1 : (u1 - v1) + α * (q1 - p1) + β * (r1 - p1) = 0) : p0 = u0 ∧ p1 = u1 := by
  have h1 : (p0 - u0) ^ 2 + (p1 - u1) ^ 2 ≤
      -2 * ((p0 - u0) * (u0 - v0) + (p1 - u1) * (u1 - v1)) := by linarith
  have h2 : (p0 - u0) ^ 2 + (p1 - u1) ^ 2 ≤
      -2 * ((p0 - u0) * (q0 - p0) + (p1 - u1) * (q1 - p1)) := by linarith
  have h3 : (p0 - u0) ^ 2 + (p1 - u1) ^ 2 ≤
      -2 * ((p0 - u0) * (r0 - p0) + (p1 - u1) * (r1 - p1)) := by linarith
  have e : (p0 - u0) * (u0 - v0) + (p1 - u1) * (u1 - v1) +
      α * ((p0 - u0) * (q0 - p0) + (p1 - u1) * (q1 - p1)) +
      β * ((p0 - u0) * (r0 - p0) + (p1 - u1) * (r1 - p1)) = 0 := by
    linear_combination (p0 - u0) * e0 + (p1 - u1) * e1
  have key : (1 + α + β) * ((p0 - u0) ^ 2 + (p1 - u1) ^ 2) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left h2 hα, mul_le_mul_of_nonneg_left h3 hβ]
  have hs : (p0 - u0) ^ 2 + (p1 - u1) ^ 2 ≤ 0 := by
    by_contra hneg
    have : 0 < (1 + α + β) * ((p0 - u0) ^ 2 + (p1 - u1) ^ 2) :=
      mul_pos (by linarith) (lt_of_not_ge hneg)
    linarith
  have s0 : (p0 - u0) ^ 2 = 0 := by linarith [sq_nonneg (p0 - u0), sq_nonneg (p1 - u1)]
  have s1 : (p1 - u1) ^ 2 = 0 := by linarith [sq_nonneg (p0 - u0), sq_nonneg (p1 - u1)]
  exact ⟨by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp s0],
    by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp s1]⟩

end OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2

open OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro x y z u v c hux huy huz hvx hvy hvz hxy hyz hzx huv dux duy duz dvx dvy dvz
  have sq : ∀ p q : EuclideanSpace ℝ (Fin 2),
      dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have eqd : ∀ p q : EuclideanSpace ℝ (Fin 2), dist p q = c →
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = c ^ 2 := by
    intro p q h
    rw [← sq, h]
  have led : ∀ p q : EuclideanSpace ℝ (Fin 2), dist p q ≤ c →
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ c ^ 2 := by
    intro p q h
    rw [← sq]
    exact pow_le_pow_left₀ dist_nonneg h 2
  have ne : ∀ p q : EuclideanSpace ℝ (Fin 2), p ≠ q → p 0 = q 0 → p 1 = q 1 → False := by
    intro p q h h0 h1
    apply h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hc : 0 < c := lt_of_lt_of_le (dist_pos.mpr hux) dux
  have Exy := eqd x y hxy
  have Eyz := eqd y z hyz
  have Ezx := eqd z x hzx
  have Euv := eqd u v huv
  have Lux := led u x dux
  have Luy := led u y duy
  have Luz := led u z duz
  have Lvx := led v x dvx
  have Lvy := led v y dvy
  have Lvz := led v z dvz
  -- the sides `y - x` and `z - x` span the plane
  have hab : (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1) = c ^ 2 / 2 := by linarith
  have hdet : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) ≠ 0 := by
    intro h0
    have lag : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) ^ 2 =
        ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) -
          ((y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1)) ^ 2 := by ring
    rw [h0, hab, show (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = c ^ 2 by linarith,
      show (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 = c ^ 2 by linarith] at lag
    have : 0 < c ^ 4 := by positivity
    linarith
  obtain ⟨l, m, hd0, hd1⟩ : ∃ l m : ℝ,
      v 0 - u 0 = l * (y 0 - x 0) + m * (z 0 - x 0) ∧
      v 1 - u 1 = l * (y 1 - x 1) + m * (z 1 - x 1) := by
    refine ⟨((v 0 - u 0) * (z 1 - x 1) - (v 1 - u 1) * (z 0 - x 0)) /
        ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)),
      ((y 0 - x 0) * (v 1 - u 1) - (y 1 - x 1) * (v 0 - u 0)) /
        ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)), ?_, ?_⟩
    · apply mul_left_cancel₀ hdet
      have hl := div_mul_cancel₀ ((v 0 - u 0) * (z 1 - x 1) - (v 1 - u 1) * (z 0 - x 0)) hdet
      have hm := div_mul_cancel₀ ((y 0 - x 0) * (v 1 - u 1) - (y 1 - x 1) * (v 0 - u 0)) hdet
      linear_combination (-(y 0 - x 0)) * hl + (-(z 0 - x 0)) * hm
    · apply mul_left_cancel₀ hdet
      have hl := div_mul_cancel₀ ((v 0 - u 0) * (z 1 - x 1) - (v 1 - u 1) * (z 0 - x 0)) hdet
      have hm := div_mul_cancel₀ ((y 0 - x 0) * (v 1 - u 1) - (y 1 - x 1) * (v 0 - u 0)) hdet
      linear_combination (-(y 1 - x 1)) * hl + (-(z 1 - x 1)) * hm
  rcases le_total 0 l with hl | hl <;> rcases le_total 0 m with hm | hm <;>
    rcases le_total 0 (l + m) with hlm | hlm
  -- `d` in the cone at `x`: `x = u`
  · obtain ⟨h0, h1⟩ := pin (p0 := x 0) (p1 := x 1) (q0 := y 0) (q1 := y 1) (r0 := z 0) (r1 := z 1)
      (u0 := u 0) (u1 := u 1) (v0 := v 0) (v1 := v 1) (c := c) hl hm (by linarith) (by linarith)
      Euv (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ne u x hux h0.symm h1.symm
  · obtain ⟨h0, h1⟩ := pin (p0 := x 0) (p1 := x 1) (q0 := y 0) (q1 := y 1) (r0 := z 0) (r1 := z 1)
      (u0 := u 0) (u1 := u 1) (v0 := v 0) (v1 := v 1) (c := c) hl hm (by linarith) (by linarith)
      Euv (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ne u x hux h0.symm h1.symm
  -- `l ≥ 0 ≥ m`, `l + m ≥ 0`: `-d` in the cone at `y`, so `y = v`
  · obtain ⟨h0, h1⟩ := pin (p0 := y 0) (p1 := y 1) (q0 := x 0) (q1 := x 1) (r0 := z 0) (r1 := z 1)
      (u0 := v 0) (u1 := v 1) (v0 := u 0) (v1 := u 1) (c := c) (α := l + m) (β := -m) hlm
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact ne v y hvy h0.symm h1.symm
  -- `l ≥ 0 ≥ m`, `l + m ≤ 0`: `d` in the cone at `z`, so `z = u`
  · obtain ⟨h0, h1⟩ := pin (p0 := z 0) (p1 := z 1) (q0 := x 0) (q1 := x 1) (r0 := y 0) (r1 := y 1)
      (u0 := u 0) (u1 := u 1) (v0 := v 0) (v1 := v 1) (c := c) (α := -(l + m)) (β := l)
      (by linarith) hl (by linarith) (by linarith) Euv (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact ne u z huz h0.symm h1.symm
  -- `l ≤ 0 ≤ m`, `l + m ≥ 0`: `-d` in the cone at `z`, so `z = v`
  · obtain ⟨h0, h1⟩ := pin (p0 := z 0) (p1 := z 1) (q0 := x 0) (q1 := x 1) (r0 := y 0) (r1 := y 1)
      (u0 := v 0) (u1 := v 1) (v0 := u 0) (v1 := u 1) (c := c) (α := l + m) (β := -l) hlm
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact ne v z hvz h0.symm h1.symm
  -- `l ≤ 0 ≤ m`, `l + m ≤ 0`: `d` in the cone at `y`, so `y = u`
  · obtain ⟨h0, h1⟩ := pin (p0 := y 0) (p1 := y 1) (q0 := x 0) (q1 := x 1) (r0 := z 0) (r1 := z 1)
      (u0 := u 0) (u1 := u 1) (v0 := v 0) (v1 := v 1) (c := c) (α := -(l + m)) (β := m)
      (by linarith) hm (by linarith) (by linarith) Euv (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact ne u y huy h0.symm h1.symm
  -- `-d` in the cone at `x`: `x = v`
  · obtain ⟨h0, h1⟩ := pin (p0 := x 0) (p1 := x 1) (q0 := y 0) (q1 := y 1) (r0 := z 0) (r1 := z 1)
      (u0 := v 0) (u1 := v 1) (v0 := u 0) (v1 := u 1) (c := c) (α := -l) (β := -m)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact ne v x hvx h0.symm h1.symm
  · obtain ⟨h0, h1⟩ := pin (p0 := x 0) (p1 := x 1) (q0 := y 0) (q1 := y 1) (r0 := z 0) (r1 := z 1)
      (u0 := v 0) (u1 := v 1) (v0 := u 0) (v1 := u 1) (c := c) (α := -l) (β := -m)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact ne v x hvx h0.symm h1.symm

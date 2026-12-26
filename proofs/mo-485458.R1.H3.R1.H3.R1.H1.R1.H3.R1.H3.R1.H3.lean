import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

-- Credit: @damred
open scoped Classical

private lemma centered_bound {α ι : Type} [Fintype ι] (A S : Set α)
    (C : ι → Set α) (hC : ∀ i, C i ⊆ A) (ν : Set α → ℝ)
    (T : Finset α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hT : ∀ x ∈ T, x ∈ A) (hA : (∑ x ∈ T, w x) = ν A)
    (hatom : ∀ B : Set α, B ⊆ A →
      (∑ x ∈ T, if x ∈ B then w x else 0) = ν B)
    (c ε m : ℝ) (hε : 0 < ε) (hm : 0 < m) (ha : 0 < ν A)
    (hM : (∑ i, ν (C i)) = m)
    (hv : ν A * (∑ i, ∑ j, ν (C i ∩ C j)) - m ^ 2 ≤ (ε * m) ^ 2)
    (hc : c * ν A ≤ ν (A ∩ S)) :
    (c - ε) * m ≤ ∑ i, ν (C i ∩ S) := by
  let I (B : Set α) (x : α) : ℝ := if x ∈ B then 1 else 0
  let D (x : α) := ∑ i, I (C i) x
  have first : (∑ x ∈ T, w x * D x) = m := by
    simp only [D, Finset.mul_sum]
    rw [Finset.sum_comm, ← hM]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [I, mul_ite, mul_one, mul_zero] using hatom (C i) (hC i)
  have pair (B : Set α) (i : ι) :
      (∑ x ∈ T, w x * (I (C i) x * I B x)) = ν (C i ∩ B) := by
    rw [← hatom _ (Set.inter_subset_left.trans (hC i))]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ C i <;> simp [I, h, mul_ite]
  have second : (∑ x ∈ T, w x * D x ^ 2) = ∑ i, ∑ j, ν (C i ∩ C j) := by
    simp only [D, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => pair (C j) i
  have restricted : (∑ x ∈ T, w x * (D x * I S x)) = ∑ i, ν (C i ∩ S) := by
    simp only [D, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => pair S i
  have atom (B : Set α) (h : B ⊆ A) : (∑ x ∈ T, w x * I B x) = ν B := by
    simpa only [I, mul_ite, mul_one, mul_zero] using hatom B h
  have mass := atom (A ∩ S) Set.inter_subset_left
  -- Sum the square of the centered multiplicity shifted by εm on A ∩ S.
  let a := ν A
  have hpos : 0 ≤ ∑ x ∈ T,
      (a^2 * (w x * D x ^ 2) - (2*a*m) * (w x * D x) +
        (m^2 + (ε*m)^2) * w x +
        (2*a*(ε*m)) * (w x * (D x * I S x)) -
        (2*m*(ε*m)) * (w x * I (A ∩ S) x)) := by
    refine Finset.sum_nonneg fun x hx => ?_
    by_cases hs : x ∈ S
    · simp only [I, if_pos hs, if_pos (show x ∈ A ∩ S from ⟨hT x hx, hs⟩), mul_one]
      linarith only [mul_nonneg (hw x) (sq_nonneg (a * D x - m + ε*m))]
    · simp only [I, if_neg hs, if_neg (show x ∉ A ∩ S from fun h => hs h.2),
        mul_zero, add_zero, sub_zero]
      linarith only [mul_nonneg (hw x) (sq_nonneg (a * D x - m)),
        mul_nonneg (hw x) (sq_nonneg (ε*m))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    first, second, restricted, mass, hA, a] at hpos
  by_contra! hbad
  have ht := mul_lt_mul_of_pos_left hbad (show 0 < 2 * ν A * (ε*m) by positivity)
  linarith only [ht, hpos, mul_le_mul_of_nonneg_left hv ha.le,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*m*(ε*m) by positivity)]

open MeasureTheory

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro n p A S ι inst C hC c ε hε μ m hv hc
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  rcases hm.eq_or_lt with hz | hm'
  · rw [← hz, mul_zero]
    exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have ha : 0 < μ.real A := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro h
    have hz (i : ι) : μ.real (C i) = 0 := measureReal_mono_null (hC i) h.symm
    exact hm'.ne (by simp [m, hz])
  letI : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
    constructor
    intro G
    have hg : SimpleGraph.edgeSet ⁻¹' {G.edgeSet} = {G} := by
      apply Set.ext
      intro H
      change H.edgeSet = G.edgeSet ↔ H = G
      exact ⟨fun h => SimpleGraph.edgeSet_injective h, congrArg _⟩
    rw [← hg]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)
  let T := A.toFinite.toFinset
  have ht : (T : Set _) = A := A.toFinite.coe_toFinset
  have sum_atoms (U : Finset (SimpleGraph (Fin n))) :
      (∑ x ∈ U, μ.real {x}) = μ.real U := sum_measureReal_singleton U
  refine centered_bound A S C hC μ.real T (fun x => μ.real {x})
    (fun _ => measureReal_nonneg) (fun x hx => A.toFinite.mem_toFinset.mp hx)
    ((sum_atoms T).trans (congrArg μ.real ht)) ?_ c ε m hε hm' ha rfl hv hc
  intro B hB
  rw [← Finset.sum_filter, sum_atoms]
  apply congrArg μ.real
  apply Set.ext
  intro x
  change x ∈ T.filter (fun y => y ∈ B) ↔ x ∈ B
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨A.toFinite.mem_toFinset.mpr (hB h), h⟩⟩

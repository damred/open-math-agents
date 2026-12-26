import OMAReductions.R_Erdos128_erdos_128_R4_H2_R5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Sparse halves in bipartite reservoirs with bounded component size
A complete finite-graph proof of the sharp component threshold for unrestricted graphs.
The argument aggregates the reservoir components and then rounds to an actual floor-half.
Sharpness among general proper three-colourings is a separate conventional observation,
not asserted as a consequence in the triangle-free setting. This does not settle Erdős #128.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R5_H1

namespace ErdosRealRounding
open Finset SimpleGraph
theorem quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

end ErdosRealRounding

namespace ErdosRealRounding
open Finset SimpleGraph
theorem fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

end ErdosRealRounding

namespace ErdosRealRounding
open Finset SimpleGraph
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end ErdosRealRounding

namespace ErdosKempeThreshold26
private lemma parabola(α β γ t l u z:ℝ)(pa:0≤α)(lo:l≤ t)(hi:t≤ u)
 (left:α*l^2+β*l+γ≤ z)(right:α*u^2+β*u+γ≤ z):α*t^2+β*t+γ≤ z:=by
 by_cases e:l=u
 · have eq:t=l:=by linarith
   simpa only[eq] using left
 by_contra! h
 have diff:0<u-l:=by rcases lt_or_gt_of_ne e with lt|gt <;>linarith
 have p:=mul_pos diff (sub_pos.mpr h)
 have x:=mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr left)
 have y:=mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr right)
 have v:=mul_nonneg diff.le (mul_nonneg pa (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)))
 nlinarith only[p,x,y,v]
/-- Total vertex mass is normalized to 150, and a bipartite reservoir to 100. -/
theorem two(L x y:ℝ)(lo:36≤ y)(ord:y≤ x)(cap:x≤ L)(hi:L≤50)
 (disc:3*L^2+4100≤225*L): (100-x-y)^2+y*(50-(100-x-y))≤1800:=by
 have ly:36≤ L:=by linarith
 have diag(z:ℝ)(hz:36≤ z)(zl:z≤ L):6*z^2-450*z+10000≤1800:=by
  have p:=parabola 6 (-450) 10000 z 36 L 1800 (by norm_num) hz zl (by norm_num) (by nlinarith only[disc]);linarith only[p]
 have yL:y≤ L:=ord.trans cap
 have a:2*36^2+(3*L-250)*36+(100-L)^2≤1800:=by
  have p:=mul_nonneg (show 0≤64-L by linarith) (show 0≤ L-28 by linarith);nlinarith only[p]
 have b:2*L^2+(3*L-250)*L+(100-L)^2≤1800:=by nlinarith only[disc]
 have p:=parabola 2 (3*L-250) ((100-L)^2) y 36 L 1800 (by norm_num) lo yL a b
 have d:=diag y lo yL
 have e:=parabola 1 (3*y-200) (10000-250*y+2*y^2) x y L 1800 (by norm_num) ord cap (by nlinarith only[d]) (by nlinarith only[p]);nlinarith only[e]
noncomputable def L:ℝ:=(225+5*Real.sqrt 57)/6
lemma threshold: 36≤ L ∧ L≤50 ∧ 3*L^2+4100=225*L:=by
 have sr:=Real.sq_sqrt (show (0:ℝ)≤57 by norm_num);have sp:=Real.sqrt_nonneg (57:ℝ)
 unfold L;constructor
 · nlinarith only[sp]
 constructor
 · nlinarith only[sr,sq_nonneg (Real.sqrt 57-15)]
 · nlinarith only[sr]
end ErdosKempeThreshold26

namespace ErdosKempeKnapsack26
open Finset
variable {ι:Type} [Fintype ι] [DecidableEq ι]
private noncomputable def flag(s:Finset ι)(f:ι→ℝ)(i:ι):ℝ:=if i∈s then f i else 0
private lemma mass(s:Finset ι)(f:ι→ℝ): ∑i,flag s f i=∑i∈s,f i:=by
 classical
 unfold flag;rw[←Finset.sum_filter];simp
private lemma cost(s:Finset ι)(t f:ι→ℝ): ∑i,t i*flag s f i=∑i∈s,t i*f i:=by
 rw[←mass s (fun i=>t i*f i)];apply sum_congr rfl;intro i _;by_cases h:i∈s <;>simp[flag,h]
/-- In a reservoir of mass 100 whose component masses are capped at L, pick an
additional 50 units at total component-size charge at most 1800. -/
theorem choose(t:ι→ℝ)(L:ℝ)(nn:∀i,0≤ t i)(cap:∀i,t i≤ L)(tot:∑i,t i=100)
 (lo:36≤ L)(hi:L≤50)(poly:3*L^2+4100≤225*L):
 ∃ x:ι→ℝ,(∀i,0≤ x i ∧ x i≤ t i) ∧ (∑i,x i)=50 ∧ (∑i,t i*x i)≤1800:=by
 classical
 let s:=univ.filter (fun i=>t i≤36);let h:=univ.filter (fun i=>36<t i)
 let r:=∑i∈s,t i
 have inS(i):i∈s ↔ t i≤36:=by simp[s]
 have inH(i):i∈h ↔ 36<t i:=by simp[h]
 have sumPart:(∑i∈h,t i)+r=100:=by
  unfold r;rw[←mass h t,←mass s t,←sum_add_distrib,←tot];apply sum_congr rfl;intro i _;by_cases p:t i≤36
  · simp[flag,(inS i).mpr p,show i∉h from fun z=>not_lt_of_ge p ((inH i).mp z)]
  · simp[flag,show i∉s from fun z=>p ((inS i).mp z),(inH i).mpr (lt_of_not_ge p)]
 have rn:0≤ r:=sum_nonneg (fun i _=>nn i)
 by_cases enough:50≤ r
 · have rp:0<r:=by linarith
   let k:ℝ:=50/r
   have kn:0≤ k:=div_nonneg (by norm_num) rp.le
   have ku:k≤1:=by unfold k;exact (div_le_one rp).mpr enough
   have kr:k*r=50:=div_mul_cancel₀ _ rp.ne'
   refine ⟨flag s (fun i=>k*t i),?_,?_,?_⟩
   · intro i;by_cases p:i∈s
     · simp only[flag,if_pos p];exact ⟨mul_nonneg kn (nn i),by simpa only[one_mul] using mul_le_mul_of_nonneg_right ku (nn i)⟩
     · simp[flag,p,nn]
   · rw[mass,←mul_sum];exact kr
   · rw[cost];calc
      _ ≤ ∑i∈s,36*(k*t i):=sum_le_sum (fun i ip=>mul_le_mul_of_nonneg_right ((inS i).mp ip) (mul_nonneg kn (nn i)))
      _ = 1800:=by rw[←mul_sum,←mul_sum];change 36*(k*r)=1800;rw[kr];norm_num
 · have low:r<50:=lt_of_not_ge enough
   have bound1:36*(h.card:ℝ)≤∑i∈h,t i:=by
    calc 36*(h.card:ℝ)=∑_i∈h,(36:ℝ):=by simp[nsmul_eq_mul,mul_comm]
         _ ≤ _:=sum_le_sum (fun i ip=>((inH i).mp ip).le)
   have bound2:(∑i∈h,t i)≤(h.card:ℝ)*L:=by
    calc _ ≤ ∑_i∈h,L:=sum_le_sum (fun i _=>cap i)
         _ = _:=by simp[nsmul_eq_mul]
   have ct:h.card=2:=by
    by_contra hb;rcases (show h.card≤1 ∨ 3≤ h.card by omega) with u|u
    · have uu:(h.card:ℝ)≤1:=by exact_mod_cast u
      nlinarith only[sumPart,low,bound2,mul_le_mul_of_nonneg_right uu (show 0≤ L by linarith),hi]
    · have uu:(3:ℝ)≤ h.card:=by exact_mod_cast u
      linarith only[uu,bound1,rn,sumPart]
   have pair(i j:ι)(ij:i≠j)(hh:h={i,j})(ord:t j≤ t i):
    ∃ x:ι→ℝ,(∀v,0≤ x v ∧ x v≤ t v) ∧ (∑v,x v)=50 ∧ (∑v,t v*x v)≤1800:=by
    have ji:j∈h:=by simp[hh]
    have j36:=((inH j).mp ji).le
    have jns:j∉s:=fun z=>not_lt_of_ge ((inS j).mp z) ((inH j).mp ji)
    have rt:r=100-t i-t j:=by
     have z:=sumPart
     simp [hh,ij] at z
     linarith only[z]
    have jt:50-r≤ t j:=by linarith only[rt,cap i,hi]
    let x(v:ι):ℝ:=flag s t v+flag {j} (fun _=>50-r) v
    refine ⟨x,?_,?_,?_⟩
    · intro v;by_cases vj:v=j
      · subst v;simp only[x,flag,if_neg jns,mem_singleton_self,if_true,zero_add];exact ⟨by linarith only[low],jt⟩
      · by_cases vs:v∈s <;>simp[x,flag,vj,vs,nn]
    · unfold x;rw[sum_add_distrib,mass,mass,sum_singleton];change r+(50-r)=50;ring
    · simp only[x,mul_add,sum_add_distrib,cost,sum_singleton]
      have ss:=Finset.sum_sq_le_sq_sum_of_nonneg (s:=s) (f:=t) (fun i _=>nn i)
      simp only[sq]at ss;change (∑i∈s,t i*t i)≤ r*r at ss
      have final:=ErdosKempeThreshold26.two L (t i) (t j) j36 ord (cap i) hi poly
      rw[←rt]at final;nlinarith only[ss,final]
   obtain ⟨i,j,ij,form⟩:=card_eq_two.mp ct
   rcases le_total (t j) (t i) with e|e
   · exact pair i j ij form e
   · exact pair j i ij.symm (by simpa only[pair_comm j i] using form) e
end ErdosKempeKnapsack26

namespace ErdosKempePairs26
open Finset
/-- For a complete bipartite graph, fill its heavier independent shore first. -/
private lemma ordered(a b x:ℝ)(a0:0≤ a)(b0:0≤ b)(x0:0≤ x)(xa:x≤ a+b)(ba:b≤ a):
 ∃y z:ℝ,(0≤ y ∧ y≤ a) ∧ (0≤ z ∧ z≤ b) ∧ 2*(y+z)=a+b+x ∧ 4*y*z≤(a+b)*x:=by
 by_cases e:a+b+x≤2*a
 · exact ⟨(a+b+x)/2,0,⟨by linarith,by linarith⟩,⟨le_rfl,b0⟩,by ring,by nlinarith only[mul_nonneg (add_nonneg a0 b0) x0]⟩
 · have p:=mul_nonneg (sub_nonneg.mpr ba) (show 0≤2*a-x by linarith)
   exact ⟨a,(a+b+x)/2-a,⟨a0,le_rfl⟩,⟨by linarith,by linarith⟩,by ring,by nlinarith only[p]⟩
lemma fill(a b x:ℝ)(a0:0≤ a)(b0:0≤ b)(x0:0≤ x)(xa:x≤ a+b):
 ∃y z:ℝ,(0≤ y ∧ y≤ a) ∧ (0≤ z ∧ z≤ b) ∧ 2*(y+z)=a+b+x ∧ 4*y*z≤(a+b)*x:=by
 rcases le_total b a with h|h
 · exact ordered a b x a0 b0 x0 xa h
 · obtain ⟨z,y,hz,hy,m,c⟩:=ordered b a x b0 a0 x0 (by linarith only[xa]) h
   exact ⟨y,z,hy,hz,by linarith only[m],by nlinarith only[c]⟩
/-- Complete weighted selection in a disjoint union of arbitrary bipartite components. -/
theorem weighted {ι:Type}[Fintype ι][DecidableEq ι](u v:ι→ℝ)(L:ℝ)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (cap:∀i,u i+v i≤ L)(tot:(∑i,(u i+v i))=100)(lo:36≤ L)(hi:L≤50)(poly:3*L^2+4100≤225*L):
 ∃y z:ι→ℝ,(∀i,(0≤ y i ∧ y i≤ u i) ∧ (0≤ z i ∧ z i≤ v i)) ∧ (∑i,(y i+z i))=75 ∧ (∑i,y i*z i)≤450:=by
 classical
 obtain ⟨x,bd,sz,ch⟩:=ErdosKempeKnapsack26.choose (fun i=>u i+v i) L (fun i=>add_nonneg (un i) (vn i)) cap tot lo hi poly
 have split(i:ι):∃y z:ℝ,(0≤ y ∧ y≤ u i) ∧ (0≤ z ∧ z≤ v i) ∧ 2*(y+z)=u i+v i+x i ∧ 4*y*z≤(u i+v i)*x i:=fill _ _ _ (un i) (vn i) (bd i).1 (bd i).2
 choose y z yu zv mass cost using split
 refine ⟨y,z,fun i=>⟨yu i,zv i⟩,?_,?_⟩
 · have p:2*(∑i,(y i+z i))= (∑i,(u i+v i)) + ∑i,x i:=by rw[mul_sum,←sum_add_distrib];exact sum_congr rfl (fun i _=>mass i)
   linarith only[p,tot,sz]
 · have p:(4:ℝ)*(∑i,y i*z i)≤∑i,(u i+v i)*x i:=by rw[mul_sum];exact sum_le_sum (fun i _=>by simpa only[mul_assoc] using cost i)
   linarith only[p,ch]
end ErdosKempePairs26

namespace ErdosKempeFiber26
open Finset SimpleGraph
variable {V τ : Type} [Fintype V] [Fintype τ] [DecidableEq τ]
noncomputable def count (f:V→τ)(s:τ):ℝ:=((univ.filter (fun v=>f v=s)).card : ℝ)
lemma sum_fiber (f:V→τ)(p:τ→ℝ): (∑v,p (f v))=∑s,count f s*p s:=by
 classical
 calc
  _=∑v,∑s,if f v=s then p s else 0:=by simp
  _=_:=by
   rw[sum_comm];apply sum_congr rfl;intro s _;rw[←sum_filter];simp only[sum_const,nsmul_eq_mul,count]
omit [Fintype τ] in
lemma sum_filtered (f:V→τ)(p:τ→ℝ)(s:τ)(m:τ→τ):
 (∑v,if f v=m s then p s*p (f v) else 0)=p s*(count f (m s)*p (m s)):=by
 classical
 calc
  _=∑v,if f v=m s then p s*p (m s) else 0:=by apply sum_congr rfl;intro v _;by_cases e:f v=m s <;>simp[e]
  _= (count f (m s))*(p s*p (m s)):=by rw[←sum_filter];simp only[sum_const,nsmul_eq_mul,count]
  _=_:=by ring
/-- The selected edge mass is dominated by that of the disjoint complete
bipartite component models; zero-mass outside vertices are immaterial. -/
lemma energy (G:SimpleGraph V)[DecidableRel G.Adj](f:V→τ)(p:τ→ℝ)(m:τ→τ)(nn:∀s,0≤ p s)
 (edge:∀u v,G.Adj u v → p (f u)≠0 → p (f v)≠0 → f v=m (f u)):
 (∑u,∑v,if G.Adj u v then p (f u)*p (f v) else 0)≤∑s,(count f s*p s)*(count f (m s)*p (m s)):=by
 classical
 calc
  _ ≤ ∑u,∑v,if f v=m (f u) then p (f u)*p (f v) else 0:=by
   apply sum_le_sum;intro u _;apply sum_le_sum;intro v _;by_cases e:G.Adj u v
   · by_cases a:p (f u)=0
     · simp[a]
     by_cases b:p (f v)=0
     · simp[b]
     simp[e,edge u v e a b]
   · by_cases h:f v=m (f u) <;>simp[e,h,mul_nonneg (nn _) (nn _)]
  _=∑u,p (f u)*(count f (m (f u))*p (m (f u))):=sum_congr rfl (fun u _=>sum_filtered f p (f u) m)
  _=_:=by rw[sum_fiber f (fun s=>p s*(count f (m s)*p (m s)))];apply sum_congr rfl;intro s _;ring
end ErdosKempeFiber26

namespace ErdosKempeLift26
open Finset SimpleGraph ErdosKempeFiber26
abbrev Label (I:Type):=Option (I×Bool)
def mate {I:Type}:Label I→ Label I
 | none=>none
 | some (i,b)=>some (i,!b)
noncomputable def wings {I:Type}(y z:I→ℝ):Label I→ℝ
 | none=>0
 | some (i,false)=>y i
 | some (i,true)=>z i
lemma wingsSum {I:Type} [Fintype I](y z:I→ℝ): (∑s,wings y z s)=∑i,(y i+z i):=by
 rw[Fintype.sum_option,Fintype.sum_prod_type];simp only[Fintype.sum_bool,wings,zero_add];apply sum_congr rfl;intro i _;ring
lemma wingsEnergy {I:Type} [Fintype I](y z:I→ℝ): (∑s,wings y z s*wings y z (mate s))=2*∑i,y i*z i:=by
 rw[Fintype.sum_option,Fintype.sum_prod_type];simp only[Fintype.sum_bool,wings,mate,Bool.not_true,Bool.not_false,mul_zero,zero_add];rw[mul_sum];apply sum_congr rfl;intro i _;ring
/-- Aggregate-label transfer. We normalize the graph to mass 150 and the
weighted selected half to 75. Unused vertices have zero selected capacity. -/
lemma transfer {I V:Type}[Fintype I][DecidableEq I][Fintype V][DecidableEq V]
 (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ Label I)(w:Label I→ℝ)(c:ℝ)(wn:∀s,0≤ w s)(none0:w none=0)(_cn:0≤ c)
 (bd:∀s,w s≤ c*count f s)(nscale:(Fintype.card V:ℝ)*c≤150)(mass:(∑s,w s)=75)(cost:(∑s,w s*w (mate s))≤900)
 (edge:∀u v,G.Adj u v → ∀i j b d,f u=some (i,b) → f v=some (j,d) → i=j ∧ b≠d):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by
 classical
 let n:ℝ:=Fintype.card V
 let d:ℝ:=n/150
 have dn:0≤ d:=by unfold d n;positivity
 have scale:d*c≤1:=by unfold d n;nlinarith only[nscale]
 let p (s:Label I):ℝ:=d*w s/count f s
 have countN (s:Label I):0≤ count f s:=by unfold count;positivity
 have pn (s:Label I):0≤ p s:=div_nonneg (mul_nonneg dn (wn s)) (countN s)
 have box (s:Label I):p s≤1:=by
  by_cases z:count f s=0
  · simp[p,z]
  · apply (div_le_one₀ (lt_of_le_of_ne (countN s) (Ne.symm z))).mpr
    have a:=mul_le_mul_of_nonneg_left (bd s) dn;have b:=mul_le_mul_of_nonneg_right scale (countN s);nlinarith only[a,b]
 have fiber (s:Label I):count f s*p s=d*w s:=by
  by_cases z:count f s=0
  · have ws:w s=0:=by have b:=bd s;rw[z,mul_zero]at b;exact le_antisymm b (wn s)
    simp[z,ws]
  · unfold p;field_simp
 have p0:p none=0:=by simp[p,none0]
 have sz:(Fintype.card V:ℝ)/2≤∑v,p (f v):=by
  rw[sum_fiber f p];simp_rw[fiber];rw[←mul_sum,mass];change n/2≤ d*75;unfold d;linarith
 have stable (u v:V)(uv:G.Adj u v)(up:p (f u)≠0)(vp:p (f v)≠0):f v=mate (f u):=by
  cases a:f u with
  | none=>exact False.elim (up (by simpa only[a] using p0))
  | some s=>
   obtain ⟨i,b⟩:=s
   cases h:f v with
   | none=>exact False.elim (vp (by simpa only[h] using p0))
   | some t=>
    obtain ⟨j,l⟩:=t;obtain ⟨ij,bl⟩:=edge u v uv i j b l a h;subst j
    cases b <;>cases l <;>simp_all[mate]
 have eb:=energy G f p mate pn stable
 have total:(∑s,(count f s*p s)*(count f (mate s)*p (mate s)))=d^2*(∑s,w s*w (mate s)):=by
  simp_rw[fiber];rw[mul_sum];apply sum_congr rfl;intro s _;ring
 rw[total]at eb
 have budget:(∑u,∑v,if G.Adj u v then p (f u)*p (f v) else 0)≤2*((Fintype.card V:ℝ)^2/50):=by
  have t:=mul_le_mul_of_nonneg_left cost (sq_nonneg d);change _≤2*(n^2/50);unfold d at t eb;nlinarith only[t,eb]
 obtain ⟨T,ts,tc⟩:=ErdosRealRounding.round_to G (fun v=>p (f v)) ((Fintype.card V:ℝ)^2/50) (by positivity) (fun v=>⟨pn _,box _⟩) sz budget
 refine ⟨T,ts,?_⟩
 have rc:(50:ℝ)*((G.induce (T:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by linarith only[tc]
 exact_mod_cast rc
end ErdosKempeLift26

namespace ErdosKempeFinite26
open Finset SimpleGraph ErdosKempeFiber26 ErdosKempeLift26
variable {I V:Type}[Fintype I][DecidableEq I][Fintype V][DecidableEq V]
private noncomputable def C (f:V→ Label I)(i:I)(b:Bool):ℕ:=(univ.filter (fun v=>f v=some (i,b))).card
/-- A bipartite reservoir may be described by a label for its component and
for its independent shore; none means outside the reservoir. -/
theorem reservoir (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ Label I)
 (supply:2*Fintype.card V≤3*∑i,(C f i false+C f i true))
 (cap:∀i,180*((C f i false+C f i true:ℕ):ℝ)≤(45+Real.sqrt 57)*(Fintype.card V:ℝ))
 (edge:∀u v,G.Adj u v → ∀i j b d,f u=some (i,b) → f v=some (j,d) → i=j ∧ b≠d):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ Fintype.card V^2:=by
 classical
 by_cases zero:Fintype.card V=0
 · obtain ⟨T,ts,tc⟩:=ErdosRealRounding.round_to G (fun _=>0) 0 (by norm_num) (by intro;simp) (by simp[zero]) (by simp)
   refine ⟨T,ts,?_⟩;have k:(G.induce (T:Set V)).edgeSet.ncard≤0:=by exact_mod_cast tc
   omega
 let n:ℝ:=Fintype.card V
 have np:0<n:=by unfold n;exact_mod_cast Nat.pos_of_ne_zero zero
 let u (i:I):ℝ:=count f (some (i,false));let v (i:I):ℝ:=count f (some (i,true))
 have un (i:I):0≤ u i:=by unfold u count;positivity
 have vn (i:I):0≤ v i:=by unfold v count;positivity
 let m:=∑i,(u i+v i)
 have supp:2*n≤3*m:=by unfold n m u v count;unfold C at supply;exact_mod_cast supply
 have mp:0 < m :=by linarith only[np,supp]
 let c:ℝ:=100/m
 have cp:0<c:=div_pos (by norm_num) mp
 have cm:c*m=100:=div_mul_cancel₀ _ mp.ne'
 have scale:n*c≤150:=by nlinarith only[mul_le_mul_of_nonneg_right supp cp.le,cm]
 let l:=ErdosKempeThreshold26.L
 obtain ⟨l36,l50,lp⟩:=ErdosKempeThreshold26.threshold
 have lp0:0≤ l:=by change 0≤ ErdosKempeThreshold26.L;linarith only[l36]
 have bound (i:I):c*u i+c*v i≤ l:=by
  have h:180*(u i+v i)≤(45+Real.sqrt 57)*n:=by simpa only[u,v,count,C,Nat.cast_add,n] using cap i
  have h':150*(u i+v i)≤ l*n:=by unfold l ErdosKempeThreshold26.L;nlinarith only[h]
  nlinarith only[mul_le_mul_of_nonneg_left h' cp.le,mul_le_mul_of_nonneg_left scale lp0]
 have tot:(∑i,(c*u i+c*v i))=100:=by simp_rw[←mul_add];rw[←mul_sum];exact cm
 obtain ⟨y,z,bd,mass,cost⟩:=ErdosKempePairs26.weighted (fun i=>c*u i) (fun i=>c*v i) l (fun i=>mul_nonneg cp.le (un i)) (fun i=>mul_nonneg cp.le (vn i)) bound tot l36 l50 lp.le
 apply transfer G f (wings y z) c ?_ rfl cp.le ?_ scale ?_ ?_ edge
 · intro s;cases s with
   | none=>exact le_rfl
   | some t=>obtain ⟨i,b⟩:=t;cases b
             · exact (bd i).1.1
             · exact (bd i).2.1
 · intro s;cases s with
   | none=>exact mul_nonneg cp.le (by unfold count;positivity)
   | some t=>obtain ⟨i,b⟩:=t;cases b
             · exact (bd i).1.2
             · exact (bd i).2.2
 · rwa[wingsSum]
 · rw[wingsEnergy];linarith only[cost]
end ErdosKempeFinite26

end OMA.R_Erdos128_erdos_128_R4_H2_R5_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R5.H1 := by
  intro V inst deq G bad I ii ie f
  dsimp only
  intro supply compatible
  classical
  by_contra! h
  obtain ⟨T, ts, low⟩ := OMA.R_Erdos128_erdos_128_R4_H2_R5_H1.ErdosKempeFinite26.reservoir G f supply h compatible
  apply (not_lt_of_ge low)
  exact bad (T : Set V) (by rw [Set.ncard_coe_finset, ts]; omega)

